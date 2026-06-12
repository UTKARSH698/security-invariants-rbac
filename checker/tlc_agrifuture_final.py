#!/usr/bin/env python3
"""
AgriFuture Security Model Checker (v2)
======================================
BFS state-space exploration equivalent to TLC, for the three security
invariants formalised in:

  Batham, U. (2026). "When Local Correctness Is Not Enough: Formalising
  Security Invariant Violations in Distributed RBAC Systems."
  Zenodo. doi:10.5281/zenodo.20099386

Module: AgriFutureSecurity

Model constants:
  Users={u0,u1}, Roles={ADMIN,BUYER,FARMER}, Services={gateway}, SKUs={sku_A}
  InitStock=2, MaxQty=1

What this version adds over v1
------------------------------
v1 verified only TAR. Its RPS check tested an unrelated order property and
its APC check was trivially satisfied because no transition could ever make
the gateway cache stale. This version closes that gap:

  * PolicyCache is modelled per (service, user) as the effective permission
    set the gateway currently grants that user (the gateway's cached view of
    "what can this user do"). This is what an authorisation decision reads.
  * RevokeRole(admin, user, role) is a real transition that removes a role
    from a user. In the buggy spec the gateway cache is left untouched
    (TTL staleness); in the fixed spec the cache is synchronously
    re-synced (write-invalidated sidecar / PDP query).
  * CacheLoad(service, user) models the gateway populating its cache on a
    request (cache := authoritative permissions at load time).

Invariant note (faithful-to-trace correction)
----------------------------------------------
The paper states RPS/APC as  cache[s][r] subset permissions(r).  Because
permissions(r) is a STATIC role->permission map, that predicate is trivially
true and cannot be violated. The paper's own violation traces actually
demonstrate a USER-indexed property: the gateway's cached authorisation for
a user must not outlive a change to that user's role set. This checker
verifies the meaningful predicate the traces demonstrate:

  RPS/APC  ==  forall s in Services, u in Users:
                 cache[s][u]  subset  permissions(Roles[u])

RPS and APC share this predicate (the paper states they are the same
definition arising from distinct transitions); the RPS trace reaches it via
RevokeRole while the user holds another role, the APC trace via demotion
from ADMIN.
"""

from collections import deque
import time

USERS_LIST    = ["u0", "u1"]
SKUS_LIST     = ["sku_A"]
SERVICES_LIST = ["gateway"]
ROLES_ALL     = {"ADMIN", "BUYER", "FARMER"}
INIT_STOCK    = 2
MAX_QTY       = 1

PERMISSIONS = {
    "ADMIN":  frozenset(["read_Orders","write_Orders","delete_Orders",
                          "read_Users","write_Users","delete_Users",
                          "read_Inventory","write_Inventory"]),
    "BUYER":  frozenset(["read_Orders_own","write_Orders_own",
                          "read_Inventory","read_Prices"]),
    "FARMER": frozenset(["read_Orders_own","write_Orders_own",
                          "read_Inventory_own","write_Inventory_own",
                          "read_Prices"]),
}

def policy_from_roles(role_set):
    p = frozenset()
    for r in role_set:
        p = p | PERMISSIONS.get(r, frozenset())
    return p

# ---------------------------------------------------------------------------
# State packing.  cache is per service, per user: the effective permission
# set the gateway currently grants that user.
# ---------------------------------------------------------------------------
def mk(rd, rvd, os, ivd, cd):
    return (
        tuple(frozenset(rd[u]) for u in USERS_LIST),
        tuple(bool(rvd[u])     for u in USERS_LIST),
        frozenset(os),
        tuple(ivd[sk]          for sk in SKUS_LIST),
        tuple(tuple(frozenset(cd[s][u]) for u in USERS_LIST)
              for s in SERVICES_LIST),
    )

def up(state):
    r, rv, ords, iv, ca = state
    return (
        {u: set(r[i])  for i, u in enumerate(USERS_LIST)},
        {u: rv[i]      for i, u in enumerate(USERS_LIST)},
        set(ords),
        {sk: iv[i]     for i, sk in enumerate(SKUS_LIST)},
        {s: {u: set(ca[si][ui]) for ui, u in enumerate(USERS_LIST)}
         for si, s in enumerate(SERVICES_LIST)},
    )

def init_state():
    roles0 = {"u0": {"ADMIN"}, "u1": set()}
    # Gateway has already cached each user's initial authorisation (TTL window).
    cache0 = {s: {u: set(policy_from_roles(roles0[u])) for u in USERS_LIST}
              for s in SERVICES_LIST}
    return mk(
        roles0,
        {u: False for u in USERS_LIST},
        set(),
        {sk: INIT_STOCK for sk in SKUS_LIST},
        cache0,
    )

# ---------------------------------------------------------------------------
# Transitions.  `fixed` selects buggy vs fixed semantics.
# ---------------------------------------------------------------------------
def _resync_cache(cache, roles, user):
    for s in SERVICES_LIST:
        cache[s][user] = set(policy_from_roles(roles[user]))

def t_assign(state, admin, user, role, fixed):
    roles, rev, ords, inv, cache = up(state)
    if "ADMIN" not in roles[admin] or role in roles[user]:
        return []
    roles[user] = roles[user] | {role}
    if fixed:
        _resync_cache(cache, roles, user)
    return [mk(roles, rev, ords, inv, cache)]

def t_remove_role(state, admin, user, role, fixed):
    # RevokeRole / DemoteUser.  PRE: admin holds ADMIN and user holds role.
    roles, rev, ords, inv, cache = up(state)
    if "ADMIN" not in roles[admin] or role not in roles[user]:
        return []
    roles[user] = roles[user] - {role}
    if fixed:
        _resync_cache(cache, roles, user)   # synchronous invalidation
    # buggy: cache left stale -- RPS/APC violation source
    return [mk(roles, rev, ords, inv, cache)]

def t_cache_load(state, service, user):
    # Gateway populates its cache from the authoritative policy on a request.
    roles, rev, ords, inv, cache = up(state)
    fresh = set(policy_from_roles(roles[user]))
    if cache[service][user] == fresh:
        return []
    cache[service][user] = fresh
    return [mk(roles, rev, ords, inv, cache)]

def t_revoke(state, user, fixed):
    roles, rev, ords, inv, cache = up(state)
    if rev[user]:
        return []
    rev[user] = True
    if fixed:
        new_ords = set()
        for o in ords:
            u, sku, qty, status = o
            if u == user and status == "pending":
                inv[sku] += qty
                new_ords.add((u, sku, qty, "failed"))
            else:
                new_ords.add(o)
        ords = new_ords
    return [mk(roles, rev, ords, inv, cache)]

def t_place_order(state, user, sku, qty):
    roles, rev, ords, inv, cache = up(state)
    if rev[user] or "BUYER" not in roles[user] or inv[sku] < qty:
        return []
    inv[sku] -= qty
    ords.add((user, sku, qty, "pending"))
    return [mk(roles, rev, ords, inv, cache)]

def t_confirm(state, order, fixed):
    roles, rev, ords, inv, cache = up(state)
    u, sku, qty, status = order
    if order not in ords or status != "pending":
        return []
    ords.discard(order)
    if fixed and rev[u]:
        inv[sku] += qty
        ords.add((u, sku, qty, "failed"))
    else:
        ords.add((u, sku, qty, "confirmed"))
    return [mk(roles, rev, ords, inv, cache)]

def successors(state, fixed):
    roles, rev, ords, inv, cache = up(state)
    nexts = []
    for admin in USERS_LIST:
        for user in USERS_LIST:
            for role in sorted(ROLES_ALL):
                nexts.extend(t_assign(state, admin, user, role, fixed))
                nexts.extend(t_remove_role(state, admin, user, role, fixed))
    for s in SERVICES_LIST:
        for user in USERS_LIST:
            nexts.extend(t_cache_load(state, s, user))
    for user in USERS_LIST:
        nexts.extend(t_revoke(state, user, fixed))
    for user in USERS_LIST:
        for sku in SKUS_LIST:
            for qty in range(1, MAX_QTY + 1):
                nexts.extend(t_place_order(state, user, sku, qty))
    for o in list(ords):
        if o[3] == "pending":
            nexts.extend(t_confirm(state, o, fixed))
    return nexts

# ---------------------------------------------------------------------------
# Invariants
# ---------------------------------------------------------------------------
def check_type(state):
    _, _, _, iv_t, _ = state
    for i, sk in enumerate(SKUS_LIST):
        if iv_t[i] < 0:
            return False, f"inventory[{sk}] = {iv_t[i]} < 0"
    return True, None

def _cache_consistency(state):
    rt, _, _, _, ct = state
    roles = {u: rt[i] for i, u in enumerate(USERS_LIST)}
    for si, s in enumerate(SERVICES_LIST):
        for ui, u in enumerate(USERS_LIST):
            cached = ct[si][ui]
            auth   = policy_from_roles(roles[u])
            excess = cached - auth
            if excess:
                return False, (f"cache[{s}][{u}] grants {set(excess)} "
                               f"beyond authoritative {set(auth)} "
                               f"(roles[{u}]={set(roles[u])})")
    return True, None

def check_RPS(state):
    # Role-Permission Separation: gateway cache subset authoritative perms.
    return _cache_consistency(state)

def check_APC(state):
    # API Gateway Policy Consistency: same predicate, reached via demotion.
    return _cache_consistency(state)

def check_TAR(state):
    _, rvt, ords, _, _ = state
    rev = {u: rvt[i] for i, u in enumerate(USERS_LIST)}
    for (u, sku, qty, status) in ords:
        if status == "pending" and rev[u]:
            return False, f"{u} revoked but has PENDING order (sku={sku}, qty={qty})"
    return True, None

INVARIANTS = [
    ("TypeInvariant",                                 check_type),
    ("I1 - RPS (Gateway cache <= authoritative)",     check_RPS),
    ("I2 - TAR (No pending order for revoked user)",   check_TAR),
    ("I3 - APC (No stale grant after role downgrade)", check_APC),
]

def model_check(label, fixed):
    print("\n" + "="*64)
    print(f"  {label}")
    print("="*64)
    s0 = init_state()
    visited = {s0}
    queue = deque([s0])
    violations = {}
    count = 0
    t0 = time.time()
    while queue:
        state = queue.popleft()
        count += 1
        for name, fn in INVARIANTS:
            ok, msg = fn(state)
            if not ok and name not in violations:
                violations[name] = (msg, state)
        for nxt in successors(state, fixed):
            if nxt not in visited:
                visited.add(nxt)
                queue.append(nxt)
    elapsed = time.time() - t0
    print(f"  States explored  : {count:,}  ({len(visited):,} distinct)")
    print(f"  Time             : {elapsed:.3f}s")
    print(f"  Exploration      : COMPLETE")
    print()
    if violations:
        print(f"  RESULT >>> VIOLATIONS FOUND ({len(violations)})")
        for name, (msg, _) in violations.items():
            print(f"    x  {name}")
            print(f"         {msg}")
    else:
        print(f"  RESULT >>> NO VIOLATIONS")
        for name, _ in INVARIANTS:
            print(f"    v  {name}")
    return not bool(violations), count, len(visited), elapsed, violations

if __name__ == "__main__":
    print()
    print("AgriFuture Security Model Checker v2 (TLC-equivalent BFS)")
    print("Module: AgriFutureSecurity")
    print(f"Users={USERS_LIST}, Roles={sorted(ROLES_ALL)}, "
          f"Services={SERVICES_LIST}, SKUs={SKUS_LIST}")
    print(f"InitStock={INIT_STOCK}, MaxQty={MAX_QTY}")

    ok_b, sc_b, sv_b, t_b, vb = model_check(
        "Spec_Buggy (expect RPS, TAR, APC violated)", fixed=False)
    ok_f, sc_f, sv_f, t_f, vf = model_check(
        "Spec_Fixed (expect no violations)", fixed=True)

    print()
    print("="*64)
    print("  FINAL RESULT")
    print("="*64)
    status_b = "VIOLATIONS FOUND" if not ok_b else "CLEAN"
    status_f = "NO VIOLATIONS"    if ok_f     else "VIOLATIONS FOUND"
    print(f"  Spec_Buggy : {status_b} | {sc_b:,} states ({sv_b:,} distinct)")
    for n in vb: print(f"               x {n}")
    print(f"  Spec_Fixed : {status_f} | {sc_f:,} states ({sv_f:,} distinct)")
    print()
    if ok_f and not ok_b:
        print("  VERIFIED: Spec_Fixed satisfies")
        print("    TypeInvariant /\\ RPS /\\ TAR /\\ APC")
        print(f"  across all {sv_f:,} reachable states (complete exploration).")
        print()
        print("  Findings:")
        print("   * RPS/APC: a gateway that caches a user's authorisation must")
        print("     synchronously invalidate on role removal; deferred (TTL)")
        print("     sync leaves an exploitable stale-grant window.")
        print("   * TAR: revocation must atomically cancel pending orders;")
        print("     deferred compensation at ConfirmOrder is too late.")
    print()

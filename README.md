# Security Invariants in Distributed RBAC Systems

**Formal specification, violation traces, and a TLC-equivalent model checker for three
security invariants that hold per-service but break under cross-service concurrency.**

[![verify](https://github.com/UTKARSH698/security-invariants-rbac/actions/workflows/verify.yml/badge.svg)](https://github.com/UTKARSH698/security-invariants-rbac/actions/workflows/verify.yml)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.20686317-blue)](https://doi.org/10.5281/zenodo.20686317)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![Verified](https://img.shields.io/badge/Spec__Fixed-4%2C928%20states%20%E2%80%94%20clean-success)](output/verification_log.txt)

Supplementary material for:

> Batham, U. (2026). *When Local Correctness Is Not Enough: Formalising Security
> Invariant Violations in Distributed RBAC Systems.* Zenodo.
> doi:[10.5281/zenodo.20686317](https://doi.org/10.5281/zenodo.20686317)

---

## Reproduce in one command

```bash
python3 checker/tlc_agrifuture_final.py
```

Expected result (complete state-space exploration, no bound exceeded):

| Specification | States | Result |
|---|---:|---|
| `Spec_Buggy` | 188,160 | **RPS, TAR, APC all violated** |
| `Spec_Fixed` |   4,928 | **No violation — all invariants hold** |

The full captured run is in [`output/verification_log.txt`](output/verification_log.txt).

This is not a claim you have to take on trust: the [`verify`](.github/workflows/verify.yml)
GitHub Actions workflow runs the checker on every push and **fails the build unless the run
reports 188,160 violating states for `Spec_Buggy` and 4,928 clean states for `Spec_Fixed`**.
The badge at the top reflects the latest run.

---

## The three invariants

| | Invariant | Predicate | Broken by |
|---|---|---|---|
| **RPS** | Role-Permission Separation | `cache[s][u] ⊆ permissions(roles[u])` | role revocation while the user holds another role; gateway cache left stale |
| **TAR** | Transaction Atomicity Under Revocation | `pending(o) ⇒ ¬revoked(o.user)` | token revoked while an order is in-flight; compensation deferred to confirm-time |
| **APC** | API Gateway Policy Consistency | `cache[s][u] ⊆ permissions(roles[u])` | admin downgrade while the gateway cache sits inside its TTL window |

Each is a property that every individual service upholds locally, yet the **composed**
system violates under specific interleavings. Step-by-step counterexamples are in
[`traces/`](traces/).

## What the checker does

A breadth-first state-space explorer with TLC-equivalent semantics (it does **not**
parse TLA⁺ syntax, but enqueues every reachable state once and checks every invariant
at every dequeued state). It runs two specifications over the finite instantiation
`Users={u0,u1}, Roles={ADMIN,BUYER,FARMER}, SKUs={sku_A}, InitStock=2, MaxQty=1` —
small enough to explore completely, large enough to surface all three counterexamples.

**A note worth reading:** `Spec_Buggy` reaches **far more** states (188,160) than
`Spec_Fixed` (4,928). Under the fix the gateway cache is a deterministic function of
the role assignment, so cache state collapses; the buggy design admits an explosion of
independent stale-cache configurations. The defect doesn't merely permit unsafe
states — it enlarges the reachable space any informal correctness argument would have
to cover.

## Headline finding

TAR preservation requires `RevokeToken` to cancel pending orders **atomically in the
same transition step**. A design that re-checks revocation only at order confirmation
leaves a reachable, exploitable intermediate state `(revoked ∧ pending)`. This was not
anticipated by the original engineering argument; the checker surfaced it.

## Scope and honesty

This is **forward-looking architectural analysis**, not a forensic audit of running
code. The formal model targets a five-service distributed topology (Identity, Order,
Inventory, API Gateway, Notification); the deployed reference implementation that
motivated the work
([AgriFuture](https://github.com/UTKARSH698/agrifuture-platform)) is a single Express
server with a multi-role RBAC layer. The contribution is the invariant
**specification**, the **violation traces**, and a **machine-checked fix** — at the
architectural level. The concurrent-order race condition observed while building
AgriFuture is what motivated formalising the problem.

One deliberate correction relative to an earlier draft: the invariants are indexed by
**user**, not role label. A per-role predicate `cache[s][r] ⊆ permissions(r)` is
trivially true because `permissions` is a static map; the authorisation decision a
gateway actually makes is over a user's *effective* permission set, which is what
changes under role mutation. The checker and the spec both verify the user-indexed
form.

## Layout

```
security-invariants-rbac/
├── checker/tlc_agrifuture_final.py   BFS model checker (run this)
├── specs/AgriFutureSecurity.tla      TLA+-style module: model, transitions, invariants
├── traces/                           human-readable counterexamples (RPS, TAR, APC)
├── output/verification_log.txt       captured run
├── paper/                            preprint (PDF, TeX, BibTeX)
├── CITATION.cff
└── LICENSE                           MIT
```

## Citing

See [`CITATION.cff`](CITATION.cff), or cite the Zenodo record
[10.5281/zenodo.20686317](https://doi.org/10.5281/zenodo.20686317).

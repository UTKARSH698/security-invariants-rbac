-------------------------- MODULE AgriFutureSecurity --------------------------
(***************************************************************************)
(* TLA+-style specification accompanying:                                  *)
(*                                                                         *)
(*   Batham, U. (2026). "When Local Correctness Is Not Enough:             *)
(*   Formalising Security Invariant Violations in Distributed RBAC         *)
(*   Systems." Zenodo. doi:10.5281/zenodo.20099386                         *)
(*                                                                         *)
(* This module states the model, the buggy and fixed transitions, and the *)
(* three safety invariants RPS, TAR, APC. The machine-checked exploration  *)
(* is performed by the BFS checker in ../checker/tlc_agrifuture_final.py,  *)
(* which implements TLC-equivalent semantics over the finite instantiation *)
(*   Users={u0,u1}, Roles={ADMIN,BUYER,FARMER}, SKUs={sku_A},              *)
(*   InitStock=2, MaxQty=1.                                                *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets

CONSTANTS Users, Roles, Services, SKUs, InitStock, MaxQty

Actions   == {"read","write","delete"}
Resources == {"Orders","Orders_own","Users","Inventory","Inventory_own","Prices"}
Perm      == Actions \X Resources

(* Static role -> permission map. *)
Permissions(r) ==
    CASE r = "ADMIN"  -> { <<"read","Orders">>, <<"write","Orders">>, <<"delete","Orders">>,
                           <<"read","Users">>,  <<"write","Users">>,  <<"delete","Users">>,
                           <<"read","Inventory">>, <<"write","Inventory">> }
      [] r = "BUYER"  -> { <<"read","Orders_own">>, <<"write","Orders_own">>,
                           <<"read","Inventory">>, <<"read","Prices">> }
      [] r = "FARMER" -> { <<"read","Orders_own">>, <<"write","Orders_own">>,
                           <<"read","Inventory_own">>, <<"write","Inventory_own">>,
                           <<"read","Prices">> }
      [] OTHER        -> {}

PolicyFromRoles(R) == UNION { Permissions(r) : r \in R }

Status == {"pending","confirmed","failed"}

VARIABLES roles,        \* roles    : Users -> SUBSET Roles
          sessions,     \* sessions : Users -> [revoked : BOOLEAN]
          orders,       \* orders   : SUBSET (Users \X SKUs \X Nat \X Status)
          inventory,    \* inventory: SKUs -> Nat
          policyCache   \* cache    : Services -> (Users -> SUBSET Perm)

vars == <<roles, sessions, orders, inventory, policyCache>>

Init ==
  /\ roles       = [u \in Users |-> IF u = "u0" THEN {"ADMIN"} ELSE {}]
  /\ sessions    = [u \in Users |-> [revoked |-> FALSE]]
  /\ orders      = {}
  /\ inventory   = [k \in SKUs |-> InitStock]
  /\ policyCache = [s \in Services |-> [u \in Users |-> PolicyFromRoles(roles[u])]]

(***************************************************************************)
(* Transitions shared by both specifications.                              *)
(***************************************************************************)
AssignRole(a, u, r) ==
  /\ "ADMIN" \in roles[a]
  /\ r \notin roles[u]
  /\ roles' = [roles EXCEPT ![u] = @ \cup {r}]
  /\ UNCHANGED <<sessions, orders, inventory, policyCache>>

PlaceOrder(u, k, q) ==
  /\ ~sessions[u].revoked
  /\ "BUYER" \in roles[u]
  /\ inventory[k] >= q
  /\ inventory' = [inventory EXCEPT ![k] = @ - q]
  /\ orders'    = orders \cup { <<u, k, q, "pending">> }
  /\ UNCHANGED <<roles, sessions, policyCache>>

CacheLoad(s, u) ==
  /\ policyCache' = [policyCache EXCEPT ![s][u] = PolicyFromRoles(roles[u])]
  /\ UNCHANGED <<roles, sessions, orders, inventory>>

(***************************************************************************)
(* Buggy variant: cache not invalidated on role removal; revocation does   *)
(* not cancel pending orders.                                              *)
(***************************************************************************)
RevokeRole_Buggy(a, u, r) ==
  /\ "ADMIN" \in roles[a]
  /\ r \in roles[u]
  /\ roles' = [roles EXCEPT ![u] = @ \ {r}]
  /\ UNCHANGED <<sessions, orders, inventory, policyCache>>   \* stale cache

RevokeToken_Buggy(u) ==
  /\ ~sessions[u].revoked
  /\ sessions' = [sessions EXCEPT ![u].revoked = TRUE]
  /\ UNCHANGED <<roles, orders, inventory, policyCache>>      \* pending orders persist

ConfirmOrder_Buggy(o) ==
  /\ o \in orders /\ o[4] = "pending"
  /\ orders' = (orders \ {o}) \cup { <<o[1], o[2], o[3], "confirmed">> }
  /\ UNCHANGED <<roles, sessions, inventory, policyCache>>    \* no revocation re-check

(***************************************************************************)
(* Fixed variant: atomic cache invalidation + atomic order compensation.   *)
(***************************************************************************)
RevokeRole_Fixed(a, u, r) ==
  /\ "ADMIN" \in roles[a]
  /\ r \in roles[u]
  /\ roles'       = [roles EXCEPT ![u] = @ \ {r}]
  /\ policyCache' = [s \in Services |->
                       [policyCache[s] EXCEPT ![u] = PolicyFromRoles(roles'[u])]]
  /\ UNCHANGED <<sessions, orders, inventory>>

RevokeToken_Fixed(u) ==
  /\ ~sessions[u].revoked
  /\ LET pending == { o \in orders : o[1] = u /\ o[4] = "pending" }
     IN /\ sessions'  = [sessions EXCEPT ![u].revoked = TRUE]
        /\ orders'    = (orders \ pending)
                          \cup { <<o[1], o[2], o[3], "failed">> : o \in pending }
        /\ inventory' = [k \in SKUs |->
                           inventory[k] + Cardinality({o \in pending : o[2] = k})]
  /\ UNCHANGED <<roles, policyCache>>

ConfirmOrder_Fixed(o) ==
  /\ o \in orders /\ o[4] = "pending"
  /\ IF sessions[o[1]].revoked
     THEN /\ orders'    = (orders \ {o}) \cup { <<o[1], o[2], o[3], "failed">> }
          /\ inventory' = [inventory EXCEPT ![o[2]] = @ + o[3]]
     ELSE /\ orders'    = (orders \ {o}) \cup { <<o[1], o[2], o[3], "confirmed">> }
          /\ UNCHANGED inventory
  /\ UNCHANGED <<roles, sessions, policyCache>>

(***************************************************************************)
(* Safety invariants.                                                      *)
(***************************************************************************)
TypeOK == /\ \A k \in SKUs : inventory[k] >= 0

RPS == \A s \in Services, u \in Users :
         policyCache[s][u] \subseteq PolicyFromRoles(roles[u])

TAR == \A o \in orders :
         (o[4] = "pending") => ~sessions[o[1]].revoked

APC == \A s \in Services, u \in Users :
         policyCache[s][u] \subseteq PolicyFromRoles(roles[u])

Safety == TypeOK /\ RPS /\ TAR /\ APC
=============================================================================

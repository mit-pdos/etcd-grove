/-
**The appliers' auth queries in the mode `on`** (#102 item 5, 2026-12-22): the specs of `UserGet`, `UserList`, `RoleGet`,
`RoleList` and `AuthStatus`, of the backend applier (`applierV3backend.<M>.querySpec`) and of the base chain's auth
applier (`authApplierV3.<M>.querySpec`, over the quota and backend appliers of `NewUberApplier`'s shape), each answering
of the auth history's latest state (`queryAns`), which it keeps with the log. Beside them the older specs of the same
methods (`Spec/`), which the persistent chain triples take, admit no auth request in the mode `on`
(`adminAdmitted := False`): these are what the queries run by (`AdminQuery.lean`).
`RoleList`, and `RoleGet` of a user who is no administrator (`HasRole`), take the backend's batch lock, so the hook's
critical section (`mPreRest`, `Pre` to `Post`); the others lock nothing.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AuthStepsX
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AuthQueryReq
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AuthLatest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.BaseAuth

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace apply

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **The answer to the query `q`** (persistent) at the history `hs`: an error, one of the auth package's, or no error
and the latest state's, frozen. -/
def queryAns (hs : List auth.AuthState) (q : auth.AuthQuery) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜err ≠ GoInterface.nil⌝ ∗ authErrVarAnyIs err) ∨ ∃ (sta : auth.AuthState) (a : q.Ans),
    ⌜err = GoInterface.nil ∧ hs.getLast? = some sta ∧ auth.authQueryIs sta q a⌝ ∗ authQueryRespRo resp q a)

instance queryAns_persistent (hs : List auth.AuthState) (q : auth.AuthQuery) (resp : Loc) (err : GoInterface) :
    Persistent (queryAns (GF := GF) hs q resp err) := by
  unfold queryAns; infer_instance

/-- **What a query's method returns** beside the answer `Ans` (persistent): the error's facts, a reply with no error, the
reply frozen for the deferred warnings. -/
def queryRet (q : auth.AuthQuery) (resp : Loc) (err : GoInterface) (Ans : IProp GF) : IProp GF :=
  iprop(applyErrIs err ∗ ⌜err = GoInterface.nil → resp ≠ null⌝ ∗ queryRespRo resp err q ∗ Ans)

instance queryRet_persistent (q : auth.AuthQuery) (resp : Loc) (err : GoInterface) (Ans : IProp GF) [Persistent Ans] :
    Persistent (queryRet q resp err Ans) := by
  unfold queryRet; infer_instance

/-- **The auth store `au`'s reads for the queries** (persistent), at every backend `B`: a read that takes the batch lock
is under the gate `G B`, its hook lent `BLq B` (`isAuthQueriesX`). -/
def storeQueriesX (E : AEnv GF) (au : GoInterface) (X : List auth.AuthState → IProp GF) (W : IProp GF)
    (G : mvcc.KBReal → Prop) (BLq : mvcc.KBReal → Loc → backend.RView → IProp GF := noRd) : IProp GF :=
  iprop(∃ ai : GoInterfaceOk, ⌜au = GoInterface.ok ai⌝ ∗
    □ ∀ B : mvcc.KBReal, isAuthQueriesX ai (E.Pk B) E.f E.authMode X W (bkWTFor E) E.RD (G B) (BLq B))

instance storeQueriesX_persistent (E : AEnv GF) (au : GoInterface) (X : List auth.AuthState → IProp GF) (W : IProp GF)
    (G : mvcc.KBReal → Prop) (BLq : mvcc.KBReal → Loc → backend.RView → IProp GF) : Persistent (storeQueriesX E au X W G BLq) := by
  unfold storeQueriesX; infer_instance

/-- **The backend applier `p`'s store's reads** (`backendAuthStepsX`, of the reads). -/
def backendQueriesX (E : AEnv GF) (p : Loc) (X : List auth.AuthState → IProp GF) (W : IProp GF)
    (G : mvcc.KBReal → Prop) (BLq : mvcc.KBReal → Loc → backend.RView → IProp GF := noRd) : IProp GF :=
  iprop(∃ opts : ApplierOptions, structFieldRef applierV3backend go!"options" p ↦□ opts ∗
    storeQueriesX E opts.AuthStore' X W G BLq)

instance backendQueriesX_persistent (E : AEnv GF) (p : Loc) (X : List auth.AuthState → IProp GF) (W : IProp GF)
    (G : mvcc.KBReal → Prop) (BLq : mvcc.KBReal → Loc → backend.RView → IProp GF) : Persistent (backendQueriesX E p X W G BLq) := by
  unfold backendQueriesX; infer_instance

/-- **The base chain's auth applier `pa`** (persistent): over a quota and a backend applier with the options `opts`; its
auth store and the backend's are one, with the check of the administrator at the latest state (`isAuthStoreL`, at the
caller's `L`) and the reads (`storeQueriesX`). -/
def queryBase (E : AEnv GF) (Ch : KChan GF) (pa : Loc) (X : List auth.AuthState → IProp GF) (W : IProp GF)
    (L : List auth.AuthState → IProp GF) (G : mvcc.KBReal → Prop) (BLq : mvcc.KBReal → Loc → backend.RView → IProp GF := noRd) :
    IProp GF :=
  iprop(∃ (opts : ApplierOptions) (pq pb : Loc),
    structFieldRef authApplierV3 go!"applierV3" pa ↦□
      (interface.mkOk (go.GoType.PointerType quotaApplierV3.ty) #pq : GoInterface) ∗
    structFieldRef authApplierV3 go!"as" pa ↦□ opts.AuthStore' ∗
    structFieldRef quotaApplierV3 go!"applierV3" pq ↦□
      (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #pb : GoInterface) ∗
    structFieldRef applierV3backend go!"options" pb ↦□ opts ∗ backendIs E Ch pb ∗
    isAuthStoreL opts.AuthStore' E.RD E.authMode L ∗
    storeQueriesX E opts.AuthStore' X W G BLq)

instance queryBase_persistent (E : AEnv GF) (Ch : KChan GF) (pa : Loc) (X : List auth.AuthState → IProp GF)
    (W : IProp GF) (L : List auth.AuthState → IProp GF) (G : mvcc.KBReal → Prop)
    (BLq : mvcc.KBReal → Loc → backend.RView → IProp GF) : Persistent (queryBase E Ch pa X W L G BLq) := by
  unfold queryBase; infer_instance

/-- **The uber-applier `ua` for the auth queries** (persistent): its base applier's auth layer (`uberBaseAuth`), whose
store's check of the administrator and reads are at the latest state (`isAuthStoreL`, `storeQueriesX`). -/
def uberQueryC (ua : GoInterface) (E : AEnv GF) (Ch : KChan GF) (X : List auth.AuthState → IProp GF) (W : IProp GF)
    (L : List auth.AuthState → IProp GF) (G : mvcc.KBReal → Prop) (BLq : mvcc.KBReal → Loc → backend.RView → IProp GF := noRd) :
    IProp GF :=
  iprop(∃ au le : GoInterface, uberBaseAuth ua E Ch au le ∗ isAuthStoreL au E.RD E.authMode L ∗
    storeQueriesX E au X W G BLq)

instance uberQueryC_persistent (ua : GoInterface) (E : AEnv GF) (Ch : KChan GF) (X : List auth.AuthState → IProp GF)
    (W : IProp GF) (L : List auth.AuthState → IProp GF) (G : mvcc.KBReal → Prop)
    (BLq : mvcc.KBReal → Loc → backend.RView → IProp GF) : Persistent (uberQueryC ua E Ch X W L G BLq) := by
  unfold uberQueryC; infer_instance

/-! ### The backend applier's -/

/-- **`a.UserGet`**: its query, `a.options.AuthStore.UserGet(r)` with a header. -/
abbrev applierV3backend.UserGet.querySpec : Prop :=
  ∀ (G : mvcc.KBReal → Prop) (BLq : mvcc.KBReal → Loc → backend.RView → IProp GF)
    (E : AEnv GF) (Ch : KChan GF) (γa : auth.AuthNames) (X : List auth.AuthState → IProp GF) (W : IProp GF)
    (p : Loc) (r : Loc) (name : GoString) (log : mvcc.Log) (hs : List auth.AuthState),
  E.authMode = .on γa →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ backendIs E Ch p ∗
      backendQueriesX E p X W G BLq ∗ auth.userGetReqIs r name ∗ applyTok E ∗ kvOwn E log ∗
      (auth.authOwnFu γa hs ∗ X hs) ∗ W }}
    (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"UserGet")) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); applyTok E ∗ kvOwn E log ∗
      (auth.authOwnFu γa hs ∗ X hs) ∗ W ∗ queryRet (.userGet name) resp err (queryAns hs (.userGet name) resp err) }}

/-- **`a.UserList`**: the users, with a header. -/
abbrev applierV3backend.UserList.querySpec : Prop :=
  ∀ (G : mvcc.KBReal → Prop) (BLq : mvcc.KBReal → Loc → backend.RView → IProp GF)
    (E : AEnv GF) (Ch : KChan GF) (γa : auth.AuthNames) (X : List auth.AuthState → IProp GF) (W : IProp GF)
    (p : Loc) (r : Loc) (log : mvcc.Log) (hs : List auth.AuthState),
  E.authMode = .on γa →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ backendIs E Ch p ∗
      backendQueriesX E p X W G BLq ∗ applyTok E ∗ kvOwn E log ∗
      (auth.authOwnFu γa hs ∗ X hs) ∗ W }}
    (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"UserList")) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); applyTok E ∗ kvOwn E log ∗
      (auth.authOwnFu γa hs ∗ X hs) ∗ W ∗ queryRet .userList resp err (queryAns hs .userList resp err) }}

/-- **`a.RoleGet`**: the role's permissions, with a header; for the roles there is a store contract for (`auth.AuthQuery.served`). -/
abbrev applierV3backend.RoleGet.querySpec : Prop :=
  ∀ (G : mvcc.KBReal → Prop) (BLq : mvcc.KBReal → Loc → backend.RView → IProp GF)
    (E : AEnv GF) (Ch : KChan GF) (γa : auth.AuthNames) (X : List auth.AuthState → IProp GF) (W : IProp GF)
    (p : Loc) (r : Loc) (role : GoString) (log : mvcc.Log) (hs : List auth.AuthState),
  E.authMode = .on γa → (auth.AuthQuery.roleGet role).served →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ backendIs E Ch p ∗
      backendQueriesX E p X W G BLq ∗ auth.roleGetReqIs r role ∗ applyTok E ∗ kvOwn E log ∗
      (auth.authOwnFu γa hs ∗ X hs) ∗ W }}
    (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"RoleGet")) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); applyTok E ∗ kvOwn E log ∗
      (auth.authOwnFu γa hs ∗ X hs) ∗ W ∗ queryRet (.roleGet role) resp err (queryAns hs (.roleGet role) resp err) }}

/-- **`a.RoleList`**: the roles, with a header; under the batch lock. -/
abbrev applierV3backend.RoleList.querySpec : Prop :=
  ∀ (G : mvcc.KBReal → Prop) (BLq : mvcc.KBReal → Loc → backend.RView → IProp GF)
    (E : AEnv GF) (Ch : KChan GF) (γa : auth.AuthNames) (X : List auth.AuthState → IProp GF) (W : IProp GF)
    (p : Loc) (r : Loc) (log : mvcc.Log) (hs : List auth.AuthState) (Pre Q Post : IProp GF),
  E.authMode = .on γa → (∀ B, E.BkTie B ⊢ ⌜G B⌝) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ backendIs E Ch p ∗
      backendQueriesX E p X W G BLq ∗ applyTok E ∗ mPreRest E log Pre Q Post BLq ∗ bkWTFor E ∗ bkWTFor E ∗
      (auth.authOwnFu γa hs ∗ X hs) ∗ W }}
    (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"RoleList")) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); applyTok E ∗ kvOwn E log ∗ (Post ∨ Pre) ∗
      (auth.authOwnFu γa hs ∗ X hs) ∗ W ∗ queryRet .roleList resp err (queryAns hs .roleList resp err) }}

/-- **`a.AuthStatus`**: whether auth is on and the auth revision, with a header. -/
abbrev applierV3backend.AuthStatus.querySpec : Prop :=
  ∀ (G : mvcc.KBReal → Prop) (BLq : mvcc.KBReal → Loc → backend.RView → IProp GF)
    (E : AEnv GF) (Ch : KChan GF) (γa : auth.AuthNames) (X : List auth.AuthState → IProp GF) (W : IProp GF)
    (p : Loc) (log : mvcc.Log) (hs : List auth.AuthState),
  E.authMode = .on γa →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ backendIs E Ch p ∗
      backendQueriesX E p X W G BLq ∗ applyTok E ∗ kvOwn E log ∗
      (auth.authOwnFu γa hs ∗ X hs) ∗ W }}
    (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"AuthStatus")) (Val #()))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); applyTok E ∗ kvOwn E log ∗
      (auth.authOwnFu γa hs ∗ X hs) ∗ W ∗ queryRet .authStatus resp err (queryAns hs .authStatus resp err) }}

/-! ### The base chain's auth applier's -/

/-- **`aa.UserGet`**: the inner applier's if the principal is an administrator or the user named; else its error, an empty reply, and `authInfo` cleared. -/
abbrev authApplierV3.UserGet.querySpec : Prop :=
  ∀ (G : mvcc.KBReal → Prop) (BLq : mvcc.KBReal → Loc → backend.RView → IProp GF)
    (E : AEnv GF) (Ch : KChan GF) (γa : auth.AuthNames) (X : List auth.AuthState → IProp GF) (W : IProp GF)
    (L : List auth.AuthState → IProp GF) (p : Loc) (r : Loc) (name : GoString) (log : mvcc.Log) (hs : List auth.AuthState)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo),
  E.authMode = .on γa → 
  (∀ h, (auth.authOwnFu γa h ∗ X h) ∗ W ⊢ L h ∗ (L h -∗ (auth.authOwnFu γa h ∗ X h) ∗ W)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ queryBase E Ch p X W L G BLq ∗ auth.userGetReqIs r name ∗
      applyTok E ∗ kvOwn E log ∗
      structFieldRef authApplierV3 go!"authInfo" p ↦ info ∗ (auth.authOwnFu γa hs ∗ X hs) ∗ W }}
    (App (Val (p @!! go.GoType.PointerType authApplierV3.ty @!! go!"UserGet")) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); applyTok E ∗ kvOwn E log ∗
      (∃ info' : go_etcd_io.etcd.server.v3.auth.AuthInfo, structFieldRef authApplierV3 go!"authInfo" p ↦ info') ∗
      (auth.authOwnFu γa hs ∗ X hs) ∗ W ∗ queryRet (.userGet name) resp err (queryOut hs info.Username' (.userGet name) resp err) }}

/-- **`aa.UserList`**: promoted, with no check of its own (`Apply` has made it, `needAdminPermission`). -/
abbrev authApplierV3.UserList.querySpec : Prop :=
  ∀ (G : mvcc.KBReal → Prop) (BLq : mvcc.KBReal → Loc → backend.RView → IProp GF)
    (E : AEnv GF) (Ch : KChan GF) (γa : auth.AuthNames) (X : List auth.AuthState → IProp GF) (W : IProp GF)
    (L : List auth.AuthState → IProp GF) (p : Loc) (r : Loc) (log : mvcc.Log) (hs : List auth.AuthState)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo),
  E.authMode = .on γa → 
  (∀ h, (auth.authOwnFu γa h ∗ X h) ∗ W ⊢ L h ∗ (L h -∗ (auth.authOwnFu γa h ∗ X h) ∗ W)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ queryBase E Ch p X W L G BLq ∗
      applyTok E ∗ kvOwn E log ∗
      structFieldRef authApplierV3 go!"authInfo" p ↦ info ∗ (auth.authOwnFu γa hs ∗ X hs) ∗ W }}
    (App (Val (p @!! go.GoType.PointerType authApplierV3.ty @!! go!"UserList")) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); applyTok E ∗ kvOwn E log ∗
      (∃ info' : go_etcd_io.etcd.server.v3.auth.AuthInfo, structFieldRef authApplierV3 go!"authInfo" p ↦ info') ∗
      (auth.authOwnFu γa hs ∗ X hs) ∗ W ∗ queryRet .userList resp err (queryOut hs [] .userList resp err) }}

/-- **`aa.RoleGet`**: the inner applier's if the principal is an administrator or has the role (`HasRole`, under the batch lock); else its error, an empty reply, and `authInfo` cleared. -/
abbrev authApplierV3.RoleGet.querySpec : Prop :=
  ∀ (G : mvcc.KBReal → Prop) (BLq : mvcc.KBReal → Loc → backend.RView → IProp GF)
    (E : AEnv GF) (Ch : KChan GF) (γa : auth.AuthNames) (X : List auth.AuthState → IProp GF) (W : IProp GF)
    (L : List auth.AuthState → IProp GF) (p : Loc) (r : Loc) (role : GoString) (log : mvcc.Log) (hs : List auth.AuthState) (Pre Q Post : IProp GF)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo),
  E.authMode = .on γa → (∀ B, E.BkTie B ⊢ ⌜G B⌝) →
  (auth.AuthQuery.roleGet role).served →
  (∀ h, (auth.authOwnFu γa h ∗ X h) ∗ W ⊢ L h ∗ (L h -∗ (auth.authOwnFu γa h ∗ X h) ∗ W)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ queryBase E Ch p X W L G BLq ∗ auth.roleGetReqIs r role ∗
      applyTok E ∗ mPreRest E log Pre Q Post BLq ∗ bkWTFor E ∗ bkWTFor E ∗
      structFieldRef authApplierV3 go!"authInfo" p ↦ info ∗ (auth.authOwnFu γa hs ∗ X hs) ∗ W }}
    (App (Val (p @!! go.GoType.PointerType authApplierV3.ty @!! go!"RoleGet")) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); applyTok E ∗ kvOwn E log ∗ (Post ∨ Pre) ∗
      (∃ info' : go_etcd_io.etcd.server.v3.auth.AuthInfo, structFieldRef authApplierV3 go!"authInfo" p ↦ info') ∗
      (auth.authOwnFu γa hs ∗ X hs) ∗ W ∗ queryRet (.roleGet role) resp err (queryOut hs info.Username' (.roleGet role) resp err) }}

/-- **`aa.RoleList`**: promoted, with no check of its own (`Apply` has made it, `needAdminPermission`). -/
abbrev authApplierV3.RoleList.querySpec : Prop :=
  ∀ (G : mvcc.KBReal → Prop) (BLq : mvcc.KBReal → Loc → backend.RView → IProp GF)
    (E : AEnv GF) (Ch : KChan GF) (γa : auth.AuthNames) (X : List auth.AuthState → IProp GF) (W : IProp GF)
    (L : List auth.AuthState → IProp GF) (p : Loc) (r : Loc) (log : mvcc.Log) (hs : List auth.AuthState) (Pre Q Post : IProp GF)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo),
  E.authMode = .on γa → (∀ B, E.BkTie B ⊢ ⌜G B⌝) →
  (∀ h, (auth.authOwnFu γa h ∗ X h) ∗ W ⊢ L h ∗ (L h -∗ (auth.authOwnFu γa h ∗ X h) ∗ W)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ queryBase E Ch p X W L G BLq ∗
      applyTok E ∗ mPreRest E log Pre Q Post BLq ∗ bkWTFor E ∗ bkWTFor E ∗
      structFieldRef authApplierV3 go!"authInfo" p ↦ info ∗ (auth.authOwnFu γa hs ∗ X hs) ∗ W }}
    (App (Val (p @!! go.GoType.PointerType authApplierV3.ty @!! go!"RoleList")) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); applyTok E ∗ kvOwn E log ∗ (Post ∨ Pre) ∗
      (∃ info' : go_etcd_io.etcd.server.v3.auth.AuthInfo, structFieldRef authApplierV3 go!"authInfo" p ↦ info') ∗
      (auth.authOwnFu γa hs ∗ X hs) ∗ W ∗ queryRet .roleList resp err (queryOut hs [] .roleList resp err) }}

/-- **`aa.AuthStatus`**: promoted, with no check of its own. -/
abbrev authApplierV3.AuthStatus.querySpec : Prop :=
  ∀ (G : mvcc.KBReal → Prop) (BLq : mvcc.KBReal → Loc → backend.RView → IProp GF)
    (E : AEnv GF) (Ch : KChan GF) (γa : auth.AuthNames) (X : List auth.AuthState → IProp GF) (W : IProp GF)
    (L : List auth.AuthState → IProp GF) (p : Loc) (log : mvcc.Log) (hs : List auth.AuthState)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo),
  E.authMode = .on γa → 
  (∀ h, (auth.authOwnFu γa h ∗ X h) ∗ W ⊢ L h ∗ (L h -∗ (auth.authOwnFu γa h ∗ X h) ∗ W)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ queryBase E Ch p X W L G BLq ∗
      applyTok E ∗ kvOwn E log ∗
      structFieldRef authApplierV3 go!"authInfo" p ↦ info ∗ (auth.authOwnFu γa hs ∗ X hs) ∗ W }}
    (App (Val (p @!! go.GoType.PointerType authApplierV3.ty @!! go!"AuthStatus")) (Val #()))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); applyTok E ∗ kvOwn E log ∗
      (∃ info' : go_etcd_io.etcd.server.v3.auth.AuthInfo, structFieldRef authApplierV3 go!"authInfo" p ↦ info') ∗
      (auth.authOwnFu γa hs ∗ X hs) ∗ W ∗ queryRet .authStatus resp err (queryOut hs [] .authStatus resp err) }}

end apply
end EtcdGrove
end Perennial

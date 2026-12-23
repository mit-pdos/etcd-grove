/-
**The admin requests through the applier chain in the mode `on`** (the auth plan's E2m,
2026-10-26; `notes/decisions.md`, "E2m of the auth plan"). Lean-first (no Rocq counterpart).

E2l's fuel triples (`AuthFuel.lean`) are the backend applier's (`applierV3backend.X.fuelSpec`): in
the mode `on γa`, from the admin side's authority with its fuel (`auth.authOwnFu γa hs`), one time
receipt and the store's write resource `W`, the request performs the model's step or its refusal
(`auth.adminOutFu`). Here they are lifted to an applier value of any chain (`applierAdmin E c a W`):
none of the wrappers overrides the five requests `examples/lib/authwork`'s `SetUp` sends (`UserAdd`,
`RoleAdd`, `UserGrantRole`, `RoleGrantPermission`, `AuthEnable`: `quota.go`, `capped.go`,
`corrupt.go`, `auth.go`), so each wrapper's method is the inner applier's (promoted), and the triple
of the wrapper follows from the inner's with the wrapper's field `applierV3` read-only
(`applierAdmin_quota`, `_capped`, `_corrupt`, `_auth`). The backend's is E2v's fuel triples carrying
the tie (`applierAdmin_backendX`; E2l's plain ones, `applierAdmin_backend`, went in E3c: `AuthEnable`'s
result is at the flag of the latest state, `authEnableR`, which only the tie-carrying store gives).

It is a separate persistent fact beside `applierSpec` (as `isAuthSteps` beside `isAuthStore`):
the admin side's authority, its fuel and `W` are the apply thread's resources (`srvAuthApplyRes`,
`InvApplier.lean`'s `srvApplyKV`), which `applierSpec`'s 28 users do not have, and `applierSpec`'s
admin clauses stay what the mode `off` needs. What is left to `dispatch` (not done): taking the
receipt at a Go step and these triples for the admin kinds in the mode `on`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AuthFuel
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AuthStepsX
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Packaging
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.InvUber
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AdminReplyRo
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AuthQueryReq

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace apply

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3 go_etcd_io.etcd.server.v3.etcdserver.apply
  go_etcd_io.etcd.api.v3

/-- **An admin request of `SetUp`'s five** (the auth plan's E2m), with its arguments; and (C1's
A2, 2026-10-28) an `Authenticate`, with the user's name and the token's prefix. -/
inductive AdminReq where
  | userAdd (name : GoString) (nob : Bool)
  | roleAdd (name : GoString)
  | userGrantRole (user role : GoString)
  | roleGrantPermission (name : GoString) (w : Option auth.PermW)
  | authEnable
  | authenticate (name pre : GoString)
  /-- (nomode D3, 2026-11-28) the six other admin requests -/
  | authDisable
  | userDelete (name : GoString)
  | userChangePassword (name pw hpw : GoString)
  | userRevokeRole (name role : GoString)
  | roleDelete (role : GoString)
  | roleRevokePermission (role key rangeEnd : GoString)
  /-- (#102 item 5, 2026-12-22) the auth queries (`auth.AuthQuery`), `UserGet` and `RoleGet` with the asking user, whom the
  auth layer checks itself -/
  | userGet (user name : GoString)
  | userList
  | roleGet (user role : GoString)
  | roleList
  | authStatus

/-- An admin request proper: no auth query (`isAuthStepsX`'s steps, which `adminTriples` is about). -/
@[reducible] def AdminReq.isStep : AdminReq → Prop
  | .userGet _ _ | .userList | .roleGet _ _ | .roleList | .authStatus => False
  | _ => True

/-- The auth layer's principal `info` is the asking user (`UserGet`, `RoleGet`: `authApplierV3` reads it). -/
@[reducible] def AdminReq.infoOk [GooseExts] (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) : AdminReq → Prop
  | .userGet u _ | .roleGet u _ => info.Username' = u
  | _ => True

/-- The applier's method the request runs. -/
@[reducible] def AdminReq.method : AdminReq → GoString
  | .userAdd _ _ => go!"UserAdd"
  | .roleAdd _ => go!"RoleAdd"
  | .userGrantRole _ _ => go!"UserGrantRole"
  | .roleGrantPermission _ _ => go!"RoleGrantPermission"
  | .authEnable => go!"AuthEnable"
  | .authenticate _ _ => go!"Authenticate"
  | .authDisable => go!"AuthDisable"
  | .userDelete _ => go!"UserDelete"
  | .userChangePassword _ _ _ => go!"UserChangePassword"
  | .userRevokeRole _ _ => go!"UserRevokeRole"
  | .roleDelete _ => go!"RoleDelete"
  | .roleRevokePermission _ _ _ => go!"RoleRevokePermission"
  | .userGet _ _ => go!"UserGet"
  | .userList => go!"UserList"
  | .roleGet _ _ => go!"RoleGet"
  | .roleList => go!"RoleList"
  | .authStatus => go!"AuthStatus"

/-- The request's name within bbolt's key bound where the step adds a record of that name
(`UserAdd`, `RoleAdd`; nomode D3: a rewrite of an existing record takes
`auth.userKeysOk`/`roleKeysOk` from the fuel instead);
(2026-10-30) an `Authenticate`'s token prefix one the provider makes (`auth.tokPrefixOk`); (S0's
F4, 2026-11-12) a `UserGrantRole`'s role valid UTF-8 (the decoded request's, `irrUtf8`). -/
@[reducible] def AdminReq.nameOk : AdminReq → Prop
  | .userAdd n nob => n.length ≤ backend.maxKeySize
  | .roleAdd n => n.length ≤ backend.maxKeySize
  | .userGrantRole _ ro => utf8Valid ro
  | .roleGrantPermission _ _ => True
  | .authEnable => True
  | .authenticate _ pre => auth.tokPrefixOk pre
  | .authDisable => True
  | .userDelete _ => True
  | .userChangePassword _ _ _ => True
  | .userRevokeRole _ _ => True
  | .roleDelete _ => True
  | .roleRevokePermission _ _ _ => True
  | .userGet _ _ => True
  | .userList => True
  | .roleGet _ _ => True
  | .roleList => True
  | .authStatus => True

/-- **The admin gate** (D11 (β′), `notes/specs-only/ledger.md`): every request but `Authenticate`
(which writes no auth bucket) and the auth queries (whose contract is made where the gate is known) needs the gate `G` (`isAuthStepsX`'s); `True` at the default.
Invariant served: **I-L** (`notes/crash-dev/v1-review.md`): at the server, `G := (ρ.kv.au = true)`, so with
auth's mode-off store (`au = false`) no admin write reaches the auth buckets, whose view `Pr` keeps. -/
@[reducible] def AdminReq.gate (G : Prop) : AdminReq → Prop
  | .authenticate _ _ => True
  | .userGet _ _ | .userList | .roleGet _ _ | .roleList | .authStatus => True
  | _ => G

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The type of the response the method returns (a pointer to it, in `Result.Resp`). -/
@[reducible] def AdminReq.respTy : AdminReq → go.GoType
  | .userAdd _ _ => etcdserverpb.AuthUserAddResponse.ty
  | .roleAdd _ => etcdserverpb.AuthRoleAddResponse.ty
  | .userGrantRole _ _ => etcdserverpb.AuthUserGrantRoleResponse.ty
  | .roleGrantPermission _ _ => etcdserverpb.AuthRoleGrantPermissionResponse.ty
  | .authEnable => etcdserverpb.AuthEnableResponse.ty
  | .authenticate _ _ => etcdserverpb.AuthenticateResponse.ty
  | .authDisable => etcdserverpb.AuthDisableResponse.ty
  | .userDelete _ => etcdserverpb.AuthUserDeleteResponse.ty
  | .userChangePassword _ _ _ => etcdserverpb.AuthUserChangePasswordResponse.ty
  | .userRevokeRole _ _ => etcdserverpb.AuthUserRevokeRoleResponse.ty
  | .roleDelete _ => etcdserverpb.AuthRoleDeleteResponse.ty
  | .roleRevokePermission _ _ _ => etcdserverpb.AuthRoleRevokePermissionResponse.ty
  | .userGet _ _ => etcdserverpb.AuthUserGetResponse.ty
  | .userList => etcdserverpb.AuthUserListResponse.ty
  | .roleGet _ _ => etcdserverpb.AuthRoleGetResponse.ty
  | .roleList => etcdserverpb.AuthRoleListResponse.ty
  | .authStatus => etcdserverpb.AuthStatusResponse.ty

/-- The method's argument: the request `r`, or none (`AuthEnable()`). -/
@[reducible] def AdminReq.arg (r : Loc) : AdminReq → val
  | .authEnable => #()
  | .authDisable => #()
  | .authStatus => #()
  | _ => #r

/-- The request `r` holds the request (read-only: the auth package's request models). -/
@[reducible] def AdminReq.reqIs (r : Loc) : AdminReq → IProp GF
  | .userAdd n nob => iprop(auth.userAddReqIs r n nob ∗ auth.userAddSure r)
  | .roleAdd n => auth.roleAddReqIs r n
  | .userGrantRole u ro => auth.userGrantRoleReqIs r u ro
  | .roleGrantPermission n w => auth.roleGrantPermissionReqIs r n w
  | .authEnable => iprop(True)
  | .authenticate n pre => iprop(∃ am : AuthenticateModel, authenticateIs r am ∗
      ⌜am.name = n ∧ am.simpleToken = pre⌝)
  | .authDisable => iprop(True)
  | .userDelete n => auth.userDeleteReqIs r n
  | .userChangePassword n pw hpw => auth.userChangePasswordReqIs r n pw hpw
  | .userRevokeRole n ro => auth.userRevokeRoleReqIs r n ro
  | .roleDelete ro => auth.roleDeleteReqIs r ro
  | .roleRevokePermission ro k e => auth.roleRevokePermissionReqIs r ro k e
  | .userGet _ n => auth.userGetReqIs r n
  | .roleGet _ ro => auth.roleGetReqIs r ro
  | .userList | .roleList | .authStatus => iprop(True)

/-- **What the request needs besides `mPre`** (C1's A2, 2026-10-28): for an `Authenticate`, an
index `x` that `ConsistentIndex()` returns under the resource it borrows from the critical section's
precondition `Pre` (`ciSplitAt`), and the right to issue the token `<prefix>.<x>`; (H5) for the
five that may append to the history `hs`, the cap's permission for their step (`auth.capNextM`;
`AuthEnable`'s at the flag the latest state has, `auth.authEnableOwnR`). -/
@[reducible] def AdminReq.extraPre (E : AEnv GF) (γa : auth.AuthNames) (hs : List auth.AuthState)
    (Pre : IProp GF) : AdminReq → IProp GF
  | .userAdd n nob => auth.capNextM (.on γa) hs (auth.stepOf (auth.userAddF n nob))
  | .roleAdd n => auth.capNextM (.on γa) hs (auth.stepOf (auth.roleAddF n))
  | .userGrantRole u ro => auth.capNextM (.on γa) hs (auth.userGrantRoleR u ro)
  | .roleGrantPermission n w => auth.capNextM (.on γa) hs (auth.roleGrantPermissionR n w)
  | .authEnable => auth.capNextM (.on γa) hs auth.authEnableOwnR
  | .authenticate n pre => iprop(∃ x : w64, ciSplitAt E Pre x ∗
      auth.tokFresh γa (auth.simpleTok pre x) n ∗ ⌜1 ≤ uint.Z x⌝)
  | .authDisable => auth.capNextM (.on γa) hs (auth.ownFlagR auth.authDisableF)
  | .userDelete n => auth.capNextM (.on γa) hs (auth.ownFlagR (fun en => auth.userDeleteF en n))
  | .userChangePassword n pw hpw => auth.capNextM (.on γa) hs (auth.stepOf (auth.userChangePasswordF n (auth.selectPwOk pw hpw) (auth.selectPwBytes pw hpw)))
  | .userRevokeRole n ro =>
      auth.capNextM (.on γa) hs (auth.ownFlagR (fun en => auth.userRevokeRoleF en n ro))
  | .roleDelete ro => auth.capNextM (.on γa) hs (auth.ownFlagR (fun en => auth.roleDeleteF en ro))
  | .roleRevokePermission ro k e => auth.capNextM (.on γa) hs (auth.roleRevokePermissionR ro k e)
  | .userGet _ _ | .userList | .roleGet _ _ | .roleList | .authStatus => iprop(True)

/-- **The request's result** with the error `err` for the authority family `Own` (E2l's
`adminOutFu` at `Own = auth.authOwnFu`; E2v: an authority carrying a resource of its history,
`auth.adminOutX`): the step on the latest recorded state (`Own` after it), or the model's
refusal; (C1's A2) an `Authenticate`'s, at its response `resp`: the authority as it was and
`authnOut`. (T10 step 2) `k` is the no-lock fact of the admin triple's `mPostF`: with it, the step
kept the authority (`AdminReq.result_keep`): an error, or `AuthEnable` already enabled. (#102 item 5) An auth query's:
the authority as it was, the reply for the warnings (`queryRespRo`) and the answer (`queryOut`). -/
@[reducible] def AdminReq.result (Own : auth.AuthNames → List auth.AuthState → IProp GF)
    (γa : auth.AuthNames) (M : auth.AuthMode) (hs : List auth.AuthState) (resp : Loc)
    (err : GoInterface) (k : Prop) : AdminReq → IProp GF
  | .userAdd n nob => iprop(auth.adminOutX (.on γa) (Own γa) hs (auth.stepOf (auth.userAddF n nob)) auth.noExtra err ∗
      ⌜err = GoInterface.nil → resp ≠ null⌝ ∗ ⌜k → err ≠ GoInterface.nil⌝)
  | .roleAdd n => iprop(auth.adminOutX (.on γa) (Own γa) hs (auth.stepOf (auth.roleAddF n)) auth.noExtra err ∗
      ⌜err = GoInterface.nil → resp ≠ null⌝ ∗ ⌜k → err ≠ GoInterface.nil⌝)
  | .userGrantRole u ro => iprop(auth.adminOutX (.on γa) (Own γa) hs (auth.userGrantRoleR u ro) auth.noExtra err ∗
      ⌜err = GoInterface.nil → resp ≠ null⌝ ∗ ⌜k → err ≠ GoInterface.nil⌝)
  | .roleGrantPermission n w =>
      iprop(auth.adminOutX (.on γa) (Own γa) hs (auth.roleGrantPermissionR n w) auth.noExtra err ∗
        ⌜err = GoInterface.nil → resp ≠ null⌝ ∗ ⌜k → err ≠ GoInterface.nil⌝)
  | .authEnable => iprop(∃ en : Bool, auth.enabledVerdict M en ∗
      auth.adminOutX (.on γa) (Own γa) hs (authEnableR M en) auth.noExtra err ∗
      ⌜err = GoInterface.nil → resp ≠ null⌝ ∗ ⌜k → en = true⌝)
  | .authenticate n _ => iprop(Own γa hs ∗ authnOut γa n resp err)
  | .authDisable => iprop(∃ en : Bool, auth.enabledVerdict M en ∗
      auth.adminOutX (.on γa) (Own γa) hs (flagR M en (auth.stepOf (auth.authDisableF en)))
        auth.noExtra err ∗
      ⌜err = GoInterface.nil → resp ≠ null⌝ ∗ ⌜k → en = false⌝)
  | .userDelete n => iprop(∃ en : Bool, auth.enabledVerdict M en ∗
      auth.adminOutX (.on γa) (Own γa) hs (flagR M en (auth.stepOf (auth.userDeleteF en n)))
        auth.noExtra err ∗
      ⌜err = GoInterface.nil → resp ≠ null⌝ ∗ ⌜k → err ≠ GoInterface.nil⌝)
  | .userChangePassword n pw hpw =>
      iprop(auth.adminOutX (.on γa) (Own γa) hs (auth.stepOf (auth.userChangePasswordF n (auth.selectPwOk pw hpw) (auth.selectPwBytes pw hpw))) auth.noExtra err ∗
        ⌜err = GoInterface.nil → resp ≠ null⌝ ∗ ⌜k → err ≠ GoInterface.nil⌝)
  | .userRevokeRole n ro => iprop(∃ en : Bool, auth.enabledVerdict M en ∗
      auth.adminOutX (.on γa) (Own γa) hs (flagR M en (auth.stepOf (auth.userRevokeRoleF en n ro)))
        auth.noExtra err ∗
      ⌜err = GoInterface.nil → resp ≠ null⌝ ∗ ⌜k → err ≠ GoInterface.nil⌝)
  | .roleDelete ro => iprop(∃ en : Bool, auth.enabledVerdict M en ∗
      auth.adminOutX (.on γa) (Own γa) hs (flagR M en (auth.stepOf (auth.roleDeleteF en ro)))
        auth.noExtra err ∗
      ⌜err = GoInterface.nil → resp ≠ null⌝ ∗ ⌜k → err ≠ GoInterface.nil⌝)
  | .roleRevokePermission ro key e =>
      iprop(auth.adminOutX (.on γa) (Own γa) hs (auth.roleRevokePermissionR ro key e) auth.noExtra err ∗
        ⌜err = GoInterface.nil → resp ≠ null⌝ ∗ ⌜k → err ≠ GoInterface.nil⌝)
  | .userGet u n => iprop(Own γa hs ∗ ⌜err = GoInterface.nil → resp ≠ null⌝ ∗
      queryRespRo resp err (.userGet n) ∗ queryOut hs u (.userGet n) resp err)
  | .userList => iprop(Own γa hs ∗ ⌜err = GoInterface.nil → resp ≠ null⌝ ∗
      queryRespRo resp err .userList ∗ queryOut hs [] .userList resp err)
  | .roleGet u n => iprop(Own γa hs ∗ ⌜err = GoInterface.nil → resp ≠ null⌝ ∗
      queryRespRo resp err (.roleGet n) ∗ queryOut hs u (.roleGet n) resp err)
  | .roleList => iprop(Own γa hs ∗ ⌜err = GoInterface.nil → resp ≠ null⌝ ∗
      queryRespRo resp err .roleList ∗ queryOut hs [] .roleList resp err)
  | .authStatus => iprop(Own γa hs ∗ ⌜err = GoInterface.nil → resp ≠ null⌝ ∗
      queryRespRo resp err .authStatus ∗ queryOut hs [] .authStatus resp err)

/-- **The request's reply, frozen unless it failed** (#81 R-W D8/D9, ledger 2026-12-05): the eleven
requests whose reply the backend completes (`resp.Header = a.newHeader()`), at their reply types
(`adminRespRo`); an `Authenticate`'s, nothing here (its response is `authnOut`'s). What `dispatch`'s
deferred `proto.Size` of the reply lends (F1). -/
@[reducible] def AdminReq.respRo (resp : Loc) (err : GoInterface) : AdminReq → IProp GF
  | .userAdd _ _ => adminRespRo (EtcdPb.pbAuthUserAddRespC (GF := GF)) resp err
  | .roleAdd _ => adminRespRo (EtcdPb.pbAuthRoleAddRespC (GF := GF)) resp err
  | .userGrantRole _ _ => adminRespRo (EtcdPb.pbAuthUserGrantRoleRespC (GF := GF)) resp err
  | .roleGrantPermission _ _ => adminRespRo (EtcdPb.pbAuthRoleGrantPermissionRespC (GF := GF)) resp err
  | .authEnable => adminRespRo (EtcdPb.pbAuthEnableRespC (GF := GF)) resp err
  | .authenticate _ _ => iprop(True)
  | .authDisable => adminRespRo (EtcdPb.pbAuthDisableRespC (GF := GF)) resp err
  | .userDelete _ => adminRespRo (EtcdPb.pbAuthUserDeleteRespC (GF := GF)) resp err
  | .userChangePassword _ _ _ => adminRespRo (EtcdPb.pbAuthUserChangePasswordRespC (GF := GF)) resp err
  | .userRevokeRole _ _ => adminRespRo (EtcdPb.pbAuthUserRevokeRoleRespC (GF := GF)) resp err
  | .roleDelete _ => adminRespRo (EtcdPb.pbAuthRoleDeleteRespC (GF := GF)) resp err
  | .roleRevokePermission _ _ _ => adminRespRo (EtcdPb.pbAuthRoleRevokePermissionRespC (GF := GF)) resp err
  | .userGet _ _ => adminRespRo (EtcdPb.pbAuthUserGetRespC (GF := GF)) resp err
  | .userList => adminRespRo (EtcdPb.pbAuthUserListRespC (GF := GF)) resp err
  | .roleGet _ _ => adminRespRo (EtcdPb.pbAuthRoleGetRespC (GF := GF)) resp err
  | .roleList => adminRespRo (EtcdPb.pbAuthRoleListRespC (GF := GF)) resp err
  | .authStatus => adminRespRo (EtcdPb.pbAuthStatusRespC (GF := GF)) resp err

instance AdminReq.respRo_persistent (resp : Loc) (err : GoInterface) (ar : AdminReq) :
    Persistent (ar.respRo (GF := GF) resp err) := by
  cases ar <;> simp only [AdminReq.respRo] <;> infer_instance

/-- (I-L; D67 4b+3c, ledger "the mode is the request restriction `au`", 2026-12-13) **The read a request's contract may
lend the hook**: an `Authenticate`'s any (it runs no hook: the no-write continuation, so the KV arm's `bkRd` too), every
other request's none (`noRd`: the auth store's write chain runs the hook unlent). -/
@[reducible] def AdminReq.blOk : AdminReq → (mvcc.KBReal → Loc → backend.RView → IProp GF) → Prop
  | .authenticate _ _, _ => True
  | _, BLf => BLf = noRd

/-- `blOk` of a request that is not an `Authenticate`, from `BLf = noRd`. -/
theorem AdminReq.blOk_of_noRd (ar : AdminReq) {BLf : mvcc.KBReal → Loc → backend.RView → IProp GF}
    (h : BLf = noRd) : ar.blOk BLf := by
  subst h; cases ar <;> simp [AdminReq.blOk]

/-- **The admin triples of the `applierV3` value `ai` of the chain `c`** in the mode `on γa`
(see the file header), with the store's write resource `W` and the authority family `Own` (E2l's
`auth.authOwnFu`, or E2v's with the tie), of a request that is no auth query (`isStep`; a query's
contract is made per call, `AdminQuery.lean`); (C1's A2) and what the request needs besides
(`AdminReq.extraPre`). (Strict M1, 2026-11-06: the thread's token in and back, as the fuel
triples', beside `mPre`/`mPost`.) -/
def adminTriples (E : AEnv GF) (c : Chain) (ai : GoInterfaceOk) (W : IProp GF)
    (Own : auth.AuthNames → List auth.AuthState → IProp GF) (G : Prop := True) : IProp GF :=
  iprop(□ ∀ (ar : AdminReq) (r : Loc) (γa : auth.AuthNames) (hs : List auth.AuthState)
      (log : mvcc.Log) (Pre Q Post : IProp GF) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
      (BLf : mvcc.KBReal → Loc → backend.RView → IProp GF),
    ⌜E.authMode = .on γa ∧ receiptBound GF ≤ 2 ^ 48 ∧ ar.nameOk ∧ ar.gate G ∧ ar.blOk BLf ∧ ar.isStep⌝ -∗
    {{ ar.reqIs r ∗ Own γa hs ∗ ⧗ 1 ∗ adminWTs E ∗ W ∗ apply.applyTok E ∗ mPre E c (.ok ai) info log Pre Q Post BLf ∗
        ar.extraPre E γa hs Pre }}
      (App (Val #(methods ai.ty ar.method ai.v)) (Val (ar.arg r)))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      apply.applyTok E ∗ applyErrIs err ∗ W ∗ ar.respRo resp err ∗
      ∃ k : Prop, mPostF E c (.ok ai) log Pre Post k ∗ ar.result Own γa E.authMode hs resp err k }})

instance adminTriples_persistent (E : AEnv GF) (c : Chain) (ai : GoInterfaceOk) (W : IProp GF)
    (Own : auth.AuthNames → List auth.AuthState → IProp GF) (G : Prop) :
    Persistent (adminTriples E c ai W Own G) := by
  unfold adminTriples; infer_instance

/-- **An admin triple's result with its no-lock fact `k` kept the authority** (T10 step 2): an
error, `AuthEnable` already enabled (its every outcome `.same`), or an `Authenticate` (it writes
nothing). -/
theorem AdminReq.result_keep (Own : auth.AuthNames → List auth.AuthState → IProp GF)
    (γa : auth.AuthNames) (hs : List auth.AuthState) (resp : Loc) (err : GoInterface) (k : Prop)
    (hk : k) (ar : AdminReq) :
    ar.result Own γa (.on γa) hs resp err k ⊢ Own γa hs := by
  have keep : ∀ (R : auth.StepRel), (err ≠ GoInterface.nil ∨ ∀ st o, R st o → o = .same) →
      auth.adminOutX (GF := GF) (.on γa) (Own γa) hs R auth.noExtra err ⊢ Own γa hs := by
    intro R h
    iintro H
    iunfold auth.adminOutX at H
    icases H with (⟨%e, -, Ho, -⟩ | ⟨%st, %o, %hR, Ho⟩)
    · iexact Ho
    · cases o with
      | err e => iunfold auth.outResX at Ho; icases Ho with ⟨Ho, -⟩; iexact Ho
      | same => iunfold auth.outResX at Ho; icases Ho with ⟨Ho, -⟩; iexact Ho
      | next st' =>
        iunfold auth.outResX at Ho; icases Ho with ⟨-, %he⟩
        exfalso
        rcases h with h | h
        · exact h he
        · exact absurd (h _ _ hR.2) (by simp)
  cases ar with
  | authEnable =>
    simp only [AdminReq.result]
    iintro ⟨%en, -, H, -, %hen⟩
    iapply keep _ (Or.inr fun st o hR => ?_) $$ H
    rw [hen hk] at hR
    simpa [auth.stepOf, auth.authEnableF] using hR.2
  | authenticate n pre => simp only [AdminReq.result]; iintro ⟨H, -⟩; iexact H
  | userGet _ _ | userList | roleGet _ _ | roleList | authStatus =>
    simp only [AdminReq.result]; iintro ⟨H, -⟩; iexact H
  | authDisable =>
    simp only [AdminReq.result]
    iintro ⟨%en, -, H, -, %hen⟩
    iapply keep _ (Or.inr fun st o hR => ?_) $$ H
    rw [hen hk] at hR
    simpa [flagR, auth.stepOf, auth.authDisableF] using hR.2
  | userDelete n =>
    simp only [AdminReq.result]
    iintro ⟨%en, -, H, -, %he⟩
    iapply keep _ (Or.inl (he hk)) $$ H
  | userRevokeRole n ro =>
    simp only [AdminReq.result]
    iintro ⟨%en, -, H, -, %he⟩
    iapply keep _ (Or.inl (he hk)) $$ H
  | roleDelete ro =>
    simp only [AdminReq.result]
    iintro ⟨%en, -, H, -, %he⟩
    iapply keep _ (Or.inl (he hk)) $$ H
  | _ =>
    simp only [AdminReq.result]
    iintro ⟨H, -, %he⟩
    iapply keep _ (Or.inl (he hk)) $$ H

/-- **The `applierV3` value `a` of the chain `c`'s admin triples** (see the file header). -/
def applierAdmin (E : AEnv GF) (c : Chain) (a : GoInterface) (W : IProp GF)
    (Own : auth.AuthNames → List auth.AuthState → IProp GF) (G : Prop := True) : IProp GF :=
  iprop(∃ ai : GoInterfaceOk, ⌜a = GoInterface.ok ai⌝ ∗ adminTriples E c ai W Own G)

instance applierAdmin_persistent (E : AEnv GF) (c : Chain) (a : GoInterface) (W : IProp GF)
    (Own : auth.AuthNames → List auth.AuthState → IProp GF) (G : Prop) :
    Persistent (applierAdmin E c a W Own G) := by
  unfold applierAdmin; infer_instance

end defs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]
variable {G : Prop}

/-- **The quota layer's admin triples**: the inner applier's (promoted). -/
theorem applierAdmin_quota (E : AEnv GF) (c : Chain) (p : Loc) (inner : GoInterface) (W : IProp GF)
    (Own : auth.AuthNames → List auth.AuthState → IProp GF) :
    structFieldRef quotaApplierV3 go!"applierV3" p ↦□ inner ⊢
      applierAdmin E c inner W Own G -∗
      applierAdmin E (.quota c) (interface.mkOk (go.GoType.PointerType quotaApplierV3.ty) #p) W Own G := by
  iintro #Hf #Hin
  iunfold applierAdmin at Hin
  icases Hin with ⟨%bi, %Hbi, #Ht⟩
  subst Hbi
  iunfold applierAdmin
  iexists ⟨go.GoType.PointerType quotaApplierV3.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iunfold adminTriples
  iintro !> %ar %r %γa %hs %log %Pre %Q %Post %info %BLf %hh
  cases ar <;> simp only [AdminReq.method, AdminReq.arg, AdminReq.reqIs, AdminReq.result] <;>
  · iintro !> %Φ ⟨Hr, Ho, Hrc, Hwb, HW, Htt, Hm, Hx⟩ HΦ
    rw [method_unfold (t := go.GoType.PointerType quotaApplierV3.ty)]
    wp_call
    wp_auto
    icases mPre_split_chain _ _ _ _ _ _ _ _ $$ Hm with ⟨Hm, Hres⟩
    ihave Hres := chainRes_quota_out c p (.ok bi) info $$ Hf Hres
    iunfold adminTriples at Ht
    iapply Ht $$ %_ %r %γa %hs %log %Pre %Q %Post %info %BLf %hh [Hr Ho Hrc Hwb HW Htt Hm Hres Hx]
    · iframe Hr Ho Hrc Hwb HW Htt Hx
      iapply mPre_of_rest
      iframe
    inext
    iintro %resp %err ⟨Htt, #HeI, HW, #Hro, %k, Hpost, HR⟩
    iapply HΦ
    iunfold mPostF at Hpost
    icases Hpost with ⟨Hkv, Hres, HPP⟩
    iframe Htt HeI HW Hro
    iexists k
    iunfold mPostF
    iframe Hkv HPP HR
    iapply chainResAny_quota_in c p (.ok bi) $$ Hf Hres

/-- **The capped layer's admin triples**: the inner applier's (promoted). -/
theorem applierAdmin_capped (E : AEnv GF) (c : Chain) (p : Loc) (inner : GoInterface) (W : IProp GF)
    (Own : auth.AuthNames → List auth.AuthState → IProp GF) :
    structFieldRef applierV3Capped go!"applierV3" p ↦□ inner ⊢
      applierAdmin E c inner W Own G -∗
      applierAdmin E (.capped c) (interface.mkOk (go.GoType.PointerType applierV3Capped.ty) #p) W Own G := by
  iintro #Hf #Hin
  iunfold applierAdmin at Hin
  icases Hin with ⟨%bi, %Hbi, #Ht⟩
  subst Hbi
  iunfold applierAdmin
  iexists ⟨go.GoType.PointerType applierV3Capped.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iunfold adminTriples
  iintro !> %ar %r %γa %hs %log %Pre %Q %Post %info %BLf %hh
  cases ar <;> simp only [AdminReq.method, AdminReq.arg, AdminReq.reqIs, AdminReq.result] <;>
  · iintro !> %Φ ⟨Hr, Ho, Hrc, Hwb, HW, Htt, Hm, Hx⟩ HΦ
    rw [method_unfold (t := go.GoType.PointerType applierV3Capped.ty)]
    wp_call
    wp_auto
    icases mPre_split_chain _ _ _ _ _ _ _ _ $$ Hm with ⟨Hm, Hres⟩
    ihave Hres := chainRes_capped_out c p (.ok bi) info $$ Hf Hres
    iunfold adminTriples at Ht
    iapply Ht $$ %_ %r %γa %hs %log %Pre %Q %Post %info %BLf %hh [Hr Ho Hrc Hwb HW Htt Hm Hres Hx]
    · iframe Hr Ho Hrc Hwb HW Htt Hx
      iapply mPre_of_rest
      iframe
    inext
    iintro %resp %err ⟨Htt, #HeI, HW, #Hro, %k, Hpost, HR⟩
    iapply HΦ
    iunfold mPostF at Hpost
    icases Hpost with ⟨Hkv, Hres, HPP⟩
    iframe Htt HeI HW Hro
    iexists k
    iunfold mPostF
    iframe Hkv HPP HR
    iapply chainResAny_capped_in c p (.ok bi) $$ Hf Hres

/-- **The corrupt layer's admin triples**: the inner applier's (promoted). -/
theorem applierAdmin_corrupt (E : AEnv GF) (c : Chain) (p : Loc) (inner : GoInterface) (W : IProp GF)
    (Own : auth.AuthNames → List auth.AuthState → IProp GF) :
    structFieldRef applierV3Corrupt go!"applierV3" p ↦□ inner ⊢
      applierAdmin E c inner W Own G -∗
      applierAdmin E (.corrupt c) (interface.mkOk (go.GoType.PointerType applierV3Corrupt.ty) #p) W Own G := by
  iintro #Hf #Hin
  iunfold applierAdmin at Hin
  icases Hin with ⟨%bi, %Hbi, #Ht⟩
  subst Hbi
  iunfold applierAdmin
  iexists ⟨go.GoType.PointerType applierV3Corrupt.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iunfold adminTriples
  iintro !> %ar %r %γa %hs %log %Pre %Q %Post %info %BLf %hh
  cases ar <;> simp only [AdminReq.method, AdminReq.arg, AdminReq.reqIs, AdminReq.result] <;>
  · iintro !> %Φ ⟨Hr, Ho, Hrc, Hwb, HW, Htt, Hm, Hx⟩ HΦ
    rw [method_unfold (t := go.GoType.PointerType applierV3Corrupt.ty)]
    wp_call
    wp_auto
    icases mPre_split_chain _ _ _ _ _ _ _ _ $$ Hm with ⟨Hm, Hres⟩
    ihave Hres := chainRes_corrupt_out c p (.ok bi) info $$ Hf Hres
    iunfold adminTriples at Ht
    iapply Ht $$ %_ %r %γa %hs %log %Pre %Q %Post %info %BLf %hh [Hr Ho Hrc Hwb HW Htt Hm Hres Hx]
    · iframe Hr Ho Hrc Hwb HW Htt Hx
      iapply mPre_of_rest
      iframe
    inext
    iintro %resp %err ⟨Htt, #HeI, HW, #Hro, %k, Hpost, HR⟩
    iapply HΦ
    iunfold mPostF at Hpost
    icases Hpost with ⟨Hkv, Hres, HPP⟩
    iframe Htt HeI HW Hro
    iexists k
    iunfold mPostF
    iframe Hkv HPP HR
    iapply chainResAny_corrupt_in c p (.ok bi) $$ Hf Hres

/-- **The auth layer's admin triples**: the inner applier's (promoted; the admin check is its
`Apply`'s, before the `applyFunc`: A3's `adminPass`). -/
theorem applierAdmin_auth (E : AEnv GF) (on : Bool) (c : Chain) (p : Loc) (inner : GoInterface)
    (W : IProp GF) (Own : auth.AuthNames → List auth.AuthState → IProp GF) :
    structFieldRef authApplierV3 go!"applierV3" p ↦□ inner ⊢
      applierAdmin E c inner W Own G -∗
      applierAdmin E (.auth on c) (interface.mkOk (go.GoType.PointerType authApplierV3.ty) #p) W
        Own G := by
  iintro #Hf #Hin
  iunfold applierAdmin at Hin
  icases Hin with ⟨%bi, %Hbi, #Ht⟩
  subst Hbi
  iunfold applierAdmin
  iexists ⟨go.GoType.PointerType authApplierV3.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iunfold adminTriples
  iintro !> %ar %r %γa %hs %log %Pre %Q %Post %info %BLf %hh
  have hst := hh.2.2.2.2.2
  cases ar <;> (try exact absurd hst id) <;> simp only [AdminReq.method, AdminReq.arg, AdminReq.reqIs, AdminReq.result] <;>
  · iintro !> %Φ ⟨Hr, Ho, Hrc, Hwb, HW, Htt, Hm, Hx⟩ HΦ
    rw [method_unfold (t := go.GoType.PointerType authApplierV3.ty)]
    wp_call
    wp_auto
    icases mPre_split_chain _ _ _ _ _ _ _ _ $$ Hm with ⟨Hm, Hres⟩
    ihave ⟨Hi, Hres⟩ := chainRes_auth_out c p (.ok bi) info $$ Hf Hres
    iunfold chainResAny at Hres
    icases Hres with ⟨%info', Hres⟩
    iunfold adminTriples at Ht
    iapply Ht $$ %_ %r %γa %hs %log %Pre %Q %Post %info' %BLf %hh [Hr Ho Hrc Hwb HW Htt Hm Hres Hx]
    · iframe Hr Ho Hrc Hwb HW Htt Hx
      iapply mPre_of_rest
      iframe
    inext
    iintro %resp %err ⟨Htt, #HeI, HW, #Hro, %k, Hpost, HR⟩
    iapply HΦ
    iunfold mPostF at Hpost
    icases Hpost with ⟨Hkv, Hres, HPP⟩
    iframe Htt HeI HW Hro
    iexists k
    iunfold mPostF
    iframe Hkv HPP HR
    iapply chainResAny_auth_in c p (.ok bi) info $$ Hf Hi Hres

/-- **The base chain's admin triples, from its backend's** (E2m, continued; generic in the
authority family, E2v): `newApplierV3`'s applier (its shape, `baseShape`), given the backend
applier's admin triples from its options and a persistent fact `S` about them (`hB`). -/
theorem applierAdmin_baseG (E : AEnv GF) {Ch : apply.KChan GF} (W : IProp GF)
    (Own : auth.AuthNames → List auth.AuthState → IProp GF) (S : IProp GF) [Persistent S]
    (opts : ApplierOptions) (a : GoInterface)
    (hB : ∀ pb : Loc, isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      backendIs E Ch pb ∗ structFieldRef applierV3backend go!"options" pb ↦□ opts ∗ S ⊢
      applierAdmin E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #pb) W Own G) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      baseShape opts a ∗ backendOptsOk E Ch opts ∗ S ⊢
      applierAdmin E (baseChain E.authOn) a W Own G := by
  iintro ⟨#Hpkg, #Hsh, #Hopts, #Hst⟩
  iunfold baseShape at Hsh
  icases Hsh with ⟨%pa, %pq, %pb, %Ha, #Hpa, #Hpq, #Hpb, -⟩
  subst Ha
  ihave #Hbk : backendIs E Ch pb $$ []
  · iunfold backendIs; iexists opts; iframe Hpb Hopts
  ihave #Hb := hB pb $$ [Hpkg Hbk Hpb Hst]
  · iframe #
  ihave #Hq := applierAdmin_quota E .backend pq _ W Own $$ Hpq Hb
  unfold baseChain
  iapply applierAdmin_auth E E.authOn (.quota .backend) pa _ W Own $$ Hpa Hq

/-- **The backend applier's admin triples carrying `X`** (the auth plan's E2v): `AuthStepsX.lean`'s
fuel triples, for the authority with its fuel and `X` (`auth.authOwnFu γa h ∗ X h`). -/
theorem applierAdmin_backendX
    (hUA : applierV3backend.UserAdd.fuelSpecX (GF := GF) (hG := hG))
    (hRA : applierV3backend.RoleAdd.fuelSpecX (GF := GF) (hG := hG))
    (hUGR : applierV3backend.UserGrantRole.fuelSpecX (GF := GF) (hG := hG))
    (hRGP : applierV3backend.RoleGrantPermission.fuelSpecX (GF := GF) (hG := hG))
    (hAE : applierV3backend.AuthEnable.fuelSpecX (GF := GF) (hG := hG))
    (hAD : applierV3backend.AuthDisable.fuelSpecX (GF := GF) (hG := hG))
    (hUD : applierV3backend.UserDelete.fuelSpecX (GF := GF) (hG := hG))
    (hUC : applierV3backend.UserChangePassword.fuelSpecX (GF := GF) (hG := hG))
    (hURR : applierV3backend.UserRevokeRole.fuelSpecX (GF := GF) (hG := hG))
    (hRD : applierV3backend.RoleDelete.fuelSpecX (GF := GF) (hG := hG))
    (hRRP : applierV3backend.RoleRevokePermission.fuelSpecX (GF := GF) (hG := hG))
    (hAu : applierV3backend.Authenticate.specX (GF := GF) (hG := hG))
    (E : AEnv GF) {Ch : apply.KChan GF} (X : List auth.AuthState → IProp GF) (W : IProp GF) (p : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      backendIs E Ch p ∗ backendAuthStepsX E p X W G ⊢
      applierAdmin E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) W
        (fun γa h => iprop(auth.authOwnFu γa h ∗ X h)) G := by
  iintro ⟨#Hpkg, #Hb, #Hs⟩
  iunfold applierAdmin
  iexists ⟨go.GoType.PointerType applierV3backend.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iunfold adminTriples
  iintro !> %ar %r %γa %hs %log %Pre %Q %Post %info %BLf %hh
  obtain ⟨hM, hb, hn, hg, hbl, hst⟩ := hh
  cases ar with
  | userGet _ _ | userList | roleGet _ _ | roleList | authStatus => exact absurd hst id
  | userAdd n nob =>
    obtain rfl : BLf = noRd := hbl
    simp only [AdminReq.method, AdminReq.arg, AdminReq.reqIs, AdminReq.result, AdminReq.respRo]
    iintro !> %Φ ⟨⟨Hr, Hsure⟩, ⟨Ho, HX⟩, Hrc, Hwb, HW, Htt, Hm, #Hcap⟩ HΦ
    iunfold adminWTs at Hwb
    icases Hwb with ⟨Hw1, Hw2, Hw3⟩
    iapply (hUA G E Ch γa X W p r log Pre Q Post info hs n nob hM hb hn hg) $$ [Hr Hsure Ho HX Hrc HW Hw1 Hw2 Htt Hm]
    · iframe Hr Hsure Ho HX Hrc HW Hw1 Hw2 Htt Hm
      iframe #
    inext
    iintro %resp %err ⟨Htt, Hpost, #HeI, HW, Hout, %Hrn, #Hro⟩
    iapply HΦ
    iframe Htt HeI HW Hro
    iexists (err ≠ GoInterface.nil)
    iframe Hpost Hout
    ipureintro; exact ⟨Hrn, id⟩
  | roleAdd n =>
    obtain rfl : BLf = noRd := hbl
    simp only [AdminReq.method, AdminReq.arg, AdminReq.reqIs, AdminReq.result, AdminReq.respRo]
    iintro !> %Φ ⟨Hr, ⟨Ho, HX⟩, Hrc, Hwb, HW, Htt, Hm, #Hcap⟩ HΦ
    iunfold adminWTs at Hwb
    icases Hwb with ⟨Hw1, Hw2, Hw3⟩
    iapply (hRA G E Ch γa X W p r log Pre Q Post info hs n hM hb hn hg) $$ [Hr Ho HX Hrc HW Hw1 Hw2 Htt Hm]
    · iframe Hr Ho HX Hrc HW Hw1 Hw2 Htt Hm
      iframe #
    inext
    iintro %resp %err ⟨Htt, Hpost, #HeI, HW, Hout, %Hrn, #Hro⟩
    iapply HΦ
    iframe Htt HeI HW Hro
    iexists (err ≠ GoInterface.nil)
    iframe Hpost Hout
    ipureintro; exact ⟨Hrn, id⟩
  | userGrantRole u ro =>
    obtain rfl : BLf = noRd := hbl
    simp only [AdminReq.method, AdminReq.arg, AdminReq.reqIs, AdminReq.result, AdminReq.respRo]
    iintro !> %Φ ⟨Hr, ⟨Ho, HX⟩, Hrc, Hwb, HW, Htt, Hm, #Hcap⟩ HΦ
    iunfold adminWTs at Hwb
    icases Hwb with ⟨Hw1, Hw2, Hw3⟩
    iapply (hUGR G E Ch γa X W p r log Pre Q Post info hs u ro hM hb hn hg) $$ [Hr Ho HX Hrc HW Hw1 Hw2 Htt Hm]
    · iframe Hr Ho HX Hrc HW Hw1 Hw2 Htt Hm
      iframe #
    inext
    iintro %resp %err ⟨Htt, Hpost, #HeI, HW, Hout, %Hrn, #Hro⟩
    iapply HΦ
    iframe Htt HeI HW Hro
    iexists (err ≠ GoInterface.nil)
    iframe Hpost Hout
    ipureintro; exact ⟨Hrn, id⟩
  | roleGrantPermission n w =>
    obtain rfl : BLf = noRd := hbl
    simp only [AdminReq.method, AdminReq.arg, AdminReq.reqIs, AdminReq.result, AdminReq.respRo]
    iintro !> %Φ ⟨Hr, ⟨Ho, HX⟩, Hrc, Hwb, HW, Htt, Hm, #Hcap⟩ HΦ
    iunfold adminWTs at Hwb
    icases Hwb with ⟨Hw1, Hw2, Hw3⟩
    iapply (hRGP G E Ch γa X W p r log Pre Q Post info hs n w hM hb hg) $$ [Hr Ho HX Hrc HW Hw1 Hw2 Htt Hm]
    · iframe Hr Ho HX Hrc HW Hw1 Hw2 Htt Hm
      iframe #
    inext
    iintro %resp %err ⟨Htt, Hpost, #HeI, HW, Hout, %Hrn, #Hro⟩
    iapply HΦ
    iframe Htt HeI HW Hro
    iexists (err ≠ GoInterface.nil)
    iframe Hpost Hout
    ipureintro; exact ⟨Hrn, id⟩
  | authEnable =>
    obtain rfl : BLf = noRd := hbl
    simp only [AdminReq.method, AdminReq.arg, AdminReq.reqIs, AdminReq.result, AdminReq.respRo]
    iintro !> %Φ ⟨-, ⟨Ho, HX⟩, Hrc, Hwb, HW, Htt, Hm, #Hcap⟩ HΦ
    iunfold adminWTs at Hwb
    icases Hwb with ⟨Hw1, Hw2, Hw3⟩
    iapply (hAE G E Ch γa X W p log Pre Q Post info hs hM hb hg) $$ [Ho HX Hrc HW Hw1 Hw2 Hw3 Htt Hm]
    · iframe Ho HX Hrc HW Hw1 Hw2 Hw3 Htt Hm
      iframe #
    inext
    iintro %resp %err ⟨Htt, #HeI, HW, %en, Hpost, #Hv, Hout, %Hrn, #Hro⟩
    iapply HΦ
    iframe Htt HeI HW Hro
    iexists (en = true)
    iframe Hpost
    iexists en
    iframe Hv Hout
    ipureintro; exact ⟨Hrn, id⟩
  | authDisable =>
    obtain rfl : BLf = noRd := hbl
    simp only [AdminReq.method, AdminReq.arg, AdminReq.reqIs, AdminReq.result, AdminReq.respRo]
    iintro !> %Φ ⟨-, ⟨Ho, HX⟩, Hrc, Hwb, HW, Htt, Hm, #Hcap⟩ HΦ
    iunfold adminWTs at Hwb
    icases Hwb with ⟨Hw1, Hw2, Hw3⟩
    iapply (hAD G E Ch γa X W p log Pre Q Post info hs hM hb hg) $$ [Ho HX Hrc HW Hw1 Hw2 Hw3 Htt Hm]
    · iframe Ho HX Hrc HW Hw1 Hw2 Hw3 Htt Hm
      iframe #
    inext
    iintro %resp %err ⟨Htt, #HeI, HW, %en, Hpost, #Hv, Hout, %Hrn, #Hro⟩
    iapply HΦ
    iframe Htt HeI HW Hro
    iexists (en = false)
    iframe Hpost
    iexists en
    iframe Hv Hout
    ipureintro; exact ⟨Hrn, id⟩
  | userDelete n =>
    obtain rfl : BLf = noRd := hbl
    simp only [AdminReq.method, AdminReq.arg, AdminReq.reqIs, AdminReq.result, AdminReq.respRo]
    iintro !> %Φ ⟨Hr, ⟨Ho, HX⟩, Hrc, Hwb, HW, Htt, Hm, #Hcap⟩ HΦ
    iunfold adminWTs at Hwb
    icases Hwb with ⟨Hw1, Hw2, Hw3⟩
    iapply (hUD G E Ch γa X W p r log Pre Q Post info hs n hM hb hg) $$ [Hr Ho HX Hrc HW Hw1 Hw2 Htt Hm]
    · iframe Hr Ho HX Hrc HW Hw1 Hw2 Htt Hm
      iframe #
    inext
    iintro %resp %err ⟨Htt, Hpost, #HeI, HW, %en, #Hv, Hout, %Hrn, #Hro⟩
    iapply HΦ
    iframe Htt HeI HW Hro
    iexists (err ≠ GoInterface.nil)
    iframe Hpost
    iexists en
    iframe Hv Hout
    ipureintro; exact ⟨Hrn, id⟩
  | userChangePassword n pw hpw =>
    obtain rfl : BLf = noRd := hbl
    simp only [AdminReq.method, AdminReq.arg, AdminReq.reqIs, AdminReq.result, AdminReq.respRo]
    iintro !> %Φ ⟨Hr, ⟨Ho, HX⟩, Hrc, Hwb, HW, Htt, Hm, #Hcap⟩ HΦ
    iunfold adminWTs at Hwb
    icases Hwb with ⟨Hw1, Hw2, Hw3⟩
    iapply (hUC G E Ch γa X W p r log Pre Q Post info hs n pw hpw hM hb hg) $$ [Hr Ho HX Hrc HW Hw1 Hw2 Htt Hm]
    · iframe Hr Ho HX Hrc HW Hw1 Hw2 Htt Hm
      iframe #
    inext
    iintro %resp %err ⟨Htt, Hpost, #HeI, HW, Hout, %Hrn, #Hro⟩
    iapply HΦ
    iframe Htt HeI HW Hro
    iexists (err ≠ GoInterface.nil)
    iframe Hpost Hout
    ipureintro; exact ⟨Hrn, id⟩
  | userRevokeRole n ro =>
    obtain rfl : BLf = noRd := hbl
    simp only [AdminReq.method, AdminReq.arg, AdminReq.reqIs, AdminReq.result, AdminReq.respRo]
    iintro !> %Φ ⟨Hr, ⟨Ho, HX⟩, Hrc, Hwb, HW, Htt, Hm, #Hcap⟩ HΦ
    iunfold adminWTs at Hwb
    icases Hwb with ⟨Hw1, Hw2, Hw3⟩
    iapply (hURR G E Ch γa X W p r log Pre Q Post info hs n ro hM hb hg) $$ [Hr Ho HX Hrc HW Hw1 Hw2 Htt Hm]
    · iframe Hr Ho HX Hrc HW Hw1 Hw2 Htt Hm
      iframe #
    inext
    iintro %resp %err ⟨Htt, Hpost, #HeI, HW, %en, #Hv, Hout, %Hrn, #Hro⟩
    iapply HΦ
    iframe Htt HeI HW Hro
    iexists (err ≠ GoInterface.nil)
    iframe Hpost
    iexists en
    iframe Hv Hout
    ipureintro; exact ⟨Hrn, id⟩
  | roleDelete ro =>
    obtain rfl : BLf = noRd := hbl
    simp only [AdminReq.method, AdminReq.arg, AdminReq.reqIs, AdminReq.result, AdminReq.respRo]
    iintro !> %Φ ⟨Hr, ⟨Ho, HX⟩, Hrc, Hwb, HW, Htt, Hm, #Hcap⟩ HΦ
    iunfold adminWTs at Hwb
    icases Hwb with ⟨Hw1, Hw2, Hw3⟩
    iapply (hRD G E Ch γa X W p r log Pre Q Post info hs ro hM hb hg) $$ [Hr Ho HX Hrc HW Hw1 Hw2 Htt Hm]
    · iframe Hr Ho HX Hrc HW Hw1 Hw2 Htt Hm
      iframe #
    inext
    iintro %resp %err ⟨Htt, Hpost, #HeI, HW, %en, #Hv, Hout, %Hrn, #Hro⟩
    iapply HΦ
    iframe Htt HeI HW Hro
    iexists (err ≠ GoInterface.nil)
    iframe Hpost
    iexists en
    iframe Hv Hout
    ipureintro; exact ⟨Hrn, id⟩
  | roleRevokePermission ro k e =>
    obtain rfl : BLf = noRd := hbl
    simp only [AdminReq.method, AdminReq.arg, AdminReq.reqIs, AdminReq.result, AdminReq.respRo]
    iintro !> %Φ ⟨Hr, ⟨Ho, HX⟩, Hrc, Hwb, HW, Htt, Hm, #Hcap⟩ HΦ
    iunfold adminWTs at Hwb
    icases Hwb with ⟨Hw1, Hw2, Hw3⟩
    iapply (hRRP G E Ch γa X W p r log Pre Q Post info hs ro k e hM hb hg) $$ [Hr Ho HX Hrc HW Hw1 Hw2 Htt Hm]
    · iframe Hr Ho HX Hrc HW Hw1 Hw2 Htt Hm
      iframe #
    inext
    iintro %resp %err ⟨Htt, Hpost, #HeI, HW, Hout, %Hrn, #Hro⟩
    iapply HΦ
    iframe Htt HeI HW Hro
    iexists (err ≠ GoInterface.nil)
    iframe Hpost Hout
    ipureintro; exact ⟨Hrn, id⟩
  | authenticate n pre =>
    simp only [AdminReq.method, AdminReq.arg, AdminReq.reqIs, AdminReq.result, AdminReq.extraPre]
    iintro !> %Φ ⟨⟨%am, #Hr, %Ham⟩, ⟨Ho, HX⟩, -, -, HW, Htt, Hm, ⟨%x, #HSp, Hfr, %hx1⟩⟩ HΦ
    obtain ⟨rfl, rfl⟩ := Ham
    iunfold auth.authOwnFu at Ho
    icases Ho with ⟨Ho, Hfu⟩
    -- every stored user's name a bbolt key, from the fuel
    ihave %hkeys := authFuel_userKeysOk γa hs $$ Hfu
    iapply (hAu G E Ch γa X W p r log Pre Q Post info hs am x BLf hM hn hx1 (hM ▸ hkeys)) $$ [Ho HX HW Htt Hm Hfr]
    · rw [hM]; iframe Ho HX HW Htt Hm Hfr; iframe #
    inext
    iintro %resp %err ⟨Htt, Hpost, #HeI, Ho, HX, HW, Hout⟩
    iapply HΦ
    rw [hM]
    iframe Htt HeI HW Hout HX
    first | (isplitr; · simp only [AdminReq.respRo]; itrivial) | skip
    iexists True
    iunfold mPost at Hpost
    iunfold mPostF
    icases Hpost with ⟨Hkv, Hres, HPP⟩
    iframe Hkv Hres
    isplitl [HPP]
    · icases HPP with (HP | HP)
      · ileft; iexact HP
      · iright; iframe HP
    iunfold auth.authOwnFu; iframe Ho Hfu

/-- **The base chain's admin triples carrying `X`** (the auth plan's E2v): as E2m's base chain's,
from the store's `isAuthStepsX` (of the real store with the tie, `isAuthStepsX_of_authInvT`). -/
theorem applierAdmin_baseX
    (hUA : applierV3backend.UserAdd.fuelSpecX (GF := GF) (hG := hG))
    (hRA : applierV3backend.RoleAdd.fuelSpecX (GF := GF) (hG := hG))
    (hUGR : applierV3backend.UserGrantRole.fuelSpecX (GF := GF) (hG := hG))
    (hRGP : applierV3backend.RoleGrantPermission.fuelSpecX (GF := GF) (hG := hG))
    (hAE : applierV3backend.AuthEnable.fuelSpecX (GF := GF) (hG := hG))
    (hAD : applierV3backend.AuthDisable.fuelSpecX (GF := GF) (hG := hG))
    (hUD : applierV3backend.UserDelete.fuelSpecX (GF := GF) (hG := hG))
    (hUC : applierV3backend.UserChangePassword.fuelSpecX (GF := GF) (hG := hG))
    (hURR : applierV3backend.UserRevokeRole.fuelSpecX (GF := GF) (hG := hG))
    (hRD : applierV3backend.RoleDelete.fuelSpecX (GF := GF) (hG := hG))
    (hRRP : applierV3backend.RoleRevokePermission.fuelSpecX (GF := GF) (hG := hG))
    (hAu : applierV3backend.Authenticate.specX (GF := GF) (hG := hG))
    (E : AEnv GF) {Ch : apply.KChan GF} (X : List auth.AuthState → IProp GF) (W : IProp GF) (opts : ApplierOptions)
    (a : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      baseShape opts a ∗ backendOptsOk E Ch opts ∗ (□ ∀ B : mvcc.KBReal, isAuthStepsX opts.AuthStore' (E.Pk B) E.f E.authMode X W (bkWTFor E) E.RD G) ⊢
      applierAdmin E (baseChain E.authOn) a W (fun γa h => iprop(auth.authOwnFu γa h ∗ X h)) G := by
  apply applierAdmin_baseG E W _ iprop(□ ∀ B : mvcc.KBReal, isAuthStepsX opts.AuthStore' (E.Pk B) E.f E.authMode X W (bkWTFor E) E.RD G) opts a
  intro pb
  iintro ⟨#Hpkg, #Hbk, #Hpb, #Hst⟩
  ihave #Hbs : backendAuthStepsX E pb X W G $$ []
  · iunfold backendAuthStepsX; iexists opts; iframe Hpb Hst
  iapply applierAdmin_backendX hUA hRA hUGR hRGP hAE hAD hUD hUC hURR hRD hRRP hAu E X W pb $$ [Hpkg Hbk Hbs]
  iframe #

/-- **The uber-applier's base applier's admin triples** (E2m, continued; generic, E2v): from
`uberIs` and its options' store's fact `S` giving the base chain's (`applierAdmin_baseX`). -/
theorem applierAdmin_uberG (E : AEnv GF) {Ch : apply.KChan GF} (W : IProp GF)
    (Own : auth.AuthNames → List auth.AuthState → IProp GF) (S : GoInterface → IProp GF)
    [∀ x, Persistent (S x)] (p : Loc) (opts : ApplierOptions)
    (hB : ∀ a : GoInterface, isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      baseShape opts a ∗ backendOptsOk E Ch opts ∗ S opts.AuthStore' ⊢
      applierAdmin E (baseChain E.authOn) a W Own G) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      uberIs E Ch p opts ∗ S opts.AuthStore' ⊢
      ∃ base : GoInterface, structFieldRef uberApplier go!"applyV3base" p ↦□ base ∗
        applierAdmin E (baseChain E.authOn) base W Own G := by
  iintro ⟨#Hpkg, #Hu, #Hst⟩
  iunfold uberIs at Hu
  icases Hu with ⟨-, #Hopts, -, -, -, %base, #Hbf, -, #Hsh, -⟩
  iexists base
  iframe Hbf
  iapply hB base $$ [Hpkg Hsh Hopts Hst]
  iframe #

/-- **The uber-applier's base applier's admin triples carrying `X`** (the auth plan's E2v). -/
theorem applierAdmin_uberX
    (hUA : applierV3backend.UserAdd.fuelSpecX (GF := GF) (hG := hG))
    (hRA : applierV3backend.RoleAdd.fuelSpecX (GF := GF) (hG := hG))
    (hUGR : applierV3backend.UserGrantRole.fuelSpecX (GF := GF) (hG := hG))
    (hRGP : applierV3backend.RoleGrantPermission.fuelSpecX (GF := GF) (hG := hG))
    (hAE : applierV3backend.AuthEnable.fuelSpecX (GF := GF) (hG := hG))
    (hAD : applierV3backend.AuthDisable.fuelSpecX (GF := GF) (hG := hG))
    (hUD : applierV3backend.UserDelete.fuelSpecX (GF := GF) (hG := hG))
    (hUC : applierV3backend.UserChangePassword.fuelSpecX (GF := GF) (hG := hG))
    (hURR : applierV3backend.UserRevokeRole.fuelSpecX (GF := GF) (hG := hG))
    (hRD : applierV3backend.RoleDelete.fuelSpecX (GF := GF) (hG := hG))
    (hRRP : applierV3backend.RoleRevokePermission.fuelSpecX (GF := GF) (hG := hG))
    (hAu : applierV3backend.Authenticate.specX (GF := GF) (hG := hG))
    (E : AEnv GF) {Ch : apply.KChan GF} (X : List auth.AuthState → IProp GF) (W : IProp GF) (p : Loc)
    (opts : ApplierOptions) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      uberIs E Ch p opts ∗ (□ ∀ B : mvcc.KBReal, isAuthStepsX opts.AuthStore' (E.Pk B) E.f E.authMode X W (bkWTFor E) E.RD G) ⊢
      ∃ base : GoInterface, structFieldRef uberApplier go!"applyV3base" p ↦□ base ∗
        applierAdmin E (baseChain E.authOn) base W (fun γa h => iprop(auth.authOwnFu γa h ∗ X h)) G :=
  applierAdmin_uberG E W _ (fun st => iprop(□ ∀ B : mvcc.KBReal, isAuthStepsX st (E.Pk B) E.f E.authMode X W (bkWTFor E) E.RD G)) p opts
    (fun a => applierAdmin_baseX hUA hRA hUGR hRGP hAE hAD hUD hUC hURR hRD hRRP hAu E X W opts a)

/-- **The alarms' wrappers' admin triples** (the auth plan's E2o): the base applier's, through
`restoreAlarms`' capped and corrupt wrappers (`alarmShape`). -/
theorem applierAdmin_alarm (E : AEnv GF) (ns cr : Bool) (base a : GoInterface) (W : IProp GF)
    (Own : auth.AuthNames → List auth.AuthState → IProp GF) :
    alarmShape ns cr base a ⊢ applierAdmin E (baseChain E.authOn) base W Own G -∗
      applierAdmin E (alarmChain E.authOn ns cr) a W Own G := by
  iintro #Hsh #Hb
  iunfold alarmShape at Hsh
  icases Hsh with ⟨%a1, #H1, #H2⟩
  ihave #Ha1 : applierAdmin E (if ns then Chain.capped (baseChain E.authOn) else baseChain E.authOn)
      a1 W Own G $$ []
  · cases ns
    · iunfold cappedShape at H1
      icases H1 with %h1
      subst h1
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexact Hb
    · iunfold cappedShape at H1
      icases H1 with ⟨%pc, %h1, #Hc⟩
      subst h1
      iunfold cappedIs at Hc
      simp only [↓reduceIte]
      iapply applierAdmin_capped E _ pc base W Own $$ Hc Hb
  unfold alarmChain
  cases cr
  · iunfold corruptShape at H2
    icases H2 with %h2
    subst h2
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact Ha1
  · iunfold corruptShape at H2
    icases H2 with ⟨%pr, %h2, #Hc⟩
    subst h2
    iunfold corruptIs at Hc
    simp only [↓reduceIte]
    iapply applierAdmin_corrupt E _ pr a1 W Own $$ Hc Ha1

/-- **The current applier's admin triples, from the base applier's** (the auth plan's E2o;
generic, E2v): the uber-applier's base applier's admin triples and the current applier's shape
(`uberShape`, kept in `uberOwn`). -/
theorem applierAdmin_curG (E : AEnv GF) (W : IProp GF)
    (Own : auth.AuthNames → List auth.AuthState → IProp GF) (p : Loc) (c : Chain) (a : GoInterface) :
    (∃ base : GoInterface, structFieldRef uberApplier go!"applyV3base" p ↦□ base ∗
        applierAdmin E (baseChain E.authOn) base W Own G) ∗ uberShape E p c a ⊢
      applierAdmin E c a W Own G := by
  iintro ⟨⟨%base, #Hbf, #Hb⟩, #Hsh⟩
  iunfold uberShape at Hsh
  icases Hsh with ⟨%base', %ns, %cr, %hc, #Hbf', #Has⟩
  icombine Hbf Hbf' gives %hb
  subst hb hc
  iapply applierAdmin_alarm E ns cr base a W Own $$ Has Hb

end proof

end apply
end EtcdGrove
end Perennial

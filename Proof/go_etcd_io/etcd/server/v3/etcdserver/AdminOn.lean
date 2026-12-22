/-
**The admin proposers with auth on** (the auth plan's E3w, 2026-10-27; `notes/decisions.md`, "E3w
of the auth plan"). An Auth entry point (`EtcdServer.AuthEnable`, ...) takes `raftRequest` on its
request as the contract `authRaftOk` (`AuthEntry.lean`); in the mode `on`, `raftRequest.spec` with auth on
covers the admin requests the mode admits (`reqPropOkOn`'s third case, `adminPropOk`: `AuthEnable`,
`UserAdd`, `RoleAdd`, `UserGrantRole` and, since E3z, `RoleGrantPermission`), and `dispatch`'s answer to one is a response of its type
(`apply.dispatchAnswer`). Here the contract's instance:

- `adminRespTy`: the response type of an admitted admin request's kind.
- `adminPreOn`, `adminOutOn`: `raftRequest.spec` with auth on's pre (but for the request and its
  permission; with, 5b, what gives the client's history update) and post, as the contract's `P`
  and `Q` (the post at the typed response's pointer); `adminQh`: the proposal's result, the step's
  determinacy at the commit (`adminPropRes`) and the history update's result (`adminRecRes`); `adminQhL`
  also (#101 item 6, S2) a prefix of the requested log above the caller's lower bound (`reqLbRes`).
- `reqPropOkM_true_admin`: an admin request meeting `adminPropOk`, with its client's history update
  (`histAu`), has `reqPropOkM true`, its result `adminQh`.
- `authRaftOk_on`: `raftRequest.spec` with auth on gives the contract, for any `Q` `adminOutOn` gives.

Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SDRun
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthEntry
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVAuthShape
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__raftRequest

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section pure
variable [GooseExts] [go_gctx : GoGlobalContext]

/-- **The response type of an admin request the mode `on` admits** (`apply.adminKindOk`): what
`dispatch` answers it with (`apply.dispatchAnswer`) and its entry point asserts. -/
def adminRespTy : apply.ReqKind → Option go.GoType
  | .authEnable => some etcdserverpb.AuthEnableResponse.ty
  | .authUserAdd => some etcdserverpb.AuthUserAddResponse.ty
  | .authRoleAdd => some etcdserverpb.AuthRoleAddResponse.ty
  | .authUserGrantRole => some etcdserverpb.AuthUserGrantRoleResponse.ty
  | .authRoleGrantPermission => some etcdserverpb.AuthRoleGrantPermissionResponse.ty
  -- #101 item 6 (the authAdmin workload): the six further admin requests its server answers
  | .authDisable => some etcdserverpb.AuthDisableResponse.ty
  | .authUserDelete => some etcdserverpb.AuthUserDeleteResponse.ty
  | .authUserChangePassword => some etcdserverpb.AuthUserChangePasswordResponse.ty
  | .authUserRevokeRole => some etcdserverpb.AuthUserRevokeRoleResponse.ty
  | .authRoleRevokePermission => some etcdserverpb.AuthRoleRevokePermissionResponse.ty
  | .authRoleDelete => some etcdserverpb.AuthRoleDeleteResponse.ty
  | _ => none

/-- **An admin request is within protobuf's recursion limit** (`proto.MarshalIRR`'s premise):
`dispatch` tests `.txn` before the admin kinds (`apply.dispatchKind`), so it has no
transaction. -/
theorem irrDepthOk_of_adminRespTy {rq : apply.IRRModel} {T : go.GoType}
    (h : adminRespTy (apply.dispatchKind rq) = some T) : apply.irrDepthOk rq := by
  apply apply.irrDepthOk_of_txn_none
  apply apply.txn_none_of_dispatchKind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro he <;> rw [he] at h <;> simp [adminRespTy] at h

/-- The server's starting auth state has its users' roles sorted. -/
theorem rolesSorted_srvAuthSt0 : rolesSorted srvAuthSt0 :=
  rolesSorted_bump _ rolesSorted_bootState

/-! The five admitted admin requests of the entry points: admitted (`adminPropOk`), with no range
end `[0]` and the id `0` (the server stamps the id). -/

theorem adminPropOk_authEnable : adminPropOk irrAuthEnable :=
  ⟨by simp [apply.adminKindOk, apply.dispatchKind, irrAuthEnable, apply.irrEmpty],
   by simp [apply.noSideEffect, irrAuthEnable, apply.irrEmpty],
   by simp [irrAuthEnable, apply.irrEmpty],
   rolesSorted_srvAuthSt0⟩

theorem adminPropOk_userAdd (m : apply.UserAddModel) (hn : m.name.length ≤ backend.maxKeySize)
    (hpw : m.pwSure) : adminPropOk (irrUserAdd m) :=
  ⟨by simp only [apply.adminKindOk]
      simp only [apply.dispatchKind, irrUserAdd, apply.irrEmpty]
      simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte]
      intro m' h; cases h; exact ⟨hn, hpw⟩,
   by simp [apply.noSideEffect, irrUserAdd, apply.irrEmpty],
   by intro m' h; simp only [irrUserAdd, Option.some.injEq] at h; subst h; exact hpw,
   rolesSorted_srvAuthSt0⟩

theorem adminPropOk_roleAdd (name : GoString) (hn : name.length ≤ backend.maxKeySize) :
    adminPropOk (irrRoleAdd name) :=
  ⟨by simp only [apply.adminKindOk]
      simp only [apply.dispatchKind, irrRoleAdd, apply.irrEmpty]
      simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte]
      intro n h; cases h; exact hn,
   by simp [apply.noSideEffect, irrRoleAdd, apply.irrEmpty],
   by simp [irrRoleAdd, apply.irrEmpty],
   rolesSorted_srvAuthSt0⟩

theorem adminPropOk_userGrantRole (user role : GoString) :
    adminPropOk (irrUserGrantRole user role) :=
  ⟨by simp [apply.adminKindOk, apply.dispatchKind, irrUserGrantRole, apply.irrEmpty],
   by simp [apply.noSideEffect, irrUserGrantRole, apply.irrEmpty],
   by simp [irrUserGrantRole, apply.irrEmpty],
   rolesSorted_srvAuthSt0⟩

theorem adminPropOk_roleGrantPermission (name : GoString) (w : Option auth.PermW) :
    adminPropOk (irrRoleGrantPermission name w) :=
  ⟨by simp [apply.adminKindOk, apply.dispatchKind, irrRoleGrantPermission, apply.irrEmpty],
   by simp [apply.noSideEffect, irrRoleGrantPermission, apply.irrEmpty],
   by simp [irrRoleGrantPermission, apply.irrEmpty],
   rolesSorted_srvAuthSt0⟩

/-! #101 item 6: the six further admitted admin requests (`apply.adminKindOk` admits each). -/

theorem adminPropOk_authDisable : adminPropOk irrAuthDisable :=
  ⟨by simp [apply.adminKindOk, apply.dispatchKind, irrAuthDisable, apply.irrEmpty],
   by simp [apply.noSideEffect, irrAuthDisable, apply.irrEmpty],
   by simp [irrAuthDisable, apply.irrEmpty],
   rolesSorted_srvAuthSt0⟩

theorem adminPropOk_userDelete (name : GoString) : adminPropOk (irrUserDelete name) :=
  ⟨by simp [apply.adminKindOk, apply.dispatchKind, irrUserDelete, apply.irrEmpty],
   by simp [apply.noSideEffect, irrUserDelete, apply.irrEmpty],
   by simp [irrUserDelete, apply.irrEmpty],
   rolesSorted_srvAuthSt0⟩

theorem adminPropOk_userChangePassword (m : apply.ChangePasswordModel) :
    adminPropOk (irrUserChangePassword m) :=
  ⟨by simp [apply.adminKindOk, apply.dispatchKind, irrUserChangePassword, apply.irrEmpty],
   by simp [apply.noSideEffect, irrUserChangePassword, apply.irrEmpty],
   by simp [irrUserChangePassword, apply.irrEmpty],
   rolesSorted_srvAuthSt0⟩

theorem adminPropOk_userRevokeRole (name role : GoString) :
    adminPropOk (irrUserRevokeRole name role) :=
  ⟨by simp [apply.adminKindOk, apply.dispatchKind, irrUserRevokeRole, apply.irrEmpty],
   by simp [apply.noSideEffect, irrUserRevokeRole, apply.irrEmpty],
   by simp [irrUserRevokeRole, apply.irrEmpty],
   rolesSorted_srvAuthSt0⟩

theorem adminPropOk_roleRevokePermission (role key rangeEnd : GoString) :
    adminPropOk (irrRoleRevokePermission role key rangeEnd) :=
  ⟨by simp [apply.adminKindOk, apply.dispatchKind, irrRoleRevokePermission, apply.irrEmpty],
   by simp [apply.noSideEffect, irrRoleRevokePermission, apply.irrEmpty],
   by simp [irrRoleRevokePermission, apply.irrEmpty],
   rolesSorted_srvAuthSt0⟩

theorem adminPropOk_roleDelete (role : GoString) : adminPropOk (irrRoleDelete role) :=
  ⟨by simp [apply.adminKindOk, apply.dispatchKind, irrRoleDelete, apply.irrEmpty],
   by simp [apply.noSideEffect, irrRoleDelete, apply.irrEmpty],
   by simp [irrRoleDelete, apply.irrEmpty],
   rolesSorted_srvAuthSt0⟩

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **What `raftRequest.spec` with auth on needs besides the request and its permission** (the contract's
`P`; the permission of an admitted admin request is its client's update of the auth history,
`reqPropOkM_true_admin`): (5b) `Hh` (ordinary since #101 item 6, 2026-12-21), which gives that update (`histAu1`, fired at most once, at the server's header
bound for the token `tok`) for the request proposed (`authRaftOk_on`'s `hh`; `UserAdd`'s for every
model of its request). (Sweep repairs 1, B2) The context's start time is a time
(`context.startTimeOk`), and (premise-fixes-8) its library values are well formed
(`context.libCtxOk`). (perheap C1a, 2026-11-18) The context carries the token `tok`
(`auth.ctxToken`, gated by the mode). -/
def adminPreOn (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk)
    (tok : Option GoString)
    (cd : context.ContextDesc (IProp GF)) (F : mvcc.Log) (Hh : IProp GF) : IProp GF :=
  iprop(isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
    isServerReqM true s E ρ ∗ srvLeadTimeReader s ∗ E.RD ∗ idCred ρ.ids 1 ∗
    context.isContext ctx cd ∗ context.libCtxOk ctx ∗
    □ (⌜E.authOn = true⌝ → auth.ctxToken (GoInterface.ok ctx) tok) ∗
    trace.spanCtxOk ctx ∗ context.startTimeOk ctx ∗
    srvApi.kvLogLb E.γs F ∗ Hh)

/-- **An admin request's update, held as `U`, from which the caller's permission `Hh` can be made again** (at most
once on the default client, #101 item 6, 2026-12-22), at the server's header bound for the token `tok`: an opaque `U`
which gives `histAu1` at a binding `G` the bound the server stamps a header under (`hdrBoundM true`) converts to, or
gives `Hh` back if it was never fired (`authRaftOk_on`'s error outcome); and (S2) the caller's lower bound `L₀` of the
requested log, which the reply's prefix extends (`adminQhL`). -/
def adminHistAuR (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (Hh : IProp GF) : IProp GF :=
  iprop(srvReqLogLb ρ.raft L₀ ∗
    ∃ (G : apply.HeaderModel → IProp GF) (U : IProp GF), grantConv (hdrBoundM true s E tok) G ∗ U ∗
      □ (U -∗ histAu1 ρ.raft ρ.kv G rq Q) ∗ □ (U -∗ Hh))

/-- **An admin request's update, held as `U`, from which the caller's permission `Hh` can be made again** (at most
once on the default client, #101 item 6, 2026-12-22): `adminHistAu` with its update as an opaque `U`, which gives
it, or gives `Hh` back if it was never fired (`authRaftOk_on`'s error outcome). -/
def adminHistAuR (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (Hh : IProp GF) : IProp GF :=
  iprop(srvReqLogLb ρ.raft L₀ ∗
    ∃ (G : apply.HeaderModel → IProp GF) (U : IProp GF), grantConv (hdrBoundM true s E tok) G ∗ U ∗
      □ (U -∗ histAu1 ρ.raft ρ.kv G rq Q) ∗ □ (U -∗ Hh))

/-- **`adminHistAu` for any of the requests `rq m` a handler may propose** (`UserAdd`'s and `UserChangePassword`'s,
whose model has the hash the handler computes; 2026-12-22: the header's binding `G` chosen once for all of them, so
that the unspent update can be given back). -/
def adminHistAuF {M : Type} (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (C : M → Prop) (rq : M → apply.IRRModel) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) : IProp GF :=
  iprop(srvReqLogLb ρ.raft L₀ ∗
    ∃ G : apply.HeaderModel → IProp GF, grantConv (hdrBoundM true s E tok) G ∗
      ∀ m : M, ⌜C m⌝ → histAu1 ρ.raft ρ.kv G (rq m) Q)

/-- `adminHistAuF` gives itself back, at any of its requests. -/
theorem adminHistAuF_restore {M : Type} (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (C : M → Prop) (rq : M → apply.IRRModel) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel)
    (m : M) (hm : C m) :
    adminHistAuF (GF := GF) s E ρ tok C rq Q L₀ ⊢
      adminHistAuR s E ρ tok (rq m) Q L₀ (adminHistAuF s E ρ tok C rq Q L₀) := by
  unfold adminHistAuR adminHistAuF
  iintro ⟨#HL₀, %G, #Hc, Hau⟩
  isplitr
  · iexact HL₀
  iexists G, iprop(∀ m : M, ⌜C m⌝ → histAu1 ρ.raft ρ.kv G (rq m) Q)
  iframe Hc Hau
  isplitl
  · iintro !> H; iapply H; ipureintro; exact hm
  iintro !> H
  iframe HL₀
  iexists G
  iframe Hc H

/-- `adminHistAu` gives itself back. -/
theorem adminHistAu_restore (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) :
    adminHistAu (GF := GF) s E ρ tok rq Q L₀ ⊢ adminHistAuR s E ρ tok rq Q L₀ (adminHistAu s E ρ tok rq Q L₀) := by
  unfold adminHistAuR adminHistAu
  iintro ⟨#HL₀, %G, #Hc, Hau⟩
  isplitr
  · iexact HL₀
  iexists G, (histAu1 ρ.raft ρ.kv G rq Q)
  iframe Hc Hau
  isplitl
  · iintro !> H; iexact H
  iintro !> H
  iframe HL₀
  iexists G
  iframe Hc H

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **An admitted admin request's proposal result** at the stamped header `hm` and the committed
prefix `L` before its entry: its step determinate at the model's auth state there
(`adminPropRes`), and (5b) its client's history update's result if the entry is recorded
(`adminRecRes`). -/
def adminQh (γk : KVNames) (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF)
    (hm : apply.HeaderModel) (L : List EntryModel) : IProp GF :=
  iprop(adminPropRes γk (apply.withHeader rq hm) L ∗
    adminRecRes γk (apply.withHeader rq hm) Q L)

/-- **`adminQh` above the caller's lower bound** (#101 item 6, S2, 2026-12-21): with a prefix of the requested
log (named `γl`) above `L₀`, at the fold and history of `L` (`reqLbRes`). -/
def adminQhL (γl : GName) (γk : KVNames) (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF)
    (L₀ : List EntryModel) (hm : apply.HeaderModel) (L : List EntryModel) : IProp GF :=
  iprop(adminQh γk rq Q hm L ∗ reqLbRes γl γk L₀ L)

instance adminQhL_persistent (γl : GName) (γk : KVNames) (rq : apply.IRRModel)
    (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (hm : apply.HeaderModel) (L : List EntryModel) :
    Persistent (adminQhL (GF := GF) γl γk rq Q L₀ hm L) := by
  unfold adminQhL adminQh adminPropRes; infer_instance

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


/-- **What `raftRequest.spec` with auth on answers, at the entry point's response** (the contract's `Q`):
on `nil`, the request applied at the committed prefix `L` before its entry (`appliedOkM true`, at
the response `*T` pointing to `l`; with E3x's `adminDoneM`: its step from the state `L` reaches
succeeded, `adminStepOk`), the auth state after it published (`pubAfterM true`), the
proposal's result `Qh` and (5b) the header bound to the call's token `tok` (`hdrBoundM`); else
the error the apply thread answered with (auth-mediation M4, 2026-11-21: `appliedErrM` at the
server's mode, on with `isServerReqM true`: at the committed prefix before the entry, with the
outcome's admin tie, so a request refused at apply names why, its principal not admitted at the auth
state that prefix reaches), or the request perhaps
proposed; (2026-12-22) with the caller's permission `U` given back when its update can no longer fire: after the
apply thread's error (which leaves the auth state) and after the auth store's before the proposal (`propFailRestIs`:
any other). -/
def adminOutOn (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (rq : apply.IRRModel) (F : mvcc.Log)
    (Qh : apply.HeaderModel → List EntryModel → IProp GF) (U : IProp GF) (T : go.GoType) (l : Loc)
    (err : GoInterface) : IProp GF :=
  iprop(srvLeadTimeReader s ∗ E.RD ∗
    ((⌜err = GoInterface.nil⌝ ∗ ∃ (hm : apply.HeaderModel) (rq' : apply.IRRModel)
        (L : List EntryModel),
        ⌜rq' = apply.withHeader rq hm⌝ ∗ srvRLogLb ρ.raft L ∗
        appliedOkM true E ρ rq' F (interface.mkOk (go.GoType.PointerType T) #l) L ∗
        pubAfterM true E ρ rq' L ∗ □ Qh hm L ∗ hdrBoundM true s E tok hm) ∨
     (⌜err ≠ GoInterface.nil⌝ ∗
       ((∃ (hm : apply.HeaderModel) (rq' : apply.IRRModel),
          ⌜rq' = apply.withHeader rq hm⌝ ∗ appliedErrM E.authOn E ρ rq' F err (Qh hm) ∗ ▷ U) ∨
        (propFailIs E.authMode err ∗ srvMaybeDeposited ρ rq ∗ (propFailRestIs err ∨ U))))))

end defs

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **An admin request's proposal in the mode `on`**: meeting `adminPropOk` and needing the admin
permission, at any header, with its client's update of the auth history (`histAu1`, fired at most once; 5b); its result
the step's determinacy at the commit and the update's result (`adminQh`), and (2026-12-22) the update, held as `U`,
left for the token `γu`'s holder if the entry is not recorded (`adminRefundRes`). -/
theorem reqPropOkM_true_admin (γ : ServerRaftNames) (γk : KVNames)
    (Gb : apply.HeaderModel → IProp GF) (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF)
    (L₀ : List EntryModel) (γu : GName) (U : IProp GF) (ha : adminPropOk rq)
    (hna : apply.needAdminPermission rq = true) (hat : attrIdOk γ.raft.cfg rq) :
    srvReqLogLb γ L₀ ∗ U ∗ □ (U -∗ histAu1 (GF := GF) γ γk Gb rq Q) ⊢
      reqPropOkM true γ γk Gb rq (fun hm L => iprop(adminQhL γ.raft.log γk rq Q L₀ hm L ∗
        adminRefundRes γk (apply.withHeader rq hm) γu U L)) := by
  iintro ⟨#HL₀, HU, #Hha⟩
  iunfold reqPropOkM
  isplitr
  · iapply primaryStamp_other _ _ (fun hk => by have h := ha.1; unfold apply.adminKindOk at h; rw [hk] at h; exact h)
  isplitl
  rotate_left
  · ipureintro; exact hat
  iintro %hm
  iunfold reqPropOkOn
  iright
  iright
  iright
  ileft
  iexists Q, L₀, γu, U
  iframe HU HL₀ Hha
  ipureintro
  exact ⟨ha, hna, rfl⟩

/-- `reqPropOkM_true_admin` under the permit's conversion (#92 7730059901). -/
theorem reqPropOkM_adminC (on : Bool) (hon : on = true) (γ : ServerRaftNames) (γk : KVNames)
    (Gb G : apply.HeaderModel → IProp GF) (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF)
    (L₀ : List EntryModel) (γu : GName) (U : IProp GF) (ha : adminPropOk rq)
    (hna : apply.needAdminPermission rq = true) (hat : attrIdOk γ.raft.cfg rq) :
    srvReqLogLb γ L₀ ∗ grantConv Gb G ∗ U ∗ □ (U -∗ histAu1 (GF := GF) γ γk G rq Q) ⊢
      reqPropOkMC on γ γk Gb rq (fun hm L => iprop(adminQhL γ.raft.log γk rq Q L₀ hm L ∗
        adminRefundRes γk (apply.withHeader rq hm) γu U L)) := by
  subst hon
  iintro ⟨#HL₀, #Hc, HU, #Hha⟩
  iapply reqPropOkMC_of_conv _ γ γk Gb G
  iframe Hc
  iapply reqPropOkM_true_admin γ γk G rq Q L₀ γu U ha hna hat $$ [HU]
  iframe HL₀ Hha HU

/-- **An admin request the apply thread answers with an error is not recorded** (2026-12-22; `adminTieAr`'s cases:
its principal not admitted, or the auth store's error, which leaves the state). -/
theorem not_admRec_of_tieErr (γk : KVNames) (rq : apply.IRRModel) (L : List EntryModel) (ar : Loc)
    (out : apply.ApplyOut) (v : go_etcd_io.etcd.server.v3.etcdserver.apply.Result)
    (hna : apply.needAdminPermission rq = true) (hv : v.Err' ≠ GoInterface.nil) (hs : out ≠ .skipped) :
    adminTieM (GF := GF) true γk rq L ar out -∗ ar ↦□ v -∗ ⌜¬ admRec γk rq L⌝ := by
  simp only [adminTieM]
  iunfold adminTieAr
  iintro (%h | %h | ⟨-, %v', #Hv', %h⟩) #Hv
  · rcases h with h | h
    · rw [hna] at h; cases h
    · exact absurd h hs
  · ipureintro
    exact fun hr => h.2 hr.1
  · icombine Hv Hv' gives %Heq
    subst Heq
    ipureintro
    exact fun hr => hr.2 (h.2 hv)

/-- **After the apply thread's error the update is taken back** (2026-12-22): the entry was not recorded
(`not_admRec_of_tieErr`), so `adminRefundRes` holds the update `U` for the token. -/
theorem appliedErrM_refund (E : apply.AEnv GF) (ρ : ReqNames) (rq' : apply.IRRModel) (F : mvcc.Log)
    (err : GoInterface) (A : List EntryModel → IProp GF) (γu : GName) (U : IProp GF)
    (hna : apply.needAdminPermission rq' = true) (hne : err ≠ GoInterface.nil) :
    kvResTok γu -∗ appliedErrM (GF := GF) true E ρ rq' F err
        (fun L => iprop(A L ∗ adminRefundRes ρ.kv rq' γu U L)) ={⊤}=∗
      appliedErrM true E ρ rq' F err A ∗ ▷ U := by
  iintro Htok H
  iunfold appliedErrM at H
  icases H with ⟨%ar, %v, %L, #Hv, %He, #HL, Hr, #HQ, #HaT⟩
  icases HQ with ⟨#HA, #HR⟩
  iunfold resultIsM at Hr
  icases Hr with ⟨%Hnn, %y, %y', %out, %Hs, %Hao, Hres, Hc, Hm, #Ht, #HrP⟩
  ihave ⟨Hres, %Hsk⟩ : iprop(apply.applyResultIs rq' true y.log ar out ∗ ⌜out ≠ .skipped⌝) $$ [Hres]
  · cases out with
    | skipped =>
      simp only [apply.applyResultIs]
      icases Hres with %Hn
      exact absurd Hn Hnn
    | _ => iframe Hres; ipureintro; intro h; cases h
  ihave %hnr := not_admRec_of_tieErr ρ.kv rq' L ar out v hna (by rw [He]; exact hne) Hsk $$ Ht Hv
  iunfold adminRefundRes at HR
  icases HR with (%hr | #HI)
  · exact absurd hr hnr
  iinv HI with HU Hclose
  iunfold kvResTok at Htok
  iunfold kvResTok at HU Hclose
  icases HU with (HU | >Htok')
  rotate_left
  · ihave %Hv := dghostVar_valid_2 _ _ _ _ _ $$ Htok Htok'
    exfalso
    have h := DFrac.valid_own_op Hv.1
    exact absurd h (by decide)
  imod Hclose $$ [Htok] with -
  · inext; iright; iexact Htok
  imodintro
  iframe HU
  iapply (appliedErrM_intro true E ρ rq' F err A ar v L y y' out He Hnn Hs Hao) $$ HL Hv Hres Hc Hm Ht HrP HA HaT

/-- **`dispatch`'s answer to an admitted admin request is a response of its type.** -/
theorem dispatchAnswer_admin (rq : apply.IRRModel) (log : mvcc.Log) (skip : Bool)
    (resp err : GoInterface) (tr : Loc) (o : apply.Outcome) (T : go.GoType)
    (hT : adminRespTy (apply.dispatchKind rq) = some T) :
    apply.dispatchAnswer (GF := GF) rq log skip resp err tr o ⊢
      apply.dispatchAnswer rq log skip resp err tr o ∗
        ⌜∃ r : Loc, resp = interface.mkOk (go.GoType.PointerType T) #r⌝ := by
  unfold apply.dispatchAnswer
  revert hT
  cases apply.dispatchKind rq <;> intro hT <;> simp only [adminRespTy, reduceCtorEq] at hT <;>
    (cases hT; iintro ⟨%r, %h, #Hro⟩; isplitl
     · iexists r; iframe Hro; ipureintro; exact h
     ipureintro; exact ⟨r, h.1⟩)

omit package_sem in
/-- **The response message of an admin request kind** (#101 item 6): the protobuf instance whose frozen
view `dispatch`'s answer gives (`apply.dispatchAnswer`'s `adminRespRo`), for the kinds whose reply the
service passes on frozen. -/
def adminRespC : apply.ReqKind → Option (PbTypeC GF)
  | .authDisable => some EtcdPb.pbAuthDisableRespC
  | .authUserDelete => some EtcdPb.pbAuthUserDeleteRespC
  | .authUserChangePassword => some EtcdPb.pbAuthUserChangePasswordRespC
  | .authUserRevokeRole => some EtcdPb.pbAuthUserRevokeRoleRespC
  | .authRoleRevokePermission => some EtcdPb.pbAuthRoleRevokePermissionRespC
  | .authRoleDelete => some EtcdPb.pbAuthRoleDeleteRespC
  | _ => none

omit package_sem in
/-- **Without an error, `dispatch`'s answer to such an admin request is its message, frozen**
(`adminRespRo`'s success arm; #101 item 6). -/
theorem dispatchAnswer_admin_ro (rq : apply.IRRModel) (log : mvcc.Log) (skip : Bool)
    (tr : Loc) (o : apply.Outcome) (T : go.GoType) (I : PbTypeC GF) (l : Loc)
    (hT : adminRespTy (apply.dispatchKind rq) = some T)
    (hI : adminRespC (GF := GF) (apply.dispatchKind rq) = some I) :
    apply.dispatchAnswer (GF := GF) rq log skip (interface.mkOk (go.GoType.PointerType T) #l)
      GoInterface.nil tr o ⊢ ∃ c : I.data.C, I.data.roC l c := by
  unfold apply.dispatchAnswer
  revert hT hI
  cases apply.dispatchKind rq <;> intro hT hI <;> simp only [adminRespTy, adminRespC, reduceCtorEq] at hT hI <;>
    (cases hT; cases hI; iintro ⟨%r, %h, Hro⟩
     rw [← apply.mkOk_ptr_inj _ _ _ h.1]
     iunfold apply.adminRespRo at Hro
     icases Hro with (⟨%hc, -⟩ | Hro)
     · exact absurd rfl hc
     iexact Hro)

omit package_sem in
/-- **Without an error, `dispatch`'s answer to an admitted admin request is not `nil`** (a fresh
response). -/
theorem dispatchAnswer_admin_nn (rq : apply.IRRModel) (log : mvcc.Log) (skip : Bool)
    (tr : Loc) (o : apply.Outcome) (T : go.GoType) (l : Loc)
    (hT : adminRespTy (apply.dispatchKind rq) = some T) :
    apply.dispatchAnswer (GF := GF) rq log skip (interface.mkOk (go.GoType.PointerType T) #l)
      GoInterface.nil tr o ⊢ ⌜l ≠ null⌝ := by
  unfold apply.dispatchAnswer
  revert hT
  cases apply.dispatchKind rq <;> intro hT <;> simp only [adminRespTy, reduceCtorEq] at hT <;>
    (cases hT; iintro ⟨%r, %h, -⟩; ipureintro
     rw [apply.mkOk_ptr_inj _ _ _ h.1]; exact h.2 rfl)

/-- **The Auth entry points' contract, in the mode `on`** (see the file header): for an admitted
admin request (`adminRespTy`, `adminPropOk`), `raftRequest.spec` with auth on is `authRaftOk` over
`adminPreOn` (its `Hh` giving the request's history update, `hh`; 5b), answering any `Q` that
`adminOutOn` gives. -/
theorem authRaftOk_on (hRR : EtcdServer.raftRequest.spec (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk) (tok : Option GoString)
    (cd : context.ContextDesc (IProp GF)) (rq : apply.IRRModel) (F : mvcc.Log) (T : go.GoType)
    (Hh : IProp GF) (Qa : List auth.AuthState → IProp GF) (L₀ : List EntryModel)
    (Q : Loc → GoInterface → IProp GF)
    (hid : rq.id = W64 0) (hT : adminRespTy (apply.dispatchKind rq) = some T)
    (ha : adminPropOk rq)
    (hna : apply.needAdminPermission rq = true)
    (hh : Hh ⊢ adminHistAuR s E ρ tok rq Qa L₀ Hh)
    (hQ : ∀ l err, adminOutOn s E ρ tok rq F (adminQhL ρ.raft.raft.log ρ.kv rq Qa L₀) Hh T l err ⊢ Q l err) :
    ⊢ authRaftOk (GF := GF) s ctx rq T (adminPreOn s E ρ ctx tok cd F Hh) Q := by
  iunfold authRaftOk
  iintro %p !> %Φ ⟨HP, Hirr, Hh⟩ HΦ
  iunfold adminPreOn at HP
  icases HP with ⟨#Hpkg, #Hsrv, Hrd, Hard, Hcred, #Hctx, #Hlib, #HtokC, #Hspc, #Hst, #HF, Hhh⟩
  ihave %hon := isServerReqM_authOn true s E ρ $$ Hsrv
  ihave %hau := isServerReqM_au true s E ρ $$ Hsrv
  ihave #HtokR : □ (⌜true = true⌝ → auth.ctxToken (GoInterface.ok ctx) tok) $$ []
  · iintro !> -; iapply HtokC; ipureintro; first | rfl | exact hon
  have hRR := hRR s E ρ
  rw [hau] at hRR
  -- (2026-12-22) the update held as `U`, with the token of its return
  ihave Hau := hh $$ Hhh
  iunfold adminHistAuR at Hau
  icases Hau with ⟨#HL₀, %G, %U, #Hc, HU, #HUau, #HUh⟩
  iapply wp_fupd
  imod kvResTok_alloc (GF := GF) with ⟨%γu, Htok⟩
  ihave Hperm : iprop(Hh ∧ reqPropOkMC true ρ.raft ρ.kv (hdrBoundM true s E tok) rq
      (fun hm L => iprop(adminQhL ρ.raft.raft.log ρ.kv rq Qa L₀ hm L ∗
        adminRefundRes ρ.kv (apply.withHeader rq hm) γu U L))) $$ [HU]
  · isplit
    · iapply HUh $$ HU
    iapply reqPropOkM_adminC (GF := GF) _ rfl ρ.raft ρ.kv _ G rq Qa L₀ γu U ha hna
      (attrIdOk_of_kind _ _ (fun h => by rw [h] at hT; simp [adminRespTy] at hT))
    iframe HL₀ Hc HU HUau
  wp_apply hRR ctx cd tok p rq (fun hm L => iprop(adminQhL ρ.raft.raft.log ρ.kv rq Qa L₀ hm L ∗
      adminRefundRes ρ.kv (apply.withHeader rq hm) γu U L)) Hh F hid (irrDepthOk_of_adminRespTy hT)
      $$ [Hrd Hard Hcred Hirr Hh Hperm] as %resp %err ⟨Hrd, Hard, Hres⟩
  · iframe # Hrd Hard Hcred Hirr Hperm Hh
  icases Hres with (⟨%Herr, %hm, %rq', %L, %Hwire, #HL, Hok, #HpAf, ⟨#HQh, -⟩, #Hhb⟩ | ⟨⟨%Hre, %Hne⟩, #HaE, Hfail⟩)
  · subst Herr
    iunfold appliedOkM at Hok
    icases Hok with ⟨%x, %x', %o, %skip, %Hstep, Hans, Hok⟩
    have hT' : adminRespTy (apply.dispatchKind rq') = some T := by rw [Hwire]; exact hT
    ihave ⟨Hans, %Hty⟩ := dispatchAnswer_admin rq' x.log skip resp GoInterface.nil null o T hT' $$ Hans
    obtain ⟨l, rfl⟩ := Hty
    imodintro
    iapply HΦ
    isplitl []
    · iapply applyErrIs_nil
    ileft
    isplitr
    · ipureintro; rfl
    iexists l
    isplitr
    · ipureintro; rfl
    iapply hQ
    iunfold adminOutOn
    iframe Hrd Hard
    ileft
    isplitr
    · ipureintro; rfl
    iexists hm, rq', L
    iframe #
    isplitr
    · ipureintro; exact Hwire
    iunfold appliedOkM
    iexists x, x', o, skip
    iframe Hans Hok
    ipureintro; exact Hstep
  · subst Hre
    have hna' : ∀ hm, apply.needAdminPermission (apply.withHeader rq hm) = true := fun hm => by
      rw [← hna]; rfl
    ihave Hfail : iprop(|={⊤}=> ((∃ (hm : apply.HeaderModel) (rq' : apply.IRRModel),
          ⌜rq' = apply.withHeader rq hm⌝ ∗ appliedErrM E.authOn E ρ rq' F err (adminQhL ρ.raft.raft.log ρ.kv rq Qa L₀ hm) ∗ ▷ Hh) ∨
        (propFailIs E.authMode err ∗ srvMaybeDeposited ρ rq ∗ (propFailRestIs err ∨ Hh)))) $$ [Hfail Htok]
    · icases Hfail with (⟨%hm, %rq', %Hwire, Herr, -⟩ | ⟨-, HpF0, Hdep, -, Hback⟩)
      · have Hw : rq' = apply.withHeader rq hm := Hwire
        subst Hw
        imod appliedErrM_refund E ρ (apply.withHeader rq hm) F err (adminQhL ρ.raft.raft.log ρ.kv rq Qa L₀ hm) γu U
          (hna' hm) Hne $$ Htok Herr with ⟨Herr, HU⟩
        imodintro
        ileft; iexists hm, (apply.withHeader rq hm); rw [hon]; iframe Herr
        isplitr
        · ipureintro; rfl
        inext; iapply HUh $$ HU
      · imodintro
        iright; iframe HpF0 Hdep Hback
    imod Hfail with Hfail
    imodintro
    iapply HΦ
    iframe HaE
    iright
    isplitr
    · ipureintro; exact ⟨rfl, Hne⟩
    iapply hQ
    iunfold adminOutOn
    iframe Hrd Hard
    iright
    isplitr
    · ipureintro; exact Hne
    iexact Hfail

end lemmas

end EtcdGrove
end Perennial

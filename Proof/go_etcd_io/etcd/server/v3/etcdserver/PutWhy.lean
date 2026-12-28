/-
**Why a put was refused** (error reasons, 2026-12-22), for `EtcdServer.Put.spec`. Lean-first (no Rocq counterpart).

A put is checked at apply (`apply/auth.go`: `IsPutPermitted`, `auth/store.go:868-906`), at the auth state its entry
met. `putWhy` says why it failed with `ErrUserEmpty` or `ErrPermissionDenied` (`permErrIs`): that check's reason
(`permRejAt`), at the model's auth state after a prefix of the requested log that extends the caller's lower bound.
No other failure of a put has either error: the other appliers' and the backend's are other packages' variables, and
of the proposal's failures only `AuthInfoFromCtx`'s is an auth variable's, `ErrInvalidAuthToken`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthWhy
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvProposer
public import Proof.go_etcd_io.raft.v3.Base

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

local macro "mem_tac" : tactic =>
  `(tactic| repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **Why the put `op` failed with the error `err`, if a permission error** (persistent; error reasons, 2026-12-22):
with the deployment's auth on and no lease, an `ErrUserEmpty` or `ErrPermissionDenied` (`permErrIs`) is the auth
layer's refusal at apply. For some header `hm` the server stamped, the caller's (`hdrBoundM true`: the empty user at
revision `0`, or one its token `tok` names), and some prefix `L` of the requested log that extends the caller's lower
bound `L₁`, the store refuses the header's principal the put's permissions at the model's auth state after `L`
(`permRejAt`: auth enabled, and which check failed). So a permission granted at `L₁` and not revoked since does not
lead to it. A put with a lease is also refused for the lease's other keys: not tied. -/
def putWhy (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString) (op : OpFull)
    (L₁ : List EntryModel) (err : GoInterface) : IProp GF :=
  iprop(□ (⌜op.leaseID = W64 0 ∧ ρ.kv.au = true⌝ -∗ permErrIs err -∗
    ∃ (hm : apply.HeaderModel) (L : List EntryModel), hdrBoundM true s E tok hm ∗ srvReqLogLb ρ.raft L ∗
      ⌜L₁ <+: L⌝ ∗
      permRejAt (kvAuth ρ.kv L) (auth.authInfoM (apply.principalOf (apply.withHeader (irrPut op) hm)))
        (reqPerms (apply.withHeader (irrPut op) hm)) err))

instance putWhy_persistent (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString) (op : OpFull)
    (L₁ : List EntryModel) (err : GoInterface) : Persistent (putWhy (GF := GF) s E ρ tok op L₁ err) := by
  unfold putWhy; infer_instance

/-- With the deployment's auth off there is nothing to say. -/
theorem putWhy_off (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString) (op : OpFull)
    (L₁ : List EntryModel) (err : GoInterface) (h : ρ.kv.au = false) :
    ⊢ putWhy (GF := GF) s E ρ tok op L₁ err := by
  unfold putWhy
  iintro !> %Hc
  exact absurd Hc.2 (by rw [h]; decide)

/-- An error that is no auth error variable's is no permission error. -/
theorem putWhy_of_notAuth (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString) (op : OpFull)
    (L₁ : List EntryModel) (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      □ (authErrVarAnyIs err -∗ False) -∗ putWhy (GF := GF) s E ρ tok op L₁ err := by
  unfold putWhy
  iintro #Pa #Hn !> - #Hp
  ihave #Ha := permErrIs_any err $$ Pa Hp
  iexfalso
  iapply Hn $$ Ha

/-- An `etcdserver/errors` variable's error is no permission error. -/
theorem putWhy_of_errorsVar (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString) (op : OpFull)
    (L₁ : List EntryModel) (err : GoInterface) (X m : GoString)
    (hX : (X, m) ∈ go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs)
    (hm : m ∉ go_etcd_io.etcd.server.v3.auth.authErrTexts) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      txn.errVarIs X err -∗ putWhy (GF := GF) s E ρ tok op L₁ err := by
  iintro #Pa #Pe #Hx
  iapply putWhy_of_notAuth $$ Pa
  iintro !> #Ha
  iapply errorsVar_authErrVarAnyIs X m hX hm err $$ Pa Pe Hx Ha

/-- **A proposal's failure is no permission error** (`v3_server.go:1062-1140`): the request side's error is
`ErrInvalidAuthToken`; every other is another package's variable, a context's error or protobuf's. -/
theorem putWhy_of_propFailIs (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString) (op : OpFull)
    (L₁ : List EntryModel) (M : auth.AuthMode) (err : GoInterface) (herr : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      propFailIs M err -∗ putWhy (GF := GF) s E ρ tok op L₁ err := by
  iintro #Pr #Pa #Pe #H
  iunfold propFailIs at H
  icases H with (#H | ⟨-, -, #H⟩ | #H | #H | #H | #H | #H)
  · iapply putWhy_of_errorsVar s E ρ tok op L₁ err _ go!"etcdserver: too many requests"
      (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) (by decide) $$ Pa Pe H
  · unfold putWhy
    iintro !> - #Hp
    iexfalso
    iapply permErrIs_not_invalidToken err $$ Pa H Hp
  · iapply putWhy_of_notAuth $$ Pa
    iintro !> #Ha
    iunfold marshalErrIs at H
    icases H with ⟨-, -, %Hm, -⟩
    ihave ⟨%x, %m, ⟨%Hx, -⟩, -⟩ := authErrVarAnyIs_cell err herr $$ Pa Ha
    exfalso
    subst Hx
    rcases Hm with h | ⟨t, l, h, ht⟩
    · injection h with h; injection h with h
      unfold google_golang_org.protobuf.internal.impl.errInvalidUTF8.ty at h; cases h
    · injection h with h; injection h with h
      injection h with h; exact ht h.symm
  · iapply putWhy_of_errorsVar s E ρ tok op L₁ err _ go!"etcdserver: request is too large"
      (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) (by decide) $$ Pa Pe H
  · -- raft's `Propose`
    iapply putWhy_of_notAuth $$ Pa
    iintro !> #Ha
    ihave #Hrinit := go_etcd_io.raft.v3.isInitialized_access $$ Pr
    unfold go_etcd_io.raft.v3.isInitialized
    icases Hrinit with ⟨%e1, %e2, %e3, %e4, %e5, %_, %_, %_, %_, %_, #Hrinit⟩
    iNamed Hrinit
    iunfold raftPropErrIs at H
    icases H with (%Hn | #Hs | #Hd | #Hc)
    · exact absurd Hn herr
    · iapply errVarCell_authErrVarAnyIs _ _ err (by decide) herr $$ Pa ErrStoppedCell Hs Ha
    · iapply errVarCell_authErrVarAnyIs _ _ err (by decide) herr $$ Pa ErrPropDroppedCell Hd Ha
    · ihave #Hr : readErrIs (GF := GF) err $$ []
      · iunfold readErrIs; iright; ileft; iexact Hc
      ihave %h := readErrIs_authErrVarAnyIs err $$ [$Pa $Pe] Hr Ha
      exact absurd h herr
  · iunfold ctxPropErrIs at H
    icases H with (#H | #H | #H | #H)
    · iapply putWhy_of_errorsVar s E ρ tok op L₁ err _ go!"etcdserver: request cancelled"
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) (by decide) $$ Pa Pe H
    · iapply putWhy_of_errorsVar s E ρ tok op L₁ err _ go!"etcdserver: request timed out"
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) (by decide) $$ Pa Pe H
    · iapply putWhy_of_errorsVar s E ρ tok op L₁ err _
        go!"etcdserver: request timed out, possibly due to previous leader failure"
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) (by decide) $$ Pa Pe H
    · iapply putWhy_of_errorsVar s E ρ tok op L₁ err _
        go!"etcdserver: request timed out, possibly due to connection lost"
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) (by decide) $$ Pa Pe H
  · iapply putWhy_of_errorsVar s E ρ tok op L₁ err _ go!"etcdserver: server stopped"
      (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) (by decide) $$ Pa Pe H

/-- **An applied put's error, why** (error reasons, 2026-12-22): of the put's result at the committed prefix `L`
(`appliedErrM`), at the proposal's result at the lower bound `L₀` (`putQhOn`), itself past the caller's `L₁`. The auth
layer's rejection is the model's refusal at `L` (`modelOutM true`'s tie), so the result is `grantedRes`'s refused arm:
a prefix of the requested log past `L₀` with `L`'s auth state; and the rejection's error is the store's
(`putRejTie`). Every other outcome's error is another package's variable. -/
theorem putWhy_of_appliedErrM (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (op : OpFull) (hm : apply.HeaderModel) (F : mvcc.Log) (err : GoInterface) (γc : GName)
    (Q : KVState → IProp GF) (L₀ L₁ : List EntryModel) (h01 : L₁ <+: L₀) (herr : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease -∗
      hdrBoundM true s E tok hm -∗
      appliedErrM true E ρ (apply.withHeader (irrPut op) hm) F err
        (putQhOn ρ.raft.raft.log ρ.kv op γc Q L₀ hm) -∗
      putWhy (GF := GF) s E ρ tok op L₁ err := by
  iintro #Pa #Pe #Pl #Hhb H
  by_cases hl0 : op.leaseID = W64 0
  rotate_left
  · unfold putWhy
    iintro !> %Hc
    exact absurd Hc.1 hl0
  have Hk : apply.dispatchKind (apply.withHeader (irrPut op) hm) = .put := by
    rw [dispatchKind_withHeader, irrPut_kind]
  iunfold appliedErrM at H
  icases H with ⟨%ar, %v, %L, #Hv, %He, -, Hr, #HQ, -⟩
  iunfold resultIsM at Hr
  icases Hr with ⟨%Hnn, %y, %y', %out, %Hs, %Hao, Hres, -, -, -, #Hrt⟩
  obtain ⟨Hstep, -, -, Hmo⟩ := Hs
  replace Hstep := apply.applyStep_of_Cl (apply.not_claimSkips_kind (by rw [Hk]; decide)) Hstep
  rcases out with _ | _ | ⟨o, skip⟩
  · simp only [apply.applyResultIs]
    icases Hres with %h
    exact absurd h Hnn
  · exfalso
    have h1 := Hstep.1
    simp [apply.needAdminPermission, apply.withHeader, irrPut, apply.irrEmpty] at h1
  simp only [apply.applyResultIs, apply.dispatchResult, _root_.or_true, ↓reduceIte]
  icases Hres with ⟨-, %v', #Hv', Hans, -⟩
  icombine Hv Hv' gives %hvv
  subst hvv
  iunfold apply.dispatchAnswer at Hans
  rw [Hk]
  icases Hans with ⟨%op', %r, %Hop, Hpo⟩
  rw [He]
  rcases o with k | ⟨l, ns⟩
  · simp only [apply.putAnswerIs, apply.putOutcomeIs]
    icases Hpo with ⟨-, Hrj⟩
    cases k with
    | corrupt =>
      simp only [apply.rejErrIs]
      iapply putWhy_of_errorsVar s E ρ tok op L₁ err _ go!"etcdserver: corrupt cluster"
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) (by decide) $$ Pa Pe Hrj
    | noSpace =>
      simp only [apply.rejErrIs]
      iapply putWhy_of_errorsVar s E ρ tok op L₁ err _ go!"etcdserver: no space"
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) (by decide) $$ Pa Pe Hrj
    | auth =>
      have Htie := modelOutM_true_table ρ.kv _ L y.log _ Hmo
      have Hng : ¬ grantedAt ρ.kv (apply.withHeader (irrPut op) hm) L := by
        have h := (Htie (by rw [Hk]; rfl) rfl _ skip rfl).1 rfl
        rw [grantedAt_iff, modelOutM_kvModel true _ _ _ _ _ Hmo]; exact h
      iunfold putQhOn at HQ
      icases HQ with ⟨#HQ, -⟩
      iunfold grantedRes at HQ
      icases HQ with (⟨%Hg, -⟩ | ⟨-, #Hlb⟩ | %Hcp)
      · exact absurd Hg.1 Hng
      rotate_left
      · -- (#89 piece E) a put capped at `L` is refused for space, not by the auth layer
        exact absurd (modelOutM_not_capped true _ _ _ _ _ _ (fun h => by cases h) Hmo) (fun h => h Hcp)
      iunfold reqLbRes at Hlb
      icases Hlb with ⟨%Lr, #HLr, %HLe⟩
      have Hau : kvAuth ρ.kv Lr = kvAuth ρ.kv L := by unfold kvAuth; rw [HLe.2.1]
      iunfold putRejTie at Hrt
      ihave ⟨%w, #Hw, #Hrej⟩ := Hrt $$ %op %skip []
      · ipureintro; exact ⟨Hk, rfl, hl0, rfl⟩
      icombine Hv Hw gives %hvw
      subst hvw
      unfold putWhy
      iintro !> - -
      iexists hm, Lr
      iframe Hhb
      isplitr
      · unfold srvReqLogLb; iexact HLr
      isplitr
      · ipureintro; exact h01.trans HLe.1
      rw [Hau, ← He]
      iexact Hrej
    | notPrimary =>
      exfalso
      have hd := Hstep.2.1
      unfold apply.dispatchStep at hd
      rw [Hk] at hd
      simp only [apply.preV3Kind, apply.storeKind] at hd
      simp at hd
      have hb := chainStep_rejected_notPrimary _ hd
      unfold apply.backendStep at hb
      rw [Hk] at hb
      simp at hb
    | backend =>
      simp only [apply.rejErrIs]
      icases Hrj with (#Hrj | #Hrj)
      · iapply putWhy_of_notAuth $$ Pa
        iintro !> #Ha
        ihave Hli : (go_etcd_io.etcd.server.v3.lease.leaseInit : IProp GF) $$ []
        · iapply isPkgInit_access $$ Pl
        icases Hli with ⟨-, -, -, -, -, -, -, #CNF, -⟩
        iunfold txn.errVarIs at Hrj
        icases Hrj with ⟨%e, #Hc, %Hee⟩
        rw [Hee]
        iapply errVarCell_authErrVarAnyIs _ _ _ (by decide) (by intro h; cases h) $$ Pa CNF Hc Ha
      · iapply putWhy_of_errorsVar s E ρ tok op L₁ err _ go!"etcdserver: key not found"
          (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) (by decide) $$ Pa Pe Hrj
  · simp only [apply.putAnswerIs, apply.putOutcomeIs, apply.noSpaceErrIs]
    icases Hpo with ⟨⟨-, Hns⟩, -⟩
    cases ns
    · simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hns with %h
      exact absurd h herr
    · simp only [↓reduceIte]
      iapply putWhy_of_errorsVar s E ρ tok op L₁ err _ go!"etcdserver: no space"
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) (by decide) $$ Pa Pe Hns

end defs

end EtcdGrove
end Perennial

/-
**`dispatch`'s reply, lent to its deferred warnings** (#81, F1's fix, the Warn commit: coordinator-E #81
7430111726, 7433908807). `dispatch`'s deferred `txn.WarnOfExpensiveRequest`/`WarnOfFailedRequest` take the
reply `ar.Resp` with a `Size` triple lending `P` (`txn.sizeOk`), or the reply nil or a typed nil
(`warnRespOk`): here, from what `dispatch`'s result holds (`dispatchResult`, `grantRes`, `opAnsR`; R-W
D2-D10), a `P` with its `warnRespOk` and the way back (`warnLend_*`).

The size triples they use (`proto.SizePb`, the seven `PbModelSize.specHdrLent`, `PbCodecOk` of the twelve
admin replies and `Authenticate`'s) are one law, `apply.warnLend.law`, which the linking modules discharge
(`WarnLendLinked.lean`); nothing here is trusted.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.InvUber
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.ReplyLentBridge
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AuthStepsX
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AuthQueryReq
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.WarnSizeOk
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.ReplyRt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.TxnReplyRt

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3 EtcdPb

namespace apply

/-- **The kinds whose answer in `dispatch`'s result says what the reply is** (`dispatchAnswer`'s arms
other than `| _ => True`): the KV requests, the compaction, the revocation, the cluster setters and the
twelve admin kinds with a frozen reply. The grant's reply is `grantRes`'s, `Authenticate`'s
`adminDone`'s. -/
def warnKind : ReqKind → Bool
  | .put | .deleteRange | .range | .txn | .compaction | .leaseRevoke
  | .clusterVersionSet | .clusterMemberAttrSet | .downgradeInfoSet | .downgradeVersionTest | .leasePrimary
  | .authEnable | .authDisable | .authStatus | .authUserAdd | .authUserDelete | .authUserChangePassword
  | .authUserGrantRole | .authUserRevokeRole | .authRoleAdd | .authRoleGrantPermission
  | .authRoleRevokePermission | .authRoleDelete | .alarm => true
  | _ => false

/-- `rqOk`'s kinds but the grant are `warnKind`s. -/
theorem warnKind_of_rqOk [GooseExts] (lm : lease.Mode) (log : mvcc.Log) (rq : IRRModel)
    (h : rqOk lm log rq) (hn : dispatchKind rq ≠ .none) (hg : dispatchKind rq ≠ .leaseGrant) :
    warnKind (dispatchKind rq) = true := by
  unfold rqOk at h
  cases hd : dispatchKind rq <;> simp_all [warnKind]

/-- The KV kinds and the revocation are `warnKind`s. -/
theorem warnKind_of_kv (k : ReqKind) (h : isKVKind k = true ∨ k = .leaseRevoke) :
    warnKind k = true := by
  rcases h with h | h
  · cases k <;> simp_all [isKVKind, warnKind]
  · subst h; rfl

/-- `adminKindOk`'s kinds but `Authenticate` are `warnKind`s. -/
theorem warnKind_of_adminKindOk (rq : IRRModel) (h : adminKindOk rq)
    (ha : dispatchKind rq ≠ .authenticate) : warnKind (dispatchKind rq) = true := by
  unfold adminKindOk at h
  cases hd : dispatchKind rq <;> simp_all [warnKind]

theorem leaseRevoke_some_of (rq : IRRModel) (h : dispatchKind rq = .leaseRevoke) :
    rq.leaseRevoke.isSome = true := by
  simp only [dispatchKind, ite_eq_iff', reduceCtorEq, and_false, false_or, or_false] at h
  exact h.2.2.2.2.2.2.2.2.2.2.1

theorem leaseGrant_some_of (rq : IRRModel) (h : dispatchKind rq = .leaseGrant) :
    rq.leaseGrant.isSome = true := by
  simp only [dispatchKind, ite_eq_iff', reduceCtorEq, and_false, false_or, or_false] at h
  exact h.2.2.2.2.2.2.2.2.2.1

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **The size triples `dispatch`'s deferred warnings need of its replies** (one law; discharged by
`warnLend_law_holds`, `WarnLendLinked.lean`, from proofs over the model): `proto.Size` of a frozen
reply of a `PbCodecOk` type, the seven replies whose header the gRPC layer fills later (their header
lent), and the seventeen frozen reply types `dispatch` answers. -/
abbrev warnLend.law : Prop :=
  proto.SizePb.spec (GF := GF) (hG := hG) ∧
  PutResponse.PbModelSize.specHdrLent (GF := GF) (hG := hG) ∧
  DeleteRangeResponse.PbModelSize.specHdrLent (GF := GF) (hG := hG) ∧
  RangeResponse.PbModelSize.specHdrLent (GF := GF) (hG := hG) ∧
  TxnResponse.PbModelSize.specHdrLent (GF := GF) (hG := hG) ∧
  CompactionResponse.PbModelSize.specHdrLent (GF := GF) (hG := hG) ∧
  LeaseGrantResponse.PbModelSize.specHdrLent (GF := GF) (hG := hG) ∧
  LeaseRevokeResponse.PbModelSize.specHdrLent (GF := GF) (hG := hG) ∧
  PbCodecOk (pbAuthEnableRespC (GF := GF)) ∧ PbCodecOk (pbAuthDisableRespC (GF := GF)) ∧
  PbCodecOk (pbAuthStatusRespC (GF := GF)) ∧ PbCodecOk (pbAuthUserAddRespC (GF := GF)) ∧
  PbCodecOk (pbAuthUserDeleteRespC (GF := GF)) ∧ PbCodecOk (pbAuthUserChangePasswordRespC (GF := GF)) ∧
  PbCodecOk (pbAuthUserGrantRoleRespC (GF := GF)) ∧ PbCodecOk (pbAuthUserRevokeRoleRespC (GF := GF)) ∧
  PbCodecOk (pbAuthRoleAddRespC (GF := GF)) ∧ PbCodecOk (pbAuthRoleGrantPermissionRespC (GF := GF)) ∧
  PbCodecOk (pbAuthRoleRevokePermissionRespC (GF := GF)) ∧ PbCodecOk (pbAuthRoleDeleteRespC (GF := GF)) ∧
  PbCodecOk (pbAuthenticateRespC (GF := GF)) ∧
  AlarmResponse.PbModelSize.specOwned (GF := GF) (hG := hG) ∧
  PbCodecOk (pbAuthUserGetRespC (GF := GF)) ∧ PbCodecOk (pbAuthUserListRespC (GF := GF)) ∧
  PbCodecOk (pbAuthRoleGetRespC (GF := GF)) ∧ PbCodecOk (pbAuthRoleListRespC (GF := GF))

/-- **What the warnings take of the reply `resp`, lending `P`** (the Warn specs' premise): the nil
interface, or a `*T` holding `l`, nil or with a `Size` triple lending `P`. -/
abbrev warnRespOk (resp : GoInterface) (P : IProp GF) : IProp GF :=
  iprop(⌜resp = GoInterface.nil⌝ ∨ ∃ (T : go.GoType) (l : Loc),
    ⌜resp = interface.mkOk (go.GoType.PointerType T) #l⌝ ∗ (⌜l = null⌝ ∨ txn.sizeOk resp P))

/-- **`resp` lent**, the way back to `X`. -/
abbrev warnLent (resp : GoInterface) (X : IProp GF) : IProp GF :=
  iprop(∃ P : IProp GF, P ∗ □ warnRespOk resp P ∗ (P -∗ X))

/-- A `Size` triple lending `P` lends `P ∗ R`. -/
theorem sizeOk_frame (m : GoInterface) (P R : IProp GF) :
    txn.sizeOk m P ⊢ txn.sizeOk m iprop(P ∗ R) := by
  iintro #H
  iunfold txn.sizeOk at H
  iunfold txn.sizeOk
  iintro !> %Φ !> ⟨#Hpkg, HP, HR⟩ HΦ
  wp_apply H $$ [$Hpkg $HP] as %n HP
  iapply HΦ
  iframe

theorem warnRespOk_frame (resp : GoInterface) (R : IProp GF) :
    warnRespOk resp iprop(True) ⊢ warnRespOk resp R := by
  iintro (%h | ⟨%T, %l, %h, (%hl | #Hs)⟩)
  · ileft; ipureintro; exact h
  · iright; iexists T, l; iframe %h; ileft; ipureintro; exact hl
  · iright; iexists T, l; isplitr
    · ipureintro; exact h
    iright
    ihave #H2 := sizeOk_frame resp iprop(True) R $$ Hs
    iunfold txn.sizeOk
    iunfold txn.sizeOk at H2
    iintro !> %Φ !> ⟨#Hpkg, HR⟩ HΦ
    wp_apply H2 $$ [$Hpkg $HR] as %n ⟨-, HR⟩
    iapply HΦ $$ HR

/-- **A reply whose answer is persistent** (beside a persistent `A`): lend the answer itself. -/
theorem warnLent_persA (resp : GoInterface) (A X : IProp GF) [Persistent A]
    (h : A ∗ X ⊢ □ warnRespOk resp iprop(True)) : A ∗ X ⊢ warnLent resp X := by
  refine (and_intro h .rfl).trans ?_
  iintro ⟨#Hd, #HA, HX⟩
  iexists X
  iframe HX
  isplitl []
  · imodintro
    iapply warnRespOk_frame resp X $$ Hd
  · iintro H; iexact H

theorem warnRespOk_nil (P : IProp GF) : ⊢ □ warnRespOk GoInterface.nil P := by
  iintro !>; ileft; ipureintro; rfl

theorem warnRespOk_null (T : go.GoType) (l : Loc) (P : IProp GF) (h : l = null) :
    ⊢ □ warnRespOk (interface.mkOk (go.GoType.PointerType T) #l) P := by
  iintro !>; iright; iexists T, l; isplitr
  · ipureintro; rfl
  ileft; ipureintro; exact h

theorem warnRespOk_sized (T : go.GoType) (l : Loc) (P : IProp GF)
    (h : ⊢ txn.sizeOk (GF := GF) (interface.mkOk (go.GoType.PointerType T) #l) P) :
    ⊢ □ warnRespOk (interface.mkOk (go.GoType.PointerType T) #l) P := by
  iintro !>; iright; iexists T, l; isplitr
  · ipureintro; rfl
  iright; iapply h

/-- A frozen reply of a `PbCodecOk` type. -/
theorem warnRespOk_roC (hSz : proto.SizePb.spec (GF := GF) (hG := hG)) (I : PbTypeC GF)
    (hI : PbCodecOk I) (T : go.GoType) (hT : I.data.ty = T) (l : Loc) (c : I.data.C) :
    I.data.roC l c ⊢ □ warnRespOk (interface.mkOk (go.GoType.PointerType T) #l) iprop(True) := by
  subst hT
  iintro #H
  imodintro
  iright; iexists I.data.ty, l; isplitr
  · ipureintro; rfl
  iright
  iapply txn.sizeOk_roC hSz I hI l c $$ H

/-- An admin arm of `dispatchAnswer`. -/
theorem warnRespOk_admin (hSz : proto.SizePb.spec (GF := GF) (hG := hG)) (I : PbTypeC GF)
    (hI : PbCodecOk I) (T : go.GoType) (hT : I.data.ty = T) (resp err : GoInterface) :
    (∃ r : Loc, ⌜resp = interface.mkOk (go.GoType.PointerType T) #r ∧ (err = GoInterface.nil → r ≠ null)⌝ ∗
      adminRespRo I r err) ⊢ □ warnRespOk resp iprop(True) := by
  iintro ⟨%r, %hrr, Hro⟩
  obtain ⟨hr, -⟩ := hrr
  subst hr
  iunfold adminRespRo at Hro
  icases Hro with (%h | ⟨%c, #Hc, -⟩)
  · iapply warnRespOk_null T r _ h.2
  · iapply warnRespOk_roC hSz I hI T hT r c $$ Hc

/-- A reply frozen, or nil (`adminRespRo`). -/
theorem warnRespOk_queryRo (hSz : proto.SizePb.spec (GF := GF) (hG := hG)) (I : PbTypeC GF)
    (hI : PbCodecOk I) (T : go.GoType) (hT : I.data.ty = T) {r : Loc} {err : GoInterface} :
    adminRespRo I r err ⊢ □ warnRespOk (interface.mkOk (go.GoType.PointerType T) #r) iprop(True) := by
  iintro Hro
  iunfold adminRespRo at Hro
  icases Hro with (%h | ⟨%c, #Hc, -⟩)
  · iapply warnRespOk_null T r _ h.2
  · iapply warnRespOk_roC hSz I hI T hT r c $$ Hc

set_option hygiene false in
/-- The persistent arms: the answer read off `dispatchResult`'s `ar` (the same `v`). -/
local macro "pers_arm" t:term : tactic => `(tactic| (
  refine warnLent_persA _ _ _ ?_
  iintro ⟨#Har, -, -, %v', #Hv', Hans, -⟩
  ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ Har Hv'
  subst e
  iapply ($t) $$ Hans))

/-- **The answer in `dispatch`'s result, lent** (a `warnKind`: its reply is in `dispatchAnswer`, or for a
revocation in `opAnsR`). -/
theorem warnLend_ans {T : List w64} {rs : RestM} (hW : warnLend.law (GF := GF) (hG := hG)) (E : AEnv GF) (rq : IRRModel)
    (log : mvcc.Log) (skip : Bool) (ar : Loc) (o : Outcome) (v : Result)
    (hk : warnKind (dispatchKind rq) = true) :
    ar ↦□ v ∗ opAnsR E rq T rs ar ∗ dispatchResult rq true log skip ar o ⊢
      warnLent v.Resp' iprop(opAnsR E rq T rs ar ∗ dispatchResult rq true log skip ar o) := by
  obtain ⟨hSz, hPut, hDel, hRange, hTxn, hCmp, -, hRev, hAE, hAD, hAS, hUA, hUD, hUC, hUG, hUR, hRA,
    hRG, hRR, hRD, -, hAl, -⟩ := hW
  by_cases hn : ar = null
  · subst hn
    simp only [dispatchResult, _root_.or_true, eq_self_iff_true, ↓reduceIte]
    iintro ⟨-, -, %Hn, -⟩
    exact absurd rfl Hn
  cases hd : dispatchKind rq <;> simp only [hd, warnKind, reduceCtorEq, Bool.false_eq_true] at hk <;>
    simp only [opAnsR, dispatchResult, dispatchAnswer, hd, reduceCtorEq, false_and, true_and,
      _root_.or_true, eq_self_iff_true, ↓reduceIte, ne_eq, hn, not_false_eq_true]
  case clusterVersionSet | clusterMemberAttrSet | downgradeInfoSet | downgradeVersionTest | leasePrimary =>
    refine warnLent_persA _ _ _ ?_
    iintro ⟨#Har, -, -, %v', #Hv', %Hans, -⟩
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ Har Hv'
    subst e
    rw [Hans.1]
    iapply warnRespOk_nil
  case authEnable => pers_arm (warnRespOk_admin hSz _ hAE etcdserverpb.AuthEnableResponse.ty rfl _ _)
  case authDisable => pers_arm (warnRespOk_admin hSz _ hAD etcdserverpb.AuthDisableResponse.ty rfl _ _)
  case authStatus => pers_arm (warnRespOk_admin hSz _ hAS etcdserverpb.AuthStatusResponse.ty rfl _ _)
  case authUserAdd => pers_arm (warnRespOk_admin hSz _ hUA etcdserverpb.AuthUserAddResponse.ty rfl _ _)
  case authUserDelete => pers_arm (warnRespOk_admin hSz _ hUD etcdserverpb.AuthUserDeleteResponse.ty rfl _ _)
  case authUserChangePassword => pers_arm (warnRespOk_admin hSz _ hUC etcdserverpb.AuthUserChangePasswordResponse.ty rfl _ _)
  case authUserGrantRole => pers_arm (warnRespOk_admin hSz _ hUG etcdserverpb.AuthUserGrantRoleResponse.ty rfl _ _)
  case authUserRevokeRole => pers_arm (warnRespOk_admin hSz _ hUR etcdserverpb.AuthUserRevokeRoleResponse.ty rfl _ _)
  case authRoleAdd => pers_arm (warnRespOk_admin hSz _ hRA etcdserverpb.AuthRoleAddResponse.ty rfl _ _)
  case authRoleGrantPermission => pers_arm (warnRespOk_admin hSz _ hRG etcdserverpb.AuthRoleGrantPermissionResponse.ty rfl _ _)
  case authRoleRevokePermission => pers_arm (warnRespOk_admin hSz _ hRR etcdserverpb.AuthRoleRevokePermissionResponse.ty rfl _ _)
  case authRoleDelete => pers_arm (warnRespOk_admin hSz _ hRD etcdserverpb.AuthRoleDeleteResponse.ty rfl _ _)
  case put =>
    cases o with
    | rejected k =>
      simp only [putAnswerIs, putOutcomeIs]
      refine warnLent_persA _ _ _ ?_
      iintro ⟨#Har, -, -, %v', #Hv', ⟨%op, %r, %hpr, %hrn, -⟩, -⟩
      ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ Har Hv'
      subst e
      rw [hpr.2]
      iapply warnRespOk_null _ _ _ hrn
    | applied l ns =>
      simp only [putAnswerIs, putOutcomeIs, appliedHdr]
      iintro ⟨#Har, Hrv, %Hn, %v', #Hv', ⟨%op, %r, %hpr, ⟨#Hpr, Hns⟩, ⟨Hown, %Hlog⟩, #Hrt⟩, HeI⟩
      ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ Har Hv'
      subst e
      icases txn.putRespRt_lent r _ _ $$ [$Hpr $Hrt $Hown] with ⟨%c, Hl, Hback⟩
      iexists _
      isplitl [Hl]
      · iexact Hl
      isplitl []
      · rw [hpr.2]; iapply warnRespOk_sized _ _ _ (txn.sizeOk_putRespLent hPut r _ _ c)
      iintro Hl
      ihave Hown := Hback $$ Hl
      iframe Hrv
      isplitr
      · ipureintro; exact Hn
      iexists v
      iframe Har HeI
      iexists op, r
      isplitr
      · ipureintro; exact hpr
      iframe Hpr Hns Hown Hrt
      ipureintro; exact Hlog
  case deleteRange =>
    cases o with
    | rejected k =>
      simp only [deleteAnswerIs, deleteOutcomeIs]
      refine warnLent_persA _ _ _ ?_
      iintro ⟨#Har, -, -, %v', #Hv', ⟨%op, %r, %hpr, %hrn, -⟩, -⟩
      ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ Har Hv'
      subst e
      rw [hpr.2]
      iapply warnRespOk_null _ _ _ hrn
    | applied l ns =>
      simp only [deleteAnswerIs, deleteOutcomeIs, appliedHdr]
      iintro ⟨#Har, Hrv, %Hn, %v', #Hv', ⟨%op, %r, %hpr, ⟨#Hpr, Hns⟩, ⟨Hown, %Hlog⟩, #Hrt⟩, HeI⟩
      ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ Har Hv'
      subst e
      icases txn.delRangeRespRt_lent r _ _ _ $$ [$Hpr $Hrt $Hown] with ⟨%c, Hl, Hback⟩
      iexists _
      isplitl [Hl]
      · iexact Hl
      isplitl []
      · rw [hpr.2]; iapply warnRespOk_sized _ _ _ (txn.sizeOk_delRangeRespLent hDel r _ _ c)
      iintro Hl
      ihave Hown := Hback $$ Hl
      iframe Hrv
      isplitr
      · ipureintro; exact Hn
      iexists v
      iframe Har HeI
      iexists op, r
      isplitr
      · ipureintro; exact hpr
      iframe Hpr Hns Hown Hrt
      ipureintro; exact Hlog
  case txn =>
    cases o with
    | rejected k =>
      simp only [txnAnswerIs, txnOutcomeIs]
      refine warnLent_persA _ _ _ ?_
      iintro ⟨#Har, -, -, %v', #Hv', ⟨%t, %r, %hpr, %hrn, -⟩, -⟩
      ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ Har Hv'
      subst e
      rw [hpr.2]
      iapply warnRespOk_null _ _ _ hrn
    | applied l ns =>
      simp only [txnAnswerIs, txnOutcomeIs, appliedHdr]
      iintro ⟨#Har, Hrv, %Hn, %v', #Hv', ⟨%t, %r, %hpr, ⟨#Hpr, Hns⟩, ⟨Hown, %Hlog⟩, #Hrt⟩, HeI⟩
      ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ Har Hv'
      subst e
      icases txn.txnRespRt_lent _ _ _ r _ _ _ _ $$ [$Hpr $Hrt $Hown] with ⟨%c, Hl, Hback⟩
      iexists _
      isplitl [Hl]
      · iexact Hl
      isplitl []
      · rw [hpr.2]; iapply warnRespOk_sized _ _ _ (txn.sizeOk_txnRespLent hTxn r _ _ c)
      iintro Hl
      ihave Hown := Hback $$ Hl
      iframe Hrv
      isplitr
      · ipureintro; exact Hn
      iexists v
      iframe Har HeI
      iexists t, r
      isplitr
      · ipureintro; exact hpr
      iframe Hpr Hns Hown Hrt
      ipureintro; exact Hlog
  case range =>
    cases o with
    | rejected k =>
      simp only [rangeOutcomeIs]
      refine warnLent_persA _ _ _ ?_
      iintro ⟨#Har, -, -, %v', #Hv', ⟨%op, %r, %hpr, %hrn, -⟩, -⟩
      ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ Har Hv'
      subst e
      rw [hpr.2]
      iapply warnRespOk_null _ _ _ hrn
    | applied l ns =>
      simp only [rangeOutcomeIs]
      iintro ⟨#Har, Hrv, %Hn, %v', #Hv', ⟨%op, %r, %hpr, ⟨%crev, #Hrr, %Hcr⟩, #Hfz⟩, HeI⟩
      ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ Har Hv'
      subst e
      ihave ⟨%P, HP, #Hd⟩ : iprop(∃ P : IProp GF, P ∗ □ warnRespOk v.Resp' P) $$ []
      · rw [hpr.2]
        ihave #Hrr' := Hrr
        iunfold txn.rangeResult at Hrr'
        icases Hrr' with (⟨%h1, -⟩ | ⟨%h1, -⟩ | ⟨%h1, %kvs, %more, #Hri, -⟩ | ⟨%h1, -⟩)
        · iexists iprop(True)
          isplitl []
          · itrivial
          iapply warnRespOk_null _ _ _ h1.2
        · iexists iprop(True)
          isplitl []
          · itrivial
          iapply warnRespOk_null _ _ _ h1.2.2.2.1
        · ihave #Hfz' : iprop(txn.rangeRespFz r GoInterface.nil) $$ []
          · rw [← h1.2.1]; iexact Hfz
          icases txn.rangeRespFz_lent r _ _ _ _ $$ [$Hri $Hfz'] with ⟨%c, Hl⟩
          iexists _
          iframe Hl
          iapply warnRespOk_sized _ _ _ (txn.sizeOk_rangeRespLent hRange r _ _ c)
        · iexists iprop(True)
          isplitl []
          · itrivial
          iapply warnRespOk_null _ _ _ h1.2.2
      iexists P
      iframe HP
      isplitl []
      · iexact Hd
      iintro -
      iframe Hrv
      isplitr
      · ipureintro; exact Hn
      iexists v
      iframe Har HeI
      iexists op, r
      isplitr
      · ipureintro; exact hpr
      iframe Hfz
      iexists crev
      iframe Hrr
      ipureintro; exact Hcr
  case alarm =>
    -- (#98 Alarm GET; #89 piece E) the owned reply (`opAnsR`'s), lent whole
    iintro ⟨#Har, ⟨%v1, %am, %S, %r, #Hv1, %hr, Hresp⟩, %Hn, %v', #Hv', %Hans, HeI⟩
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ Har Hv'
    subst e
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ Har Hv1
    subst e
    iunfold alarmReplyIs at Hresp
    icases Hresp with ⟨%ms, %hms, Hresp⟩
    iexists (EtcdPb.alarmRespOwnC r ⟨none, ms, []⟩)
    isplitl [Hresp]
    · iexact Hresp
    isplitl []
    · rw [hr.2.2.2.1]; iapply warnRespOk_sized _ _ _ (txn.sizeOk_alarmRespOwn hAl r _)
    iintro Hresp
    isplitl [Hresp]
    · iexists v, am, S, r
      iframe Har
      isplitr
      · ipureintro; exact hr
      iunfold alarmReplyIs
      iexists ms
      iframe Hresp
      ipureintro; exact hms
    isplitr
    · ipureintro; exact Hn
    iexists v
    iframe Har HeI
    ipureintro; exact Hans
  case compaction =>
    iintro ⟨#Har, Hrv, %Hn, %v', #Hv', ⟨%rp, %hr, Hc⟩, HeI⟩
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ Har Hv'
    subst e
    icases Hc with (⟨%he, Hok⟩ | ⟨%h1, Herr⟩)
    · icases apply.cmpRespOk_lent rp $$ Hok with ⟨%c, Hl, Hback⟩
      iexists _
      isplitl [Hl]
      · iexact Hl
      isplitl []
      · rw [hr]; iapply warnRespOk_sized _ _ _ (txn.sizeOk_compactRespLent hCmp rp _ _ c)
      iintro Hl
      ihave Hok := Hback $$ Hl
      iframe Hrv
      isplitr
      · ipureintro; exact Hn
      iexists v
      iframe Har HeI
      iexists rp
      isplitr
      · ipureintro; exact hr
      ileft
      iframe Hok
      ipureintro; exact he
    · iexists iprop(True)
      isplitl []
      · itrivial
      isplitl []
      · rw [hr]; iapply warnRespOk_null _ _ _ h1.1
      iintro -
      iframe Hrv
      isplitr
      · ipureintro; exact Hn
      iexists v
      iframe Har HeI
      iexists rp
      isplitr
      · ipureintro; exact hr
      iright
      iframe Herr
      ipureintro; exact h1
  case leaseRevoke =>
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (leaseRevoke_some_of rq hd)
    simp only [revokeAnswer, hx]
    iintro ⟨#Har, ⟨%v2, #Hv2, Hra⟩, %Hn, %v', #Hv', Hans, HeI⟩
    ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ Har Hv2
    ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ Har Hv'
    subst e1 e2
    icases Hra with (⟨%r, %hr, Hra⟩ | ⟨%hcl, #Hnp⟩)
    rotate_left
    · -- (lease timing S5 stage B) skipped by the claim check: no response, nothing lent
      iexists iprop(True)
      isplitl []
      · itrivial
      isplitl []
      · rw [hcl.2]; iapply warnRespOk_nil
      iintro -
      isplitr
      · iexists v
        iframe Har
        iright
        iframe Hnp
        ipureintro; exact hcl
      isplitr
      · ipureintro; exact Hn
      iexists v
      iframe Har Hans HeI
    icases Hra with (⟨%he, Hok⟩ | ⟨%he, (%hrn | Hok)⟩)
    · icases apply.revokeRespIs_lent E r $$ Hok with ⟨%c, Hl, Hback⟩
      iexists _
      isplitl [Hl]
      · iexact Hl
      isplitl []
      · rw [hr]; iapply warnRespOk_sized _ _ _ (txn.sizeOk_leaseRevokeRespLent hRev r _ _ c)
      iintro Hl
      ihave Hok := Hback $$ Hl
      isplitl [Hok]
      · iexists v
        iframe Har
        ileft; iexists r
        isplitr
        · ipureintro; exact hr
        ileft
        iframe Hok
        ipureintro; exact he
      isplitr
      · ipureintro; exact Hn
      iexists v
      iframe Har Hans HeI
    · iexists iprop(True)
      isplitl []
      · itrivial
      isplitl []
      · rw [hr]; iapply warnRespOk_null _ _ _ hrn
      iintro -
      isplitr
      · iexists v
        iframe Har
        ileft; iexists r
        isplitr
        · ipureintro; exact hr
        iright
        isplitr
        · ipureintro; exact he
        ileft; ipureintro; exact hrn
      isplitr
      · ipureintro; exact Hn
      iexists v
      iframe Har Hans HeI
    · icases apply.revokeRespIs_lent E r $$ Hok with ⟨%c, Hl, Hback⟩
      iexists _
      isplitl [Hl]
      · iexact Hl
      isplitl []
      · rw [hr]; iapply warnRespOk_sized _ _ _ (txn.sizeOk_leaseRevokeRespLent hRev r _ _ c)
      iintro Hl
      ihave Hok := Hback $$ Hl
      isplitl [Hok]
      · iexists v
        iframe Har
        ileft; iexists r
        isplitr
        · ipureintro; exact hr
        iright
        isplitr
        · ipureintro; exact he
        iright
        iexact Hok
      isplitr
      · ipureintro; exact Hn
      iexists v
      iframe Har Hans HeI


/-- **A dispatched grant's reply, lent** (`grantRes`: the answer `grantAnswer`, with or without error). -/
theorem warnLend_grant (hW : warnLend.law (GF := GF) (hG := hG)) (E : AEnv GF) (rq : IRRModel)
    (o : Outcome) (ar : Loc) (v : Result) (hk : dispatchKind rq = .leaseGrant) :
    ar ↦□ v ∗ grantRes E rq o ar ⊢ warnLent v.Resp' (grantRes E rq o ar) := by
  obtain ⟨-, -, -, -, -, -, hGr, -⟩ := hW
  by_cases hn : ar = null
  · subst hn
    iintro ⟨#Har, -⟩
    ihave %h := typedPointsto_not_null _ _ _ $$ Har
    exact absurd rfl h
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp (leaseGrant_some_of rq hk)
  simp only [grantRes, grantAnswer, hk, hg, eq_self_iff_true, true_and, ne_eq, hn, not_false_eq_true,
    ↓reduceIte]
  iintro ⟨#Har, %v', #Hv', ⟨%r, %hr, Hga⟩, Hle, %Hap⟩
  ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ Har Hv'
  subst e
  icases Hga with (⟨%he, Hok, Hlive⟩ | ⟨%he, Herr⟩)
  · icases apply.grantRespIs_lent E r g $$ Hok with ⟨%c, Hl, Hback⟩
    iexists _
    isplitl [Hl]
    · iexact Hl
    isplitl []
    · rw [hr]; iapply warnRespOk_sized _ _ _ (txn.sizeOk_leaseGrantRespLent hGr r _ _ c)
    iintro Hl
    ihave Hok := Hback $$ Hl
    iexists v
    iframe Har Hle
    isplitl [Hok Hlive]
    · iexists r
      isplitr
      · ipureintro; exact hr
      ileft
      iframe Hok Hlive
      ipureintro; exact he
    ipureintro; exact Hap
  · by_cases hr0 : r = null
    · iexists iprop(True)
      isplitl []
      · itrivial
      isplitl []
      · rw [hr]; iapply warnRespOk_null _ _ _ hr0
      iintro -
      iexists v
      iframe Har Hle
      isplitl [Herr]
      · iexists r
        isplitr
        · ipureintro; exact hr
        iright
        iframe Herr
        ipureintro; exact he
      ipureintro; exact Hap
    · icases apply.grantErrRespIs_lent E r hr0 $$ Herr with ⟨%c, Hl, Hback⟩
      iexists _
      isplitl [Hl]
      · iexact Hl
      isplitl []
      · rw [hr]; iapply warnRespOk_sized _ _ _ (txn.sizeOk_leaseGrantRespLent hGr r _ _ c)
      iintro Hl
      ihave Herr := Hback $$ Hl
      iexists v
      iframe Har Hle
      isplitl [Herr]
      · iexists r
        isplitr
        · ipureintro; exact hr
        iright
        iframe Herr
        ipureintro; exact he
      ipureintro; exact Hap

/-- **`uberApplier.dispatch`'s result, lent** (a request `rqOk` admits). -/
theorem warnLend_uber {T : List w64} {rs : RestM} (hW : warnLend.law (GF := GF) (hG := hG)) (E : AEnv GF) (rq : IRRModel)
    (log : mvcc.Log) (skip : Bool) (ar : Loc) (o : Outcome) (v : Result) (lm : lease.Mode)
    (hok : rqOk lm log rq) (hn : dispatchKind rq ≠ .none) :
    ar ↦□ v ∗ grantRes E rq o ar ∗ opAnsR E rq T rs ar ∗ dispatchResult rq true log skip ar o ⊢
      warnLent v.Resp' iprop(grantRes E rq o ar ∗ opAnsR E rq T rs ar ∗
        dispatchResult rq true log skip ar o) := by
  by_cases hg : dispatchKind rq = .leaseGrant
  · iintro ⟨#Har, Hg, Hrv, Hdr⟩
    icases warnLend_grant hW E rq o ar v hg $$ [$Har $Hg] with ⟨%P, HP, #Hd, Hb⟩
    iexists P
    iframe HP Hd
    iintro HP
    ihave Hg := Hb $$ HP
    iframe
  · iintro ⟨#Har, Hg, Hrv, Hdr⟩
    icases warnLend_ans hW E rq log skip ar o v (warnKind_of_rqOk lm log rq hok hn hg)
      $$ [$Har $Hrv $Hdr] with ⟨%P, HP, #Hd, Hb⟩
    iexists P
    iframe HP Hd
    iintro HP
    ihave ⟨Hrv, Hdr⟩ := Hb $$ HP
    iframe

/-- **An `Authenticate`'s reply** (`authnOut`: nil with the error, or frozen). -/
theorem warnRespOk_authnOut (hW : warnLend.law (GF := GF) (hG := hG)) (γa : auth.AuthNames)
    (n : GoString) (resp : Loc) (err : GoInterface) :
    authnOut (GF := GF) γa n resp err ⊢ authnOut γa n resp err ∗
      □ warnRespOk (interface.mkOk (go.GoType.PointerType etcdserverpb.AuthenticateResponse.ty) #resp)
        iprop(True) := by
  obtain ⟨hSz, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hAu, -⟩ := hW
  have hro := warnRespOk_roC hSz pbAuthenticateRespC hAu etcdserverpb.AuthenticateResponse.ty rfl resp
  simp only [pbAuthenticateRespC_roC] at hro
  unfold authnOut
  iintro (⟨%h, He⟩ | ⟨%h, %c, #Hro, %Huf, Htok, %Htip⟩)
  · ihave #Hd := warnRespOk_null etcdserverpb.AuthenticateResponse.ty resp iprop(True) h.2
    iframe Hd
    ileft
    iframe He
    ipureintro; exact h
  · ihave #Hd := hro c $$ Hro
    iframe Hd
    iright
    isplitr
    · ipureintro; exact h
    iexists c
    iframe Hro Htok
    ipureintro; exact ⟨Huf, Htip⟩

end lemmas

end apply

end EtcdGrove
end Perennial

/-
The apply package's lemmas for the wrapper layers' methods (`quota.go`): an answer whose error
is `nil` is that of an applied request without the quota's `ErrNoSpace` (every rejection's
error, and the applied `noSpace`'s, is not nil). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Chain
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Packaging

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace apply

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- A global error variable's value is not nil. -/
theorem errVarIs_nil (g : GoString) :
    txn.errVarIs (GF := GF) g GoInterface.nil ⊢ iprop(False) := by
  iunfold txn.errVarIs
  iintro ⟨%e, -, %He⟩
  cases He

/-- A put's answer with a `nil` error: applied, without the quota's `ErrNoSpace`. -/
theorem putOutcomeIs_nil (log : mvcc.Log) (o : OpFull) (resp : Loc) (oc : Outcome) :
    putOutcomeIs (GF := GF) log o resp GoInterface.nil oc ⊢
      ⌜∃ log', oc = .applied log' false⌝ := by
  rcases oc with k | ⟨log', ns⟩
  · cases k <;> simp only [putOutcomeIs, rejErrIs]
    · iintro ⟨-, H⟩; iexfalso; iapply errVarIs_nil $$ H
    · iintro ⟨-, H⟩; iexfalso; iapply errVarIs_nil $$ H
    · iintro ⟨-, %H, -⟩; exact absurd rfl H
    · iintro ⟨-, (H | H)⟩ <;> iexfalso <;> iapply errVarIs_nil $$ H
    · iintro ⟨-, H⟩; iexfalso; iapply errVarIs_nil $$ H
  · cases ns <;> simp only [putOutcomeIs, noSpaceErrIs, Bool.false_eq_true, ↓reduceIte]
    · iintro -; ipureintro; exact ⟨log', rfl⟩
    · iintro ⟨-, H⟩; iexfalso; iapply errVarIs_nil $$ H

/-- A delete's answer with a `nil` error: applied, without the quota's `ErrNoSpace`. -/
theorem deleteOutcomeIs_nil (log : mvcc.Log) (o : OpFull) (resp : Loc) (oc : Outcome) :
    deleteOutcomeIs (GF := GF) log o resp GoInterface.nil oc ⊢
      ⌜∃ log', oc = .applied log' false⌝ := by
  rcases oc with k | ⟨log', ns⟩
  · cases k <;> simp only [deleteOutcomeIs, rejErrIs]
    · iintro ⟨-, H⟩; iexfalso; iapply errVarIs_nil $$ H
    · iintro ⟨-, H⟩; iexfalso; iapply errVarIs_nil $$ H
    · iintro ⟨-, %H, -⟩; exact absurd rfl H
    · iintro ⟨-, H⟩; iexfalso; iexact H
    · iintro ⟨-, H⟩; iexfalso; iapply errVarIs_nil $$ H
  · cases ns <;> simp only [deleteOutcomeIs, noSpaceErrIs, Bool.false_eq_true, ↓reduceIte]
    · iintro -; ipureintro; exact ⟨log', rfl⟩
    · iintro ⟨-, H⟩; iexfalso; iapply errVarIs_nil $$ H

/-- `deleteOutcomeIs_nil` of the answer with its header. -/
theorem deleteAnswerIs_nil (log : mvcc.Log) (o : OpFull) (resp : Loc) (oc : Outcome) :
    deleteAnswerIs (GF := GF) log o resp GoInterface.nil oc ⊢
      ⌜∃ log', oc = .applied log' false⌝ := by
  rcases oc with k | ⟨log', ns⟩ <;> simp only [deleteAnswerIs]
  · iapply deleteOutcomeIs_nil
  · iintro ⟨H, -⟩
    iapply deleteOutcomeIs_nil $$ H

/-- `putOutcomeIs_nil` of the answer with its header. -/
theorem putAnswerIs_nil (log : mvcc.Log) (o : OpFull) (resp : Loc) (oc : Outcome) :
    putAnswerIs (GF := GF) log o resp GoInterface.nil oc ⊢
      ⌜∃ log', oc = .applied log' false⌝ := by
  rcases oc with k | ⟨log', ns⟩ <;> simp only [putAnswerIs]
  · iapply putOutcomeIs_nil
  · iintro ⟨H, -⟩
    iapply putOutcomeIs_nil $$ H

/-- A transaction's answer with a `nil` error: applied, without the quota's `ErrNoSpace`. -/
theorem txnOutcomeIs_nil (log : mvcc.Log) (t : TxnModel) (skip : Bool) (resp : Loc)
    (oc : Outcome) :
    txnOutcomeIs (GF := GF) log t skip resp GoInterface.nil oc ⊢
      ⌜∃ log', oc = .applied log' false⌝ := by
  rcases oc with k | ⟨log', ns⟩
  · cases k <;> simp only [txnOutcomeIs, rejErrIs]
    · iintro ⟨-, H⟩; iexfalso; iapply errVarIs_nil $$ H
    · iintro ⟨-, H⟩; iexfalso; iapply errVarIs_nil $$ H
    · iintro ⟨-, %H, -⟩; exact absurd rfl H
    · iunfold txn.checkErrIsAt
      iunfold txn.checkErrIs
      iintro ⟨-, ⟨(H | H | ⟨%e, -, %He⟩ | ⟨%e, -, %He⟩), -⟩⟩
      · iexfalso; iapply errVarIs_nil $$ H
      · iexfalso; iapply errVarIs_nil $$ H
      · cases He
      · cases He
    · iintro ⟨-, H⟩; iexfalso; iapply errVarIs_nil $$ H
  · cases ns <;> simp only [txnOutcomeIs, noSpaceErrIs, Bool.false_eq_true, ↓reduceIte]
    · iintro -; ipureintro; exact ⟨log', rfl⟩
    · iintro ⟨-, H⟩; iexfalso; iapply errVarIs_nil $$ H

/-- `txnOutcomeIs_nil` of the answer with its header. -/
theorem txnAnswerIs_nil (log : mvcc.Log) (t : TxnModel) (skip : Bool) (resp : Loc)
    (oc : Outcome) :
    txnAnswerIs (GF := GF) log t skip resp GoInterface.nil oc ⊢
      ⌜∃ log', oc = .applied log' false⌝ := by
  rcases oc with k | ⟨log', ns⟩ <;> simp only [txnAnswerIs]
  · iapply txnOutcomeIs_nil
  · iintro ⟨H, -⟩
    iapply txnOutcomeIs_nil $$ H

/-! ## The quota layer's `ErrNoSpace` on an applied write (#89 piece F, 2026-12-24) -/

/-- What a layer's run says of an applied outcome does not depend on its `ErrNoSpace`. -/
theorem chainClass_applied (M : auth.AuthMode) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (c : Chain)
    (rq : IRRModel) (l : mvcc.Log) (b b' : Bool) :
    chainClass (GF := GF) M info c rq (.applied l b) ⊢ chainClass M info c rq (.applied l b') := by
  induction c with
  | backend => simp only [chainClass]; iintro H; iexact H
  | auth on c ih =>
    simp only [chainClass]; iintro H %_
    ihave H := H $$ %(by nofun)
    iexact H
  | quota c ih => simp only [chainClass]; exact ih
  | capped c ih =>
    simp only [chainClass]; iintro H %_
    ihave H := H $$ %(by nofun)
    iapply ih $$ H
  | corrupt c ih =>
    simp only [chainClass]; iintro H %_
    ihave H := H $$ %(by nofun)
    iapply ih $$ H

/-- `chainClass_applied` of the lease class. -/
theorem chainLeaseClass_applied (M : auth.AuthMode) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (I : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64) (c : Chain)
    (rq : IRRModel) (l : mvcc.Log) (b b' : Bool) :
    chainLeaseClass (GF := GF) M info I c rq (.applied l b) ⊢ chainLeaseClass M info I c rq (.applied l b') := by
  induction c with
  | backend => simp only [chainLeaseClass]; iintro H; iexact H
  | auth on c ih =>
    simp only [chainLeaseClass]; iintro H %_
    ihave H := H $$ %(by nofun)
    iexact H
  | quota c ih => simp only [chainLeaseClass]; exact ih
  | capped c ih =>
    simp only [chainLeaseClass]; iintro H %_
    ihave H := H $$ %(by nofun)
    iapply ih $$ H
  | corrupt c ih =>
    simp only [chainLeaseClass]; iintro H %_
    ihave H := H $$ %(by nofun)
    iapply ih $$ H

/-- A put applied without error, answered `ErrNoSpace` (`quota.go`). -/
theorem putAnswerIs_noSpace (log : mvcc.Log) (o : OpFull) (resp : Loc) (err0 : GoInterface) (e : GoInterfaceOk)
    (l : mvcc.Log) :
    globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoSpace ↦□ GoInterface.ok e ⊢
    putAnswerIs (GF := GF) log o resp err0 (.applied l false) -∗
    putAnswerIs log o resp (GoInterface.ok e) (.applied l true) := by
  simp only [putAnswerIs, putOutcomeIs, noSpaceErrIs, Bool.false_eq_true, ↓reduceIte]
  iintro #He ⟨⟨H, -⟩, H2⟩
  iframe H H2
  iunfold txn.errVarIs
  iexists e; iframe He; ipureintro; rfl

/-- A transaction applied without error, answered `ErrNoSpace` (`quota.go`). -/
theorem txnAnswerIs_noSpace (log : mvcc.Log) (t : TxnModel) (skip : Bool) (resp : Loc) (err0 : GoInterface)
    (e : GoInterfaceOk) (l : mvcc.Log) :
    globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoSpace ↦□ GoInterface.ok e ⊢
    txnAnswerIs (GF := GF) log t skip resp err0 (.applied l false) -∗
    txnAnswerIs log t skip resp (GoInterface.ok e) (.applied l true) := by
  simp only [txnAnswerIs, txnOutcomeIs, noSpaceErrIs, Bool.false_eq_true, ↓reduceIte]
  iintro #He ⟨⟨H, -⟩, H2⟩
  iframe H H2
  iunfold txn.errVarIs
  iexists e; iframe He; ipureintro; rfl

/-- **A grant's post through the quota layer, its answer unchanged.** -/
theorem grantPost_quota (E : AEnv GF) (c : Chain) (p : Loc) (inner : GoInterface) (rq : IRRModel) (g : LeaseGrantModel)
    (log : mvcc.Log) (T : List w64) (rs : RestM) (U : List w64) (cl : w64) (Pre Post : IProp GF) (resp : Loc)
    (err : GoInterface) (o : Outcome) :
    structFieldRef quotaApplierV3 go!"applierV3" p ↦□ inner ⊢
    grantPost E c inner rq g log T rs U cl Pre Post resp err o -∗
    grantPost E (.quota c) (interface.mkOk (go.GoType.PointerType quotaApplierV3.ty) #p) rq g log T rs U cl Pre Post
      resp err o := by
  iintro #Hf Hpost
  iunfold grantPost at Hpost
  icases Hpost with ⟨Hpm, #HeI, HlE, %Hst, Hlt, HRO, HU, Hans, HLE⟩
  iunfold mPostW at Hpm
  icases Hpm with ⟨Hpm, Hrt⟩
  iunfold mPost at Hpm
  icases Hpm with ⟨Hkv, Hres, HPP⟩
  ihave Hres := chainResAny_quota_in c p inner $$ Hf Hres
  iunfold grantPost
  iframe HeI HlE Hlt HRO HU Hans HLE
  isplitl [Hkv Hres HPP Hrt]
  · iunfold mPostW
    iframe Hrt
    iunfold mPost
    iframe
  ipureintro; exact ⟨Or.inl Hst.1, Hst.2⟩

/-- **A grant applied without error and answered `ErrNoSpace`** (`quota.go:63`): the lease is granted. -/
theorem grantPost_quota_noSpace (E : AEnv GF) (c : Chain) (p : Loc) (inner : GoInterface) (rq : IRRModel)
    (g : LeaseGrantModel) (log : mvcc.Log) (T : List w64) (rs : RestM) (U : List w64) (cl : w64) (Pre Post : IProp GF)
    (resp : Loc) (err : GoInterface) (o : Outcome) (hq : quotaMay rq = true)
    (hne : err ≠ GoInterface.nil) :
    structFieldRef quotaApplierV3 go!"applierV3" p ↦□ inner ⊢ applyErrIs err -∗
    grantPost E c inner rq g log T rs U cl Pre Post resp GoInterface.nil o -∗
    ∃ o' : Outcome, grantPost E (.quota c) (interface.mkOk (go.GoType.PointerType quotaApplierV3.ty) #p) rq g log T rs U
      cl Pre Post resp err o' := by
  iintro #Hf #HeI Hpost
  iunfold grantPost at Hpost
  icases Hpost with ⟨Hpm, -, HlE, %Hst, Hlt, HRO, HU, Hans, HLE⟩
  obtain ⟨Hs, H1, H2⟩ := Hst
  obtain ⟨l, rfl⟩ := H1.2 rfl
  iunfold mPostW at Hpm
  icases Hpm with ⟨Hpm, Hrt⟩
  iunfold mPost at Hpm
  icases Hpm with ⟨Hkv, Hres, HPP⟩
  ihave Hres := chainResAny_quota_in c p inner $$ Hf Hres
  iexists (.applied l true)
  iunfold grantPost
  iframe HeI HLE
  isplitl [Hkv Hres HPP Hrt]
  · iunfold mPostW
    iframe Hrt
    iunfold mPost
    iframe Hkv Hres
    icases HPP with (HP | ⟨-, %h⟩)
    · ileft; iexact HP
    · obtain ⟨_, h⟩ := h; cases h
  isplitl [HlE]
  · iapply grantSide_noSpace $$ HlE
  isplitr
  · ipureintro
    refine ⟨Or.inr ⟨hq, l, Hs, rfl⟩, ⟨fun h => (by obtain ⟨_, h⟩ := h; cases h), fun h => absurd h hne⟩, ?_⟩
    exact ⟨fun _ => H2.1 ⟨l, false, rfl⟩, fun _ => ⟨l, true, rfl⟩⟩
  have hI : ∀ L, grantIds rq true (.applied l true) L = grantIds rq true (.applied l false) L := by
    intro L; unfold grantIds; cases rq.leaseGrant <;> rfl
  have hR : ∀ t r, grantRest t rq true (.applied l true) r = grantRest t rq true (.applied l false) r := by
    intro t r; unfold grantRest; cases rq.leaseGrant <;> rfl
  rw [hI, hI]
  iframe Hlt HU
  isplitl [HRO]
  · icases HRO with ⟨%t, %Ht, HRO⟩
    iexists t
    rw [hR]
    iframe HRO
    ipureintro
    exact ⟨Ht.1, fun h1 h2 _ => Ht.2 h1 h2 ⟨l, false, rfl⟩⟩
  iunfold grantAnswer at Hans
  iunfold grantAnswer
  cases rq.leaseGrant with
  | none => itrivial
  | some g' =>
    simp only
    icases Hans with ⟨%r, %hr, (⟨-, Hr, -⟩ | ⟨%h, -⟩)⟩
    · iexists r
      isplitr
      · ipureintro; exact hr
      iright
      isplitr
      · ipureintro; exact hne
      iunfold grantRespIs at Hr
      icases Hr with ⟨%hn, Hid, ⟨%t, Ht, -⟩, He, Hh, Hm⟩
      iunfold grantErrRespIs
      iright
      iframe Hm He
      isplitr
      · ipureintro; exact hn
      isplitl [Hid]
      · iexists _; iexact Hid
      isplitl [Ht]
      · iexists t; iexact Ht
      iright; iexact Hh
    · exact absurd rfl h

end lemmas

end apply
end EtcdGrove
end Perennial

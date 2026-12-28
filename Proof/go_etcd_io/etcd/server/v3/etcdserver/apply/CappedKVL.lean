/-
**The current applier's KV triples at the latest state, a `NOSPACE` alarm raised or not** (#89 piece E): the capped
applier over an inner applier with `applierKVL` has `applierKVLC true`'s clauses. Its own methods (`Put`, `Txn`:
`apply/capped.go:33-46`) by their triples (`capOutSpec`, which this module takes as hypotheses); `Range`, `DeleteRange` and
`LeaseRevoke` are the inner applier's, promoted. Without the alarm the clauses are `applierKVL`'s.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.DispatchKVL
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Packaging

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **`applierV3Capped.Put` at the capped chain**: `applierKVLC true`'s `Put` clause, for every principal. -/
abbrev apply.applierV3Capped.Put.capOutSpec : Prop :=
  ∀ (E : AEnv GF) (Ch : apply.KChan GF) (c ci : apply.Chain) (inner : GoInterface) (p r : Loc) (rq : IRRModel)
    (o : OpFull) (log F : mvcc.Log) (Pre Q Post : IProp GF)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (L : List auth.AuthState → IProp GF) (hs : List auth.AuthState),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ apply.cappedIs p inner ∗
      apply.putPreWC E Ch (.capped c) (interface.mkOk (go.GoType.PointerType applierV3Capped.ty) #p) info r rq o log
        Pre Q Post
        (apply.capOut true rq (apply.authOutLL E.authMode hs (auth.authInfoM info) ci rq log (apply.putPerms o)
          (mvcc.leaseItemsOf (mvcc.stateAfter log)) [o.leaseID]))
        (apply.capFree true rq ∧ ∃ oc, apply.authOutLL E.authMode hs (auth.authInfoM info) ci rq log (apply.putPerms o)
          (mvcc.leaseItemsOf (mvcc.stateAfter log)) [o.leaseID] oc ∧ oc ≠ .rejected .auth) ∗
      srvApi.kvLogLb E.γs F ∗ L hs ∗ apply.applyTok E }}
    (App (Val (p @!! go.GoType.PointerType applierV3Capped.ty @!! go!"Put")) (Val #r))
  {{ (resp trace : Loc) (err : GoInterface), RET (PairV (PairV #resp #trace) #err);
      apply.kvPostFL E (.capped c) (interface.mkOk (go.GoType.PointerType applierV3Capped.ty) #p) info rq log F
        (fun oc => iprop(apply.putAnswerIs log o resp err oc ∗
          apply.putRejWhy E.authMode hs (auth.authInfoM info) o err oc)) Pre Post
        (apply.capOut true rq (apply.authOutLL E.authMode hs (auth.authInfoM info) ci rq log (apply.putPerms o)
          (mvcc.leaseItemsOf (mvcc.stateAfter log)) [o.leaseID])) ∗
      L hs ∗ apply.traceRes trace ∗ apply.applyTok E }}

/-- **`applierV3Capped.Txn` at the capped chain**: `applierKVLC true`'s `Txn` clause, over the inner applier's. -/
abbrev apply.applierV3Capped.Txn.capOutSpec : Prop :=
  ∀ (E : AEnv GF) (Ch : apply.KChan GF) (c ci : apply.Chain) (inner : GoInterface) (p r : Loc) (skip : Bool)
    (rq : IRRModel) (t : TxnModel) (tw : txn.TxnModelW) (log F : mvcc.Log) (Pre Q Post : IProp GF)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (L : List auth.AuthState → IProp GF) (tracked : Bool)
    (hs : List auth.AuthState),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ apply.cappedIs p inner ∗
      apply.applierKVL E Ch c ci inner L tracked ∗ ⌜apply.rqTxnFits rq⌝ ∗
      apply.txnPreWC E Ch (.capped c) (interface.mkOk (go.GoType.PointerType applierV3Capped.ty) #p) info r rq t log
        Pre Q Post
        (apply.capOut true rq (apply.txnOutLL E.authMode hs (auth.authInfoM info) ci rq log tw
          (mvcc.leaseItemsOf (mvcc.stateAfter log))))
        (apply.capFree true rq ∧ ∃ oc, apply.txnOutLL E.authMode hs (auth.authInfoM info) ci rq log tw
          (mvcc.leaseItemsOf (mvcc.stateAfter log)) oc ∧ oc ≠ .rejected .auth) ∗
      txn.txnRequestIsW r tw ∗ ⌜rq.txnW = some tw⌝ ∗
      srvApi.kvLogLb E.γs F ∗ L hs ∗ apply.applyTok E }}
    (App (App (Val (p @!! go.GoType.PointerType applierV3Capped.ty @!! go!"Txn")) (Val #r)) (Val #skip))
  {{ (resp trace : Loc) (err : GoInterface), RET (PairV (PairV #resp #trace) #err);
      apply.kvPostFL E (.capped c) (interface.mkOk (go.GoType.PointerType applierV3Capped.ty) #p) info rq log F
        (apply.txnAnswerIs log t skip resp err) Pre Post
        (apply.capOut true rq (apply.txnOutLL E.authMode hs (auth.authInfoM info) ci rq log tw
          (mvcc.leaseItemsOf (mvcc.stateAfter log)))) ∗
      L hs ∗ apply.traceRes trace ∗ apply.applyTok E }}

end defs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- Without the alarm the clauses are `applierKVL`'s. -/
theorem apply.applierKVLC_false (E : apply.AEnv GF) (Ch : apply.KChan GF) (c ci : apply.Chain) (a : GoInterface)
    (L : List auth.AuthState → IProp GF) (tracked : Bool) :
    apply.applierKVL E Ch c ci a L tracked ⊢ apply.applierKVLC false E Ch c ci a L tracked := by
  have hW : ∀ (rq : apply.IRRModel) (P : Prop), (apply.capFree false rq ∧ P) = P := fun rq P => by
    simp [apply.capFree]
  iintro #H
  iunfold apply.applierKVL at H
  icases H with ⟨%ai, %Hai, #HP, #HD, #HR, #HT, #HV⟩
  iunfold apply.applierKVLC
  simp only [apply.capOut_false, hW, apply.putPreWC_base, apply.txnPreWC_base]
  iexists ai
  iframe # %Hai
  iintro !> %r %skip %rq %t %tw %log %F %Pre %Q %Post %info %hs
  iintro !> %Φ ⟨Hpre, -, Hr⟩ HΦ
  iapply HT $$ [Hpre Hr] HΦ
  iframe Hpre Hr

/-- **The revocation's precondition past the capped layer** (`LeaseRevoke` is promoted). -/
theorem apply.revokePreWAt_capped (tracked : Bool) (E : apply.AEnv GF) (Ch : apply.KChan GF) (c : apply.Chain)
    (p : Loc) (inner : GoInterface) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (r : Loc) (rq : IRRModel)
    (id : w64) (log : mvcc.Log) (T : List w64) (rs : apply.RestM) (Pre Q Post : IProp GF) (X : apply.Outcome → Prop) :
    structFieldRef applierV3Capped go!"applierV3" p ↦□ inner ⊢
      apply.revokePreWAt tracked E Ch (.capped c) (interface.mkOk (go.GoType.PointerType applierV3Capped.ty) #p)
        info r rq id log T rs Pre Q Post X -∗
      apply.revokePreWAt tracked E Ch c inner info r rq id log T rs Pre Q Post X := by
  iintro #Hf H
  iunfold apply.revokePreWAt at H
  icases H with ⟨%Hk, #Hcp, Hr, ⟨Hw, Hll, Hrd, Hres, %B, Hbk, Htok, Hh, Hti, Hc⟩, Hx, Hwt⟩
  have hk : apply.cappedRejects (dispatchKind rq) = false := by rw [Hk.2.1]; rfl
  have hq : apply.rqTxnFits rq → apply.cappedRejectsRq rq = false :=
    fun _ => apply.cappedRejectsRq_of_ne_txn hk (by rw [Hk.2.1]; decide)
  ihave #Hcp := apply.certPreW_capped E c rq log X hk hq $$ Hcp
  ihave Hres := apply.chainRes_capped_out c p inner info $$ Hf Hres
  iunfold apply.revokePreWAt
  iframe Hcp Hr Hw Hll Hrd Hres Hx Hwt
  isplitr
  · ipureintro; exact Hk
  iexists B
  iframe Hbk Htok Hh Hti
  cases tracked with
  | true => simp only [↓reduceIte]; iexact Hc
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hc with ⟨Hc, Hd⟩
    iframe Hd
    iapply apply.csContractK_capped Ch c rq log false [] (E.Pk B) E.f Pre Q Post hk hq
    iexact Hc

/-- **The capped applier over an applier with `applierKVL`**. -/
theorem apply.applierKVLC_capped (hPut : apply.applierV3Capped.Put.capOutSpec (GF := GF) (hG := hG))
    (hTxn : apply.applierV3Capped.Txn.capOutSpec (GF := GF) (hG := hG))
    (tracked : Bool) (E : apply.AEnv GF) (Ch : apply.KChan GF) (c ci : apply.Chain) (p : Loc) (inner : GoInterface)
    (L : List auth.AuthState → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.cappedIs p inner ∗ apply.applierKVL E Ch c ci inner L tracked ⊢
      apply.applierKVLC true E Ch (.capped c) ci
        (interface.mkOk (go.GoType.PointerType applierV3Capped.ty) #p) L tracked := by
  iintro ⟨#Hpkg, #Hc, #Hin⟩
  ihave #Hin' := Hin
  iunfold apply.applierKVL at Hin'
  icases Hin' with ⟨%bi, %Hbi, -, #HD, #HR, -, #HV⟩
  subst Hbi
  ihave #applierV3 := Hc
  iunfold apply.cappedIs at applierV3
  iunfold apply.applierKVLC
  iexists ⟨go.GoType.PointerType applierV3Capped.ty, #p⟩
  isplitr
  · ipureintro; rfl
  isplitr
  · iintro !> %r %rq %o %log %F %Pre %Q %Post %info %hs
    iintro !> %Φ ⟨Hpre, #HF, HL, Htt⟩ HΦ
    iapply (hPut E Ch c ci (.ok bi) p r rq o log F Pre Q Post info L hs) $$ [Hpre HL Htt] HΦ
    iframe # Hpre HL Htt
  isplitr
  · iintro !> %r %rq %o %log %F %Pre %Q %Post %info %hs
    iintro !> %Φ' ⟨Hpre, #HF, HL, Htt⟩ HΦ'
    rw [method_unfold (t := go.GoType.PointerType applierV3Capped.ty) (m := go!"DeleteRange")]
    wp_call
    wp_auto
    iunfold apply.deletePreW at Hpre
    icases Hpre with ⟨%Hk, #Hcp, #Hr, Hm, %Tw, %Hwt⟩
    have hk : apply.cappedRejects (dispatchKind rq) = false := by rw [Hk.2.1]; rfl
    have hq : apply.rqTxnFits rq → apply.cappedRejectsRq rq = false :=
      fun _ => apply.cappedRejectsRq_of_ne_txn hk (by rw [Hk.2.1]; decide)
    ihave #Hcp := apply.certPreW_capped E c rq log _ hk hq $$ Hcp
    icases apply.mPreK_split_chain _ _ _ _ _ _ _ _ _ _ $$ Hm with ⟨Hkv, Hres⟩
    ihave Hkv := apply.mPreRestK_capped _ _ _ _ _ _ _ _ hk hq $$ Hkv
    ihave Hres := apply.chainRes_capped_out c p (.ok bi) info $$ applierV3 Hres
    iapply HD $$ %r %rq %o %log %F %Pre %Q %Post %info %hs [Htt HL Hkv Hres]
    · iframe Htt HL HF
      iunfold apply.deletePreW
      iframe #
      isplitr
      · ipureintro; exact Hk
      isplitl
      · iapply apply.mPreK_of_rest
        iframe
      iexists Tw; ipureintro; exact Hwt
    inext
    iintro %resp %trace %err ⟨Hpost, HL, Htrc, Htt⟩
    iapply HΦ'
    iframe Htt HL
    isplitr [Htrc]
    rotate_left
    · iexact Htrc
    iunfold apply.kvPostFL at Hpost
    iunfold apply.kvPostFL
    icases Hpost with ⟨%oc, %Hst, HR, Hkv, Hres, HPP, #Hcls, #Hlc⟩
    ihave #Hcls := apply.chainClass_capped E.authMode info c rq oc $$ Hcls
    ihave #Hlc := apply.chainLeaseClass_capped E.authMode info _ c rq oc $$ Hlc
    iexists oc
    iframe HR Hkv HPP Hcls Hlc
    isplitr
    · ipureintro
      exact ⟨apply.chainStep_capped_inner c rq log oc hk hq Hst.1, Hst.2⟩
    iapply apply.chainRes_capped_in c p (.ok bi) info $$ applierV3 Hres
  isplitr
  · iintro !> %r %rq %o %log %info %hs
    iintro !> %Φ' ⟨Hpre, HL, Htt⟩ HΦ'
    rw [method_unfold (t := go.GoType.PointerType applierV3Capped.ty) (m := go!"Range")]
    wp_call
    wp_auto
    iunfold apply.rangePre at Hpre
    icases Hpre with ⟨%Hk, #Hr, Hkv, Hres⟩
    have hk : apply.cappedRejects (dispatchKind rq) = false := by rw [Hk.2.1]; rfl
    have hq : apply.rqTxnFits rq → apply.cappedRejectsRq rq = false :=
      fun _ => apply.cappedRejectsRq_of_ne_txn hk (by rw [Hk.2.1]; decide)
    ihave Hres := apply.chainRes_capped_out c p (.ok bi) info $$ applierV3 Hres
    iapply HR $$ %r %rq %o %log %info %hs [Htt HL Hkv Hres]
    · iframe Htt HL
      iunfold apply.rangePre
      iframe
      iframe #
      ipureintro; exact Hk
    inext
    iintro %resp %trace %err ⟨Hpost, HL, Htrc, Htt⟩
    iapply HΦ'
    iframe Htt HL
    isplitr [Htrc]
    rotate_left
    · iexact Htrc
    iunfold apply.rangePostL at Hpost
    iunfold apply.rangePostL
    icases Hpost with ⟨%oc, %Hst, HRo, Hkv, Hres, #Hcls⟩
    ihave #Hcls := apply.chainClass_capped E.authMode info c rq oc $$ Hcls
    iexists oc
    iframe HRo Hkv Hcls
    isplitr
    · ipureintro
      exact ⟨apply.chainStep_capped_inner c rq log oc hk hq Hst.1, Hst.2⟩
    iapply apply.chainRes_capped_in c p (.ok bi) info $$ applierV3 Hres
  isplitr
  · iintro !> %r %skip %rq %t %tw %log %F %Pre %Q %Post %info %hs
    iintro !> %Φ ⟨Hpre, %Hfit, #Hrw, %Htw, #HF, HL, Htt⟩ HΦ
    iapply (hTxn E Ch c ci (.ok bi) p r skip rq t tw log F Pre Q Post info L tracked hs) $$ [Hpre HL Htt] HΦ
    iframe # Hpre HL Htt
    isplitr
    · ipureintro; exact Hfit
    ipureintro; exact Htw
  · iintro !> %r %rq %id %log %T %rs %Pre %Q %Post %info %hs
    iintro !> %Φ' ⟨Hpre, HL, Htt⟩ HΦ'
    rw [method_unfold (t := go.GoType.PointerType applierV3Capped.ty) (m := go!"LeaseRevoke")]
    wp_call
    wp_auto
    ihave %hkk : ⌜dispatchKind rq = .leaseRevoke⌝ $$ [Hpre]
    · iunfold apply.revokePreWAt at Hpre
      icases Hpre with ⟨%Hk, -⟩
      ipureintro; exact Hk.2.1
    have hk : apply.cappedRejects (dispatchKind rq) = false := by rw [hkk]; rfl
    have hq : apply.rqTxnFits rq → apply.cappedRejectsRq rq = false :=
      fun _ => apply.cappedRejectsRq_of_ne_txn hk (by rw [hkk]; decide)
    ihave Hpre := apply.revokePreWAt_capped tracked E Ch c p (.ok bi) info r rq id log T rs Pre Q Post _
      $$ applierV3 Hpre
    iapply HV $$ %r %rq %id %log %T %rs %Pre %Q %Post %info %hs [Hpre HL Htt]
    · iframe Hpre HL Htt
    inext
    iintro %resp %err ⟨Htt, HL, Hpost⟩
    iapply HΦ'
    iframe Htt HL
    iunfold apply.kvPostFL at Hpost
    iunfold apply.kvPostFL
    icases Hpost with ⟨%oc, %Hst, HR, Hkv, Hres, HPP, #Hcls, #Hlc⟩
    ihave #Hcls := apply.chainClass_capped E.authMode info c rq oc $$ Hcls
    ihave #Hlc := apply.chainLeaseClass_capped E.authMode info _ c rq oc $$ Hlc
    iexists oc
    iframe HR Hkv HPP Hcls Hlc
    isplitr
    · ipureintro
      exact ⟨apply.chainStep_capped_inner c rq log oc hk hq Hst.1, Hst.2⟩
    iapply apply.chainRes_capped_in c p (.ok bi) info $$ applierV3 Hres

/-- **The current applier's KV triples** from the base applier's, a `NOSPACE` alarm raised (`cap`) or not: its shape
(`uberShape`) at the chain makes it the base applier, or the capped one over it. -/
theorem apply.applierKVLC_curAt (hPut : apply.applierV3Capped.Put.capOutSpec (GF := GF) (hG := hG))
    (hTxn : apply.applierV3Capped.Txn.capOutSpec (GF := GF) (hG := hG))
    (cap tracked : Bool) (E : apply.AEnv GF) (Ch : apply.KChan GF) (p : Loc) (a : GoInterface) (ci : apply.Chain)
    (L : List auth.AuthState → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.uberShape E p (apply.alarmChain E.authOn cap false) a ∗
      (∃ base : GoInterface, structFieldRef uberApplier go!"applyV3base" p ↦□ base ∗
        apply.applierKVL E Ch (apply.baseChain E.authOn) ci base L tracked) ⊢
      apply.applierKVLC cap E Ch (apply.alarmChain E.authOn cap false) ci a L tracked := by
  iintro ⟨#Hpkg, #Hsh, %base, #Hb, #Hkv⟩
  iunfold apply.uberShape at Hsh
  icases Hsh with ⟨%base', %ns, %cr, %Hc, #Hb', #Has⟩
  have hnc : ns = cap ∧ cr = false := by
    cases ns <;> cases cr <;> cases cap <;> simp_all [apply.alarmChain, apply.baseChain]
  obtain ⟨rfl, rfl⟩ := hnc
  icombine Hb Hb' gives %Hbb
  subst Hbb
  iunfold apply.alarmShape at Has
  icases Has with ⟨%a1, #H1, #H2⟩
  iunfold apply.corruptShape at H2
  icases H2 with %Ha
  subst Ha
  cases ns with
  | false =>
    iunfold apply.cappedShape at H1
    icases H1 with %Ha1
    subst Ha1
    simp only [apply.alarmChain, Bool.false_eq_true, ↓reduceIte]
    iapply apply.applierKVLC_false
    iexact Hkv
  | true =>
    iunfold apply.cappedShape at H1
    icases H1 with ⟨%pc, %Ha1, #Hcap⟩
    subst Ha1
    simp only [apply.alarmChain, Bool.false_eq_true, ↓reduceIte]
    iapply apply.applierKVLC_capped hPut hTxn tracked
    iframe #

end proof

end EtcdGrove
end Perennial

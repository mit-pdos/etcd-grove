/-
**`a.Apply(r, shouldApplyV3)` on a KV request with the verdict at the latest state** (the auth
plan's E2y, 2026-10-26; `notes/decisions.md`, "E2y of the auth plan"). Lean-first (no Rocq
counterpart).

A second triple of `apply.uberApplier.Apply` (`uber_applier.go`), beside its spec
(`Spec/.../apply/uberApplier__Apply.lean`) and the admin one (`ApplyAdmin.lean`), for the KV
requests (`isKVKind`) on the apply thread with no alarm set (the current chain the base one,
`baseChain`): the current applier's `Apply` (the chain's `applierTriples` clause, which takes any
`applyFunc` with a triple of its own) runs `dispatch` through its KV triple at the latest state
(`dispatch.kvSpecL`, `DispatchKVL.lean`), whose KV triples of the current applier are the base
applier's (`applierKVL_cur`: with no alarm the current applier is the base one). The principal
the auth applier hands `dispatch` is the request's (`principalOf rq`, from its header): so a
dispatched request's outcome is decided at the latest state for it (`kvOutL`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.uberApplier__Apply
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.DispatchKVL

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3

/-- No alarm is set exactly when `restoreAlarms`' chain is the base one. -/
theorem apply.alarmChain_eq_base (on ns cr : Bool) (h : apply.alarmChain on ns cr = apply.baseChain on) :
    ns = false ∧ cr = false := by
  cases ns <;> cases cr <;> simp_all [apply.alarmChain, apply.baseChain]

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **`a.Apply(r, shouldApplyV3)` on a KV request with no alarm set, the verdict at the latest
state** (see the file header): `Apply.spec`'s triple with the current chain the base one, the base
applier's KV triples at the latest state (`applierKVL`) and the latest-state resource `L hs`; besides `Apply.spec`'s postcondition, `L hs` back and,
for a dispatched and applied request, its outcome decided at the latest state for its principal
(`kvOutL` at `principalOf rq`); a put the auth layer rejected, why (`putWhyAr`). (Strict M1, 2026-11-06: over `Apply.spec`'s restated resources,
`kvOwnPre` in place of `kvOwn ∗ storeWT ∗ cPre`, the floor `kvLogLb`, the thread's token in and
back with a reader token of the backend.) (Lease timing S5 stage B, ledger 2026-12-07) `Apply.spec`'s claim half and
lease-primary resource. -/
abbrev apply.uberApplier.Apply.kvSpecL (tracked : Bool := false) : Prop :=
  ∀ (E : apply.AEnv GF) (Ch : apply.KChan GF) (p : Loc) (opts : go_etcd_io.etcd.server.v3.etcdserver.apply.ApplierOptions)
    (x : apply.ApplyKV) (r : Loc) (rq : apply.IRRModel) (skip v3 : Bool) (F : mvcc.Log)
    (Pre Q Post : IProp GF) (rs : apply.RestM) (ci : apply.Chain)
    (L : List auth.AuthState → IProp GF) (hs : List auth.AuthState) (T : List w64) (cl : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ apply.uberIs E Ch p opts ∗
      apply.irrWrapperFullIs r rq skip ∗ apply.uberOwn E Ch p x.chain ∗ apply.kvOwnPreRev tracked v3 E Ch x.chain rq x.log T (apply.kvOutLT E.authMode E.lg hs (auth.authInfoM (apply.principalOf rq)) ci rq x.log T) Pre Q Post cl apply.bkRd ∗
      apply.certPreVW v3 E x.chain rq x.log (fun oc => And (Not (apply.claimSkips cl rq v3))
        (apply.kvOutLT E.authMode E.lg hs (auth.authInfoM (apply.principalOf rq)) ci rq x.log T oc)) ∗
      ⌜apply.rqOk E.lm x.log rq ∧ apply.dispatchOk E.authOn rq⌝ ∗
      ⌜(E.lg = true → ¬ apply.claimSkips cl rq v3 → apply.winTgtL E.authMode hs (auth.authInfoM (apply.principalOf rq)) ci rq x.log E.win T) ∧
          (E.lg = false → E.win = none)⌝ ∗
      ⌜skip = true → rq.txn.isSome = true⌝ ∗ srvApi.kvLogLb E.γs F ∗ apply.applyTok E ∗
      E.FS ∗ (if v3 then apply.ciSplit E Pre else iprop(True)) ∗ E.RO rs ∗
      apply.ltHalf E T ∗ apply.revokeOwn E rq ∗
      (∃ base : GoInterface, structFieldRef uberApplier go!"applyV3base" p ↦□ base ∗
        apply.applierKVL E Ch (apply.baseChain E.authOn) ci base L tracked) ∗ L hs ∗
      ⌜x.chain = apply.baseChain E.authOn ∧ apply.authKVKind (apply.dispatchKind rq) = true ∧
        apply.revokeGate tracked v3 E rq cl⌝ ∗
      apply.claimHalf E cl ∗ apply.lrOwn E }}
    (App (App (Val (p @!! go.GoType.PointerType uberApplier.ty @!! go!"Apply")) (Val #r)) (Val #v3))
  {{ (ar : Loc), RET #ar; apply.claimHalf E (apply.claimNext cl rq v3) ∗ apply.lrOwn E ∗ apply.applyTok E ∗ apply.bkRTOf E ∗ E.FS ∗ apply.revokeOwn E rq ∗
    ∃ (x' : apply.ApplyKV) (out : apply.ApplyOut),
      apply.uberOwn E Ch p x'.chain ∗ apply.kvOwn E x'.log ∗
      apply.cPost v3 Pre Post (apply.applyNoEff rq v3 x x' T rs out) ∗
      apply.ltHalf E (apply.revokeIdsA rq v3 out T) ∗
      E.RO (apply.revokeRestA T rq v3 out (apply.restOut rq v3 out rs)) ∗ apply.revokeAnsRA E rq T out ar ∗
      ⌜apply.applyStepCl cl rq v3 x x' out ∧ (out = .rejected ∨ ∃ o, out = .dispatched o skip) ∧
        apply.applyFloorOk rq v3 F x.log out⌝ ∗
      apply.resTrace ar ∗ apply.applyResultIs rq v3 x.log ar out ∗
      apply.applyAuthRes E.authMode x.chain rq v3 out ∗ L hs ∗
      ⌜∀ o, out = .dispatched o skip → v3 = true →
        apply.kvOutLCl E.authMode cl hs (auth.authInfoM (apply.principalOf rq)) ci rq x.log o⌝ ∗
      ⌜∀ o b, out = .dispatched o b → v3 = true → E.lg = true → apply.leaseExactL T rq x.log o⌝ ∗
      apply.putWhyAr E.authMode hs (auth.authInfoM (apply.principalOf rq)) rq ar out }}

end defs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **With no alarm set the current applier's KV triples are the base applier's**: its shape
(`uberShape`) at the base chain makes it the base applier. -/
theorem apply.applierKVL_curAt (tracked : Bool) (E : apply.AEnv GF) {Ch : apply.KChan GF} (p : Loc) (a : GoInterface) (ci : apply.Chain)
    (L : List auth.AuthState → IProp GF) :
    apply.uberShape E p (apply.baseChain E.authOn) a ∗
      (∃ base : GoInterface, structFieldRef uberApplier go!"applyV3base" p ↦□ base ∗
        apply.applierKVL E Ch (apply.baseChain E.authOn) ci base L tracked) ⊢
      apply.applierKVL E Ch (apply.baseChain E.authOn) ci a L tracked := by
  iintro ⟨#Hsh, %base, #Hb, #Hkv⟩
  iunfold apply.uberShape at Hsh
  icases Hsh with ⟨%base', %ns, %cr, %Hc, #Hb', #Has⟩
  obtain ⟨rfl, rfl⟩ := apply.alarmChain_eq_base _ _ _ Hc.symm
  icombine Hb Hb' gives %Hbb
  subst Hbb
  iunfold apply.alarmShape at Has
  icases Has with ⟨%a1, #H1, #H2⟩
  iunfold apply.cappedShape at H1
  icases H1 with %Ha1
  iunfold apply.corruptShape at H2
  icases H2 with %Ha
  subst Ha1 Ha
  iexact Hkv

theorem apply.applierKVL_cur (E : apply.AEnv GF) {Ch : apply.KChan GF} (p : Loc) (a : GoInterface) (ci : apply.Chain)
    (L : List auth.AuthState → IProp GF) :
    apply.uberShape E p (apply.baseChain E.authOn) a ∗
      (∃ base : GoInterface, structFieldRef uberApplier go!"applyV3base" p ↦□ base ∗
        apply.applierKVL E Ch (apply.baseChain E.authOn) ci base L) ⊢
      apply.applierKVL E Ch (apply.baseChain E.authOn) ci a L :=
  apply.applierKVL_curAt false E p a ci L

theorem apply.uberApplier.Apply.wp_proofKvLAt (tracked : Bool)
    (hD : apply.uberApplier.dispatch.kvSpecL (GF := GF) (hG := hG) tracked) :
    apply.uberApplier.Apply.kvSpecL (GF := GF) (hG := hG) tracked := by
  intro E Ch p opts x r rq skip v3 F Pre Q Post rs ci L hs T cl
  wp_start as ⟨#Hu, #Hw, Hown, Hkv, #Hcp, %Hok, %Hwin, %Hskip, #HF, Htt, HFS, HSp, HRO, HLt, Hrv, #Hbase, HL, %Hx, Hcl, Hlr⟩
  -- the chain's `Apply` takes the applier's view of the request (`irrWrapperIs`); `dispatch` the full one (`Hw`)
  ihave #Hww := apply.irrWrapperFullIs_weak _ _ _ $$ Hw
  obtain ⟨Hch, Hkk, Hraw⟩ := Hx
  iunfold apply.uberOwn at Hown
  icases Hown with ⟨%a, Ha, #HsW, %HcE, #Hsh⟩
  ihave #Hs := apply.applierSpecW_at _ _ _ $$ HsW
  ihave #Hsh' : apply.uberShape E p (apply.baseChain E.authOn) a $$ []
  · rw [← Hch]; iexact Hsh
  ihave #HKV : apply.applierKVL E Ch x.chain ci a L tracked $$ []
  · rw [Hch]
    iapply apply.applierKVL_curAt tracked
    iframe Hsh' Hbase
  ihave #Hs' := Hs
  iunfold apply.applierSpec at Hs'
  icases Hs' with ⟨%ai, %Hai, #Ht⟩
  subst Hai
  iunfold apply.applierTriples at Ht
  icases Ht with ⟨-, -, -, -, -, -, -, -, -, -, #HApply, -⟩
  wp_auto
  iapply wp_fupd
  wp_apply HApply $$ %r %rq %skip %v3
      %(methods (go.GoType.PointerType uberApplier.ty) go!"dispatch" #p)
      %(iprop(structFieldRef uberApplier go!"applyV3" p ↦ (GoInterface.ok ai) ∗
        apply.kvOwnPreRev tracked v3 E Ch x.chain rq x.log T (apply.kvOutLT E.authMode E.lg hs (auth.authInfoM (apply.principalOf rq)) ci rq x.log T) Pre Q Post cl apply.bkRd ∗ apply.applyTok E ∗ E.FS ∗
        (if v3 then apply.ciSplit E Pre else iprop(True)) ∗ E.RO rs ∗ apply.ltHalf E T ∗
        apply.revokeOwn E rq ∗ L hs ∗ apply.claimHalf E cl ∗ apply.lrOwn E))
      %(fun ar => iprop(apply.claimHalf E (apply.claimNext cl rq v3) ∗ apply.lrOwn E ∗ apply.applyTok E ∗ apply.bkRTOf E ∗ E.FS ∗ apply.revokeOwn E rq ∗
        apply.revokeAnsR E rq T ar ∗ ∃ (a' : GoInterface) (c' : apply.Chain) (o : apply.Outcome),
        structFieldRef uberApplier go!"applyV3" p ↦ a' ∗ apply.applierSpec E Ch c' a' ∗
        apply.kvOwn E (o.logAfter x.log) ∗ apply.ltHalf E (apply.revokeIds rq v3 o T) ∗
        E.RO (apply.revokeRest T rq v3 o (apply.restAfter rq v3 rs)) ∗
        apply.cPost v3 Pre Post (o.logAfter x.log = x.log ∧ apply.revokeIds rq v3 o T = T ∧
          apply.revokeRest T rq v3 o (apply.restAfter rq v3 rs) = rs) ∗
        ⌜apply.dispatchStepCl cl x.chain rq v3 x.log o ∧ apply.chainAfter rq v3 x.chain c' ∧
          apply.kvFloorOk rq v3 F x.log o ∧ a' = GoInterface.ok ai ∧ c' = x.chain⌝ ∗
        (∀ _ : v3 = true, apply.chainClass E.authMode (apply.principalOf rq) x.chain rq o) ∗
        apply.resTrace ar ∗ L hs ∗
        ⌜v3 = true → apply.kvOutLCl E.authMode cl hs (auth.authInfoM (apply.principalOf rq)) ci rq x.log o⌝ ∗
        ⌜v3 = true → E.lg = true → apply.leaseExactL T rq x.log o⌝ ∗
        apply.putWhyAr E.authMode hs (auth.authInfoM (apply.principalOf rq)) rq ar (.dispatched o skip) ∗
        apply.dispatchResult rq v3 x.log skip ar o))
      [Ha Hkv Htt HFS HSp HRO HLt Hrv HL Hcl Hlr] as %ar Hpost
  · iframe Hww Ha Hkv Htt HFS HSp HRO HLt Hrv HL Hcl Hlr
    isplitr
    · iapply apply.rdLend_kvOwnPreRev
    imodintro
    iintro %Φ' ⟨Hres, Ha, Hkv, Htt, HFS, HSp, HRO, HLt, Hrv, HL, Hcl, Hlr⟩ HΦ'
    iapply (hD E Ch p opts x.chain (.ok ai) r rq skip v3 x.log F Pre Q Post rs (apply.principalOf rq) ci L hs T cl)
      $$ [Hres Ha Hkv Htt HFS HSp HRO HLt Hrv HL Hcl Hlr]
    · iframe #
      iframe Hres Ha Hkv Htt HFS HSp HRO HLt Hrv HL Hcl Hlr
      ipureintro; exact ⟨Hok, Hwin, HcE, Hkk, Hraw⟩
    inext
    iintro %ar ⟨Hcl, Hlr, Htt, Hrt, Hres, HFS, Hrv, Hra, HB⟩
    iapply HΦ'
    simp only []
    iframe Hcl Hlr Htt Hrt Hres HFS Hrv Hra
    iexact HB
  icases Hpost with (⟨⟨Hcl, Hlr, Htt, Hrt, HFS, Hrv, Hra, %a', %c', %o, Ha', #Hs'', Hkv, HLt, HRO, HPP, %Hst, #Hcls, Htr, HL, %HXo, %HXe, #HpR, Hres⟩, #Hadm⟩ |
    ⟨%Hna, ⟨Ha, Hkv, Htt, HFS, -, HRO, HLt, Hrv, HL, Hcl, Hlr⟩, Hrej⟩)
  · obtain ⟨-, -, -, ha, hc⟩ := id Hst
    subst ha hc
    have hg : apply.dispatchKind rq ≠ .leaseGrant := fun h => by
      simp [apply.authKVKind, apply.isKVKind, h] at Hkk
    ihave HPP := apply.cPost_mono v3 Pre Post _
      (apply.applyNoEff rq v3 x ⟨o.logAfter x.log, x.chain, x.crev⟩ T rs (.dispatched o skip))
      (fun hN => ⟨hN.1, rfl,
        by simp only [apply.revokeIdsA, apply.grantIdsA]; rw [apply.grantIds_nonGrant _ _ _ _ hg]; exact hN.2.1,
        fun t => by
          simp only [apply.revokeRestA, apply.grantRestA, apply.restOut]
          rw [apply.grantRest_nonGrant _ _ _ _ _ hg]; exact hN.2.2⟩) $$ HPP
    imodintro
    iapply HΦ
    iframe Hcl Hlr Htt Hrt HFS Hrv
    iexists ⟨o.logAfter x.log, x.chain, x.crev⟩, (.dispatched o skip)
    simp only [apply.applyResultIs, apply.restOut, apply.applyAuthRes, apply.revokeIdsA,
      apply.revokeRestA, apply.revokeAnsRA]
    iframe Hkv HPP Hres Htr HRO Hcls Hadm HL HLt Hra
    isplitl [Ha']
    · iunfold apply.uberOwn; iexists _; iframe Ha' HsW Hsh
      ipureintro; exact HcE
    isplitr
    · ipureintro
      have hA := apply.applyStepCl_of_dispatch (cl := cl) Hskip Hst.1 Hst.2.1
      rw [apply.dispatchCrev_nonCmp _ _ _ _
        (fun h => by simp [apply.authKVKind, apply.isKVKind, h] at Hkk)] at hA
      exact ⟨hA, Or.inr ⟨o, rfl⟩, Hst.2.2.1⟩
    isplitr
    · ipureintro
      intro o' ho' hv
      injection ho' with ho'
      subst ho'
      exact HXo hv
    isplitr
    · ipureintro
      intro o' b ho' hv
      injection ho' with ho'
      subst ho'
      exact HXe hv
    iexact HpR
  · iunfold apply.rejectResultIs at Hrej
    icases Hrej with ⟨%Harn, %v, Hv, %Hvf, #HeI⟩
    ipersist Hv
    ihave ⟨Hkv, Hrt, HPre⟩ := apply.kvOwnPreRev_kvOwn tracked v3 E _ _ _ x.log _ Pre Q Post $$ Hkv
    imodintro
    iapply HΦ
    rw [apply.claimNext_other (apply.not_leasePrimary_admin Hok.1 Hna)]
    iframe Hcl Hlr Htt Hrt HFS Hrv
    ihave HRO : iprop(E.RO (apply.revokeRestA T rq v3 .rejected (apply.restOut rq v3 .rejected rs))) $$ [HRO]
    · rw [show apply.revokeRestA T rq v3 .rejected (apply.restOut rq v3 .rejected rs) = rs from rfl]; iexact HRO
    iexists x, .rejected
    iframe Hkv HRO HL
    isplitl [Ha]
    · iunfold apply.uberOwn; iexists _; iframe Ha HsW Hsh; ipureintro; exact HcE
    isplitl [HPre]
    · iapply (apply.cPost_of_pre _ _ _ _ (apply.applyNoEff_rejected (T := T) (rs := rs) ⟨Hna, rfl⟩))
      iexact HPre
    isplitl [HLt]
    · rw [show apply.revokeIdsA rq v3 .rejected T = T from rfl]; iexact HLt
    isplitr
    · simp only [apply.revokeAnsRA]; itrivial
    isplitr
    · ipureintro
      exact ⟨apply.applyStepCl_of (apply.not_claimSkips_admin Hok.1 Hna) ⟨Hna, rfl⟩, Or.inl rfl, trivial⟩
    isplitl []
    · iapply apply.resTrace_err ar v Hvf.1 $$ Hv
    isplitr []
    · simp only [apply.applyResultIs]
      iunfold apply.rejectedResultIs
      isplitr
      · ipureintro; exact Harn
      iexists v
      iframe Hv HeI
      ipureintro; exact Hvf
    isplitr
    · simp only [apply.applyAuthRes]
      itrivial
    isplitr
    · ipureintro
      intro o' ho'
      cases ho'
    isplitr
    · ipureintro
      intro o' b ho'
      cases ho'
    iapply (apply.putWhyAr_ne _ _ _ _ _ _ (fun _ h => by cases h))

theorem apply.uberApplier.Apply.wp_kvL
    (hD : apply.uberApplier.dispatch.kvSpecL (GF := GF) (hG := hG)) :
    apply.uberApplier.Apply.kvSpecL (GF := GF) (hG := hG) :=
  apply.uberApplier.Apply.wp_proofKvLAt false hD

end proof

end EtcdGrove
end Perennial

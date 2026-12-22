module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.ApplyAdminL
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AdminCallChain

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
  [go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- The permission check borrows the reader from R. On rejection the caller
recovers Pre. Only the authorized path may spend R on the selected method. -/
def apply.adminReady (E : apply.AEnv GF) (p : Loc) (rq : apply.IRRModel) (v3 : Bool)
    (log : mvcc.Log) (Pre Post W : IProp GF) (γa : auth.AuthNames) (hs : List auth.AuthState)
    (Own : auth.AuthNames → List auth.AuthState → IProp GF) (AG : Prop) : IProp GF :=
  iprop(∃ R : IProp GF, R ∗ apply.rdLend E R ∗
    □ (R -∗ apply.kvOwn E log ∗ apply.bkRTOf E ∗ Pre) ∗
    (⌜apply.adminPassL E.authMode hs rq⌝ -∗ R -∗ apply.bkRTOf E ∗
      (if v3 then iprop(∃ base : GoInterface, structFieldRef uberApplier go!"applyV3base" p ↦□ base ∗
          apply.adminCall E (apply.baseChain E.authOn) base W Own AG (apply.adminReqOf rq)
            (apply.needAdminPermission rq) γa hs log Pre Post)
       else iprop(apply.kvOwn E log ∗ Pre))))

abbrev apply.uberApplier.Apply.callSpecL : Prop :=
  ∀ (AG : Prop) (E : apply.AEnv GF) (Ch : apply.KChan GF) (p : Loc) (opts : go_etcd_io.etcd.server.v3.etcdserver.apply.ApplierOptions)
    (x : apply.ApplyKV) (r : Loc) (rq : apply.IRRModel) (skip v3 : Bool)
    (Pre Post : IProp GF) (W : IProp GF) (γa : auth.AuthNames) (hs : List auth.AuthState)
    (Own : auth.AuthNames → List auth.AuthState → IProp GF) (L : List auth.AuthState → IProp GF),
  (∀ h, Own γa h ∗ W ⊢ L h ∗ (L h -∗ Own γa h ∗ W)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ apply.uberIs E Ch p opts ∗
      apply.irrWrapperFullIs r rq skip ∗ apply.uberOwn E Ch p x.chain ∗
      apply.adminReady E p rq v3 x.log Pre Post W γa hs Own AG ∗ apply.applyTok E ∗
      (∃ base : GoInterface, structFieldRef uberApplier go!"applyV3base" p ↦□ base ∗
        apply.applierAdmL E (apply.baseChain E.authOn) base L) ∗
      ⌜E.authMode = .on γa ∧ (apply.adminKindOk rq ∨ apply.authQueryOk rq) ∧ apply.dispatchOk E.authOn rq ∧
        receiptBound GF ≤ 2 ^ 48 ∧ (apply.needAdminPermission rq = true → AG)⌝ ∗ ⌜skip = true → rq.txn.isSome = true⌝ ∗
      ⌜x.chain = apply.baseChain E.authOn⌝ ∗
      Own γa hs ∗ ⧗ 1 ∗ apply.adminWTs E ∗ W ∗ (if v3 then apply.adminExtraG E γa rq hs Pre else iprop(True)) }}
    (App (App (Val (p @!! go.GoType.PointerType uberApplier.ty @!! go!"Apply")) (Val #r)) (Val #v3))
  {{ (ar : Loc), RET #ar; apply.applyTok E ∗ apply.bkRTOf E ∗
    ∃ (x' : apply.ApplyKV) (out : apply.ApplyOut) (k : Prop),
      apply.uberOwn E Ch p x'.chain ∗ apply.kvOwn E x'.log ∗ apply.cPost v3 Pre Post k ∗
      ⌜apply.applyStep rq v3 x x' out ∧ (out = .rejected ∨ ∃ o, out = .dispatched o skip)⌝ ∗
      ⌜(out = .rejected → apply.needAdminPermission rq = true ∧ apply.adminRejL E.authMode hs rq) ∧
        (∀ o, out = .dispatched o skip → apply.adminPassL E.authMode hs rq)⌝ ∗
      apply.resTrace ar ∗ apply.applyResultIs rq v3 x.log ar out ∗ W ∗
      apply.adminOut Own γa E.authMode hs rq v3 ar k out ∗ apply.adminRejErr ar out }}

theorem apply.uberApplier.Apply.wp_proofCallL
    (hD : apply.uberApplier.dispatch.callSpec (GF := GF) (hG := hG)) :
    apply.uberApplier.Apply.callSpecL (GF := GF) (hG := hG) := by
  intro AG E Ch p opts x r rq skip v3 Pre Post W γa hs Own L hsplit
  wp_start as ⟨#Hu, #Hw, Hown, Hkv, Htt, #Hbase, %Hok, %Hskip, %Hch, Ho, Hrc, Hwb, HW, Hx⟩
  -- the chain's `Apply` takes the applier's view of the request (`irrWrapperIs`); `dispatch` the full one (`Hw`)
  ihave #Hww := apply.irrWrapperFullIs_weak _ _ _ $$ Hw
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply $$ []
  · iPkgInit
  icases Hbase with ⟨%base, #Hbf, #HstL⟩
  iunfold apply.uberOwn at Hown
  icases Hown with ⟨%a, Ha, #HsW, %HcE, #Hsh⟩
  ihave #Hs := apply.applierSpecW_at _ _ _ $$ HsW
  ihave #Hsh' : apply.uberShape E p (apply.baseChain E.authOn) a $$ []
  · rw [← Hch]; iexact Hsh
  ihave #HAL : apply.applierAdmL E x.chain a L $$ []
  · rw [Hch]
    iapply apply.applierAdmL_cur
    iframe Hsh'
    try (iexists base; iframe #)
  ihave #Hs' := Hs
  iunfold apply.applierSpec at Hs'
  icases Hs' with ⟨%ai, %Hai, -⟩
  subst Hai
  iunfold apply.applierAdmL at HAL
  icases HAL with ⟨%ai', %Hai', #HApply⟩
  cases Hai'
  ihave ⟨HL, Hback⟩ := hsplit hs $$ [Ho HW]
  · iframe Ho HW
  wp_auto
  iapply wp_fupd
  wp_apply HApply $$ %r %rq %skip %v3
      %(methods (go.GoType.PointerType uberApplier.ty) go!"dispatch" #p)
      %(iprop(structFieldRef uberApplier go!"applyV3" p ↦ (GoInterface.ok ai) ∗
        apply.adminReady E p rq v3 x.log Pre Post W γa hs Own AG ∗ apply.applyTok E ∗
        (L hs -∗ Own γa hs ∗ W) ∗ ⧗ 1 ∗ apply.adminWTs E ∗ (if v3 then apply.adminExtraG E γa rq hs Pre else iprop(True))))
      %(fun ar => iprop(apply.applyTok E ∗ apply.bkRTOf E ∗
        structFieldRef uberApplier go!"applyV3" p ↦ (GoInterface.ok ai) ∗
        ∃ (o : apply.Outcome) (k : Prop), apply.kvOwn E (o.logAfter x.log) ∗ apply.cPost v3 Pre Post k ∗
          ⌜apply.dispatchStep x.chain rq v3 x.log o⌝ ∗ apply.resTrace ar ∗
          apply.dispatchResult rq v3 x.log skip ar o ∗ W ∗ apply.adminDone Own γa E.authMode hs rq v3 ar k))
      %hs [Ha Hkv Htt Hback Hrc Hwb Hx HL] as %ar Hpost
  · iframe Hww Ha Hkv Htt Hback Hrc Hwb Hx HL
    isplitr
    · iunfold apply.rdLend
      iintro !> ⟨Ha, Hkv, HY⟩
      iunfold apply.adminReady at Hkv
      icases Hkv with ⟨%R, Hkv, #Hrd, #Hreject, HpassCall⟩
      ihave #HrdSave := Hrd
      iunfold apply.rdLend at Hrd
      ihave ⟨Hrd', Hback⟩ := Hrd $$ Hkv
      iframe Hrd'
      iintro Hrd'
      ihave Hkv := Hback $$ Hrd'
      iframe Ha HY
      iunfold apply.adminReady
      iexists R
      iframe Hkv HrdSave Hreject HpassCall
    imodintro
    iintro %Φ' ⟨Hres, ⟨Ha, Hkv, Htt, Hback, Hrc, Hwb, Hx⟩, HL, %Hpass⟩ HΦ'
    ihave ⟨Ho, HW⟩ := Hback $$ HL
    -- (H5) the check passed: the guarded extra's
    ihave Hx : iprop(if v3 then apply.adminExtra E γa rq hs Pre else iprop(True)) $$ [Hx]
    · cases v3
      · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
      · simp only [↓reduceIte]
        ihave Hx' : apply.adminExtraG E γa rq hs Pre $$ [Hx]
        · iexact Hx
        iunfold apply.adminExtraG at Hx'
        iapply Hx'; ipureintro; exact Hpass
    iunfold apply.adminReady at Hkv
    icases Hkv with ⟨%R, Hkv, -, -, HpassCall⟩
    ihave ⟨Hrt, Hcall⟩ := HpassCall $$ %Hpass Hkv
    ihave Hdispatch : iprop(if v3 then apply.adminCall E x.chain (.ok ai) W Own AG
        (apply.adminReqOf rq) (apply.needAdminPermission rq) γa hs x.log Pre Post
        else iprop(apply.kvOwn E x.log ∗ Pre)) $$ [Hcall]
    · cases v3
      · simp only [Bool.false_eq_true, ↓reduceIte] at *; iexact Hcall
      simp only [↓reduceIte] at *
      iapply apply.adminCall_curG E W Own p x.chain (.ok ai)
      iframe Hsh Hcall
    iapply (hD AG E Ch p opts x.chain (.ok ai) r rq skip v3 x.log Pre Post (apply.principalOf rq) W γa hs Own)
      $$ [Hres Ha Hrt Hdispatch Htt Ho Hrc Hwb HW Hx]
    · iframe #
      iframe Hres Ha Hrt Hdispatch Htt Ho Hrc Hwb HW Hx
      ipureintro; exact ⟨⟨Hok.1, Hok.2.1, Hok.2.2.1, Hok.2.2.2.1, Hok.2.2.2.2, fun _ => rfl⟩, HcE⟩
    inext
    iintro %ar ⟨Htt, Hrt, Hres, Ha, Hrest⟩
    iapply HΦ'
    simp only []
    iframe Htt Hrt Hres Ha Hrest
  icases Hpost with (⟨⟨Htt, Hrt, Ha', %o, %k, Hkv, HPP, %Hst', Htr, Hres, HW, Hdone⟩, %Hpass⟩ |
    ⟨%Hrj, ⟨Ha, Hkv, Htt, Hback, Hrc, -, -⟩, HL, Hrej⟩)
  · imodintro
    iapply HΦ
    iframe Htt Hrt
    iexists ⟨o.logAfter x.log, x.chain, x.crev⟩, (.dispatched o skip), k
    simp only [apply.applyResultIs, apply.adminOut, apply.adminRejErr]
    iframe Hkv HPP Htr Hres HW Hdone
    isplitl [Ha']
    · iunfold apply.uberOwn; iexists _; iframe Ha' HsW Hsh; ipureintro; exact HcE
    isplitr
    · ipureintro
      exact ⟨⟨Hskip, Hst', rfl, Or.inl rfl, (apply.dispatchCrev_nonCmp _ _ _ _
        (fun h => by have := Hok.2.1; simp [apply.adminKindOk, apply.authQueryOk, apply.authQueryOf, h] at this)).symm⟩, Or.inr ⟨o, rfl⟩⟩
    ipureintro
    refine ⟨fun h => (by cases h), fun _ _ => Hpass⟩
  · ihave ⟨Ho, HW⟩ := Hback $$ HL
    iunfold apply.rejectResultIsA at Hrej
    icases Hrej with ⟨%Harn, %v, Hv, %Hvf, #HeA⟩
    ihave #HeI := authApplyErrIs_apply _ $$ HeA
    ipersist Hv
    iunfold apply.adminReady at Hkv
    icases Hkv with ⟨%R, Hkv, -, #Hreject, -⟩
    ihave ⟨Hkv, Hrt, HPre⟩ := Hreject $$ Hkv
    imodintro
    iapply HΦ
    iframe Htt Hrt
    iexists x, .rejected, True
    simp only [apply.applyResultIs, apply.adminOut]
    iframe Hkv Ho Hrc HW
    isplitl [Ha]
    · iunfold apply.uberOwn; iexists _; iframe Ha HsW Hsh; ipureintro; exact HcE
    isplitl [HPre]
    · iapply (apply.cPost_of_pre _ _ _ True trivial)
      iexact HPre
    isplitr
    · ipureintro; exact ⟨⟨Hrj.1, rfl⟩, by simp⟩
    isplitr
    · ipureintro
      exact ⟨fun _ => Hrj, fun _ h => by cases h⟩
    isplitl []
    · iapply apply.resTrace_err ar v Hvf.1 $$ Hv
    isplitr
    · iunfold apply.rejectedResultIs
      isplitr
      · ipureintro; exact Harn
      iexists v
      iframe Hv HeI
      ipureintro; exact Hvf
    simp only [apply.adminRejErr]
    iexists v
    iframe Hv HeA


end Perennial.EtcdGrove

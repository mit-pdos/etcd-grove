module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.ApplyFnAdmin
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.ApplyAdminCall
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.BaseAuth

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

/-- Reusable contract for the permission check and dispatch. Every invocation
must supply a fresh `adminReady` for its request and current history. -/
def apply.uberCallC (ua : GoInterface) (E : apply.AEnv GF) (Ch : apply.KChan GF) (W : IProp GF)
    (Own : auth.AuthNames → List auth.AuthState → IProp GF) (L : List auth.AuthState → IProp GF)
    (AG : Prop := True) : IProp GF :=
  iprop(∃ p : Loc, ⌜ua = interface.mkOk (go.GoType.PointerType uberApplier.ty) #p⌝ ∗
    □ ∀ (x : apply.ApplyKV) (r : Loc) (rq : apply.IRRModel) (skip v3 : Bool)
      (Pre Post : IProp GF) (γa : auth.AuthNames) (hs : List auth.AuthState),
    {{ ⌜∀ h, Own γa h ∗ W ⊢ L h ∗ (L h -∗ Own γa h ∗ W)⌝ ∗
        apply.irrWrapperFullIs r rq skip ∗ apply.uberOwn E Ch p x.chain ∗
        apply.adminReady E p rq v3 x.log Pre Post W γa hs Own AG ∗ apply.applyTok E ∗
        ⌜E.authMode = .on γa ∧ (apply.adminKindOk rq ∨ apply.authQueryOk rq) ∧ apply.dispatchOk E.authOn rq ∧
          receiptBound GF ≤ 2 ^ 48 ∧ (apply.needAdminPermission rq = true → AG)⌝ ∗ ⌜skip = true → rq.txn.isSome = true⌝ ∗
        ⌜x.chain = apply.baseChain E.authOn ∨ x.chain = .capped (apply.baseChain E.authOn)⌝ ∗
        Own γa hs ∗ ⧗ 1 ∗ apply.adminWTs E ∗ W ∗ (if v3 then apply.adminExtraG E γa rq hs Pre else iprop(True)) }}
      (App (App (Val (p @!! go.GoType.PointerType uberApplier.ty @!! go!"Apply")) (Val #r)) (Val #v3))
    {{ (ar : Loc), RET #ar; apply.applyTok E ∗ apply.bkRTOf E ∗
      ∃ (x' : apply.ApplyKV) (out : apply.ApplyOut) (k : Prop),
        apply.uberOwn E Ch p x'.chain ∗ apply.kvOwn E x'.log ∗ apply.cPost v3 Pre Post k ∗
        ⌜apply.applyStep rq v3 x x' out ∧ (out = .rejected ∨ ∃ o, out = .dispatched o skip)⌝ ∗
        ⌜(out = .rejected → apply.needAdminPermission rq = true ∧ apply.adminRejL E.authMode hs rq) ∧
          (∀ o, out = .dispatched o skip → apply.adminPassL E.authMode hs rq)⌝ ∗
        apply.resTrace ar ∗ apply.applyResultIs rq v3 x.log ar out ∗ W ∗
        apply.adminOut Own γa E.authMode hs rq v3 ar k out ∗ apply.adminRejErr ar out }})

instance apply.uberCallC_persistent (ua : GoInterface) (E : apply.AEnv GF) (Ch : apply.KChan GF) (W : IProp GF)
    (Own : auth.AuthNames → List auth.AuthState → IProp GF) (L : List auth.AuthState → IProp GF) (AG : Prop) :
    Persistent (apply.uberCallC ua E Ch W Own L AG) := by
  unfold apply.uberCallC; infer_instance

/-- Entry-level application with a single-use admin provider. The checked
principal and the permission gate are determined by the decoded request. -/
abbrev apply.Apply.callSpecL : Prop :=
  ∀ (AG : Prop) (lg e : Loc) (m : EntryModel) (ua w : GoInterface) (v3 : Bool) (E : apply.AEnv GF) (Ch : apply.KChan GF)
    (Pre Post : IProp GF) (x : apply.ApplyKV) (rq : apply.IRRModel) (id : w64) (RD : IProp GF)
    (K G : Option GName → w64 → IProp GF) (ot : Option GName) (W : IProp GF)
    (γa : auth.AuthNames) (hs : List auth.AuthState) (Own : auth.AuthNames → List auth.AuthState → IProp GF)
    (L : List auth.AuthState → IProp GF),
  (∀ h, Own γa h ∗ W ⊢ L h ∗ (L h -∗ Own γa h ∗ W)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.uberCallC ua E Ch W Own L AG ∗ waitOk w RD K G ∗ RD ∗ K ot id ∗ zapLoggerOk lg ∗ entryAt e m ∗
      (∃ p : Loc, ⌜ua = interface.mkOk (go.GoType.PointerType uberApplier.ty) #p⌝ ∗
        apply.uberOwn E Ch p x.chain ∗ apply.adminReady E p rq v3 x.log Pre Post W γa hs Own AG ∗ apply.cmpOwn E x.crev Ch.loan) ∗
      apply.applyTok E ∗
      ⌜apply.irrDecodeLe m.data rq ∧ apply.irrId rq = some id ∧ (apply.adminKindOk rq ∨ apply.authQueryOk rq) ∧
        apply.dispatchOk E.authOn rq ∧ E.authMode = .on γa ∧ receiptBound GF ≤ 2 ^ 48 ∧
        (apply.needAdminPermission rq = true → AG)⌝ ∗
      ⌜x.chain = apply.baseChain E.authOn ∨ x.chain = .capped (apply.baseChain E.authOn)⌝ ∗
      Own γa hs ∗ ⧗ 1 ∗ apply.adminWTs E ∗ W ∗ (if v3 then apply.adminExtraG E γa rq hs Pre else iprop(True)) }}
    (App (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.apply.Apply))
      (Val #lg)) (Val #e)) (Val #ua)) (Val #w)) (Val #v3))
  {{ (ar : Loc) (id' : w64), RET (PairV #ar #id'); apply.applyTok E ∗ apply.bkRTOf E ∗
      RD ∗ apply.resultErrOk ar ∗ apply.resTrace ar ∗
      ⌜id' = id⌝ ∗
      ∃ (x' : apply.ApplyKV) (out : apply.ApplyOut) (k : Prop), apply.applyKV E Ch ua x' ∗
        apply.cPost v3 Pre Post k ∗
        ⌜apply.applyStep rq v3 x x' out⌝ ∗
        ⌜(out = .rejected → apply.needAdminPermission rq = true ∧ apply.adminRejL E.authMode hs rq) ∧
          (∀ o s, out = .dispatched o s → apply.adminPassL E.authMode hs rq)⌝ ∗
        apply.applyResultIs rq v3 x.log ar out ∗
        (⌜out.waived = false⌝ ∨ G ot id) ∗ W ∗ apply.adminOut Own γa E.authMode hs rq v3 ar k out ∗
        apply.adminRejErr ar out }}

end defs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- The reader side needs only the base auth layer and the latest-state store check. -/
theorem apply.uberCallC_of_base
    (hUA : apply.uberApplier.Apply.callSpecL (GF := GF) (hG := hG))
    (hApplyL : apply.authApplierV3.Apply.specL (GF := GF) (hG := hG))
    (hApply : apply.applierV3backend.Apply.spec (GF := GF) (hG := hG))
    (ua : GoInterface) (E : apply.AEnv GF) {Ch : apply.KChan GF} (au le : GoInterface)
    (W : IProp GF)
    (Own : auth.AuthNames → List auth.AuthState → IProp GF) (L : List auth.AuthState → IProp GF) {G : Prop} :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.uberBaseAuth ua E Ch au le ∗ apply.isAuthStoreL au E.RD E.authMode L ⊢
      apply.uberCallC ua E Ch W Own L G := by
  iintro ⟨#Hpkg, #Hb, #HsL⟩
  iunfold apply.uberBaseAuth at Hb
  icases Hb with ⟨%p, %opts, %Hpo, #Hu⟩
  obtain ⟨Hua, Hau, Hle⟩ := Hpo
  subst Hau Hle
  ihave #Hu' := Hu
  iunfold apply.uberIs at Hu'
  icases Hu' with ⟨-, -, -, -, -, %base, #Hbf, -, #Hsh, #Hbase, -⟩
  iunfold apply.baseAuth at Hbase
  icases Hbase with ⟨%pa, %inner, %Hpa, #Hai, -, #Has, -⟩
  iunfold apply.baseShape at Hsh
  icases Hsh with ⟨%pa', %pq, %pb, %Hpa', #Hpaq, #Hpq, -⟩
  rw [Hpa] at Hpa'
  have := apply.mkOk_ptr_inj _ _ _ Hpa'
  subst this
  ihave #Hai' := Hai
  iunfold apply.authIs at Hai'
  icases Hai' with ⟨#Hin, -⟩
  icombine Hin Hpaq gives %Hinner
  subst Hinner
  ihave #Hnr := apply.applyNR_base hApply pq pb $$ [Hpkg Hpq]
  · iframe #
  ihave #HaL : apply.authIsL E pa L $$ []
  · iunfold apply.authIsL
    iexists opts.AuthStore'
    iframe Has HsL
  ihave #HadmL := apply.applierAdmL_auth hApplyL E (.quota .backend) _ pa L $$ [Hpkg Hai HaL Hnr]
  · iframe #
  ihave #HstepsL : apply.applierAdmL E (apply.baseChain E.authOn) base L $$ []
  · rw [Hpa]
    simp only [apply.baseChain]
    iexact HadmL
  iunfold apply.uberCallC
  iexists p
  isplitr
  · ipureintro; exact Hua
  iintro !> %x %r %rq %skip %v3 %Pre %Post %γa %hs
  wp_start_folded as ⟨%hsplit, #Hwr, Hown, Hkv, Htt, %Hp1, %Hp2, %Hch, Ho, Hrc, Hwb, HW, Hx⟩
  wp_apply (hUA G E Ch p opts x r rq skip v3 Pre Post W γa hs Own L hsplit)
      $$ [Hown Hkv Htt Ho Hrc Hwb HW Hx] as %ar HQ
  · iframe # Hown Hkv Htt Ho Hrc Hwb HW Hx
    isplitr
    · ipureintro; exact Hp1
    isplitr
    · ipureintro; exact Hp2
    ipureintro; exact Hch
  iapply HΦ; iexact HQ

/-- A skipped entry returns the untouched resources through `adminReady`.
A dispatched or rejected entry uses the method contract. -/
theorem apply.Apply.wp_callL (hA : apply.Apply.spec (GF := GF) (hG := hG)) :
    apply.Apply.callSpecL (GF := GF) (hG := hG) := by
  intro AG lg e m ua w v3 E Ch Pre Post x rq id RD K G ot W γa hs Own L hsplit
  wp_start_folded as ⟨#Hfor, #Hwok, HRD, HK, #Hlg, #He, Hkv, Htt, %Hprem, %Hch, Ho, Hrc, Hwb, HW, Hx⟩
  obtain ⟨Hdec, Hid, Hadm, Hdk, Hmode, Hrb, Hag⟩ := Hprem
  iunfold apply.uberCallC at Hfor
  icases Hfor with ⟨%p, %Hua, #Htr⟩
  icases Hkv with ⟨%p', %Hua', Hown, Hkv, Hco⟩
  subst Hua
  have := apply.mkOk_ptr_inj _ _ _ Hua'
  subst this
  wp_apply (hA lg e m (interface.mkOk (go.GoType.PointerType uberApplier.ty) #p) w v3 rq id RD K G ot
      iprop(apply.uberOwn E Ch p x.chain ∗ apply.adminReady E p rq v3 x.log Pre Post W γa hs Own AG ∗ apply.applyTok E ∗
        Own γa hs ∗ ⧗ 1 ∗ apply.adminWTs E ∗ W ∗ (if v3 then apply.adminExtraG E γa rq hs Pre else iprop(True)))
      (fun sk ar => iprop(apply.applyTok E ∗ apply.bkRTOf E ∗
        ∃ (x' : apply.ApplyKV) (out : apply.ApplyOut) (k : Prop),
        apply.uberOwn E Ch p x'.chain ∗ apply.kvOwn E x'.log ∗ apply.cPost v3 Pre Post k ∗
        ⌜apply.applyStep rq v3 x x' out ∧ (out = .rejected ∨ ∃ o, out = .dispatched o sk)⌝ ∗
        ⌜(out = .rejected → apply.needAdminPermission rq = true ∧ apply.adminRejL E.authMode hs rq) ∧
          (∀ o, out = .dispatched o sk → apply.adminPassL E.authMode hs rq)⌝ ∗
        apply.resTrace ar ∗ apply.applyResultIs rq v3 x.log ar out ∗ W ∗
        apply.adminOut Own γa E.authMode hs rq v3 ar k out ∗ apply.adminRejErr ar out)))
      $$ [HRD HK Hown Hkv Htt Ho Hrc Hwb HW Hx] as %ar %id' ⟨HRD, %Hid', Hout⟩
  · iframe # HRD HK Hown Hkv Htt Ho Hrc Hwb HW Hx
    isplitr
    · ipureintro; exact ⟨Hdec, Hid⟩
    iexists ⟨go.GoType.PointerType uberApplier.ty, #p⟩
    isplitr
    · ipureintro; rfl
    iintro !> %r %sk
    wp_start_folded as ⟨#Hwr, %Hskt, Hown, Hkv, Htt, Ho, Hrc, Hwb, HW, Hx⟩
    wp_apply Htr $$ %x %r %rq %sk %v3 %Pre %Post %γa %hs
        [Hown Hkv Htt Ho Hrc Hwb HW Hx] as %ar HQ
    · iframe # Hown Hkv Htt Ho Hrc Hwb HW Hx
      isplitr
      · ipureintro; exact hsplit
      isplitr
      · ipureintro; exact ⟨Hmode, Hadm, Hdk, Hrb, Hag⟩
      isplitr
      · ipureintro; exact Hskt
      ipureintro; exact Hch
    iapply HΦ; iexact HQ
  subst Hid'
  icases Hout with (⟨%sk, ⟨Htt, Hrt, %x', %out, %k, Hown, Hkv, HPP, %Hst, %Hlat, Htr, Hres, HW, Hdone, HRE⟩, Hwv⟩ |
    ⟨%Hnil, HG, Hown, Hkv, Htt, Ho, Hrc, Hwb, HW, Hx⟩)
  · ihave ⟨#Hok, Hres⟩ := apply.applyResultIs_resultErrOk rq v3 x.log ar out $$ Hres
    iapply HΦ
    iframe Htt Hrt HRD
    iframe Hok Htr
    isplitr
    · ipureintro; rfl
    iexists x', out, k
    iframe Hres HW Hdone HRE HPP
    isplitl [Hown Hkv Hco]
    · iunfold apply.applyKV; iexists p
      rw [apply.applyStep_crev_nonCmp rq v3 x x' out (fun h => by simp [apply.adminKindOk, apply.authQueryOk, apply.authQueryOf, h] at Hadm) Hst.1]
      iframe Hown Hkv Hco; ipureintro; rfl
    isplitr
    · ipureintro; exact Hst.1
    isplitr
    · ipureintro
      refine ⟨Hlat.1, fun o s h => ?_⟩
      rcases Hst.2 with h' | ⟨o', h'⟩
      · rw [h'] at h; cases h
      · exact Hlat.2 o' h'
    icases Hwv with (%Hsk | HG)
    · ileft; ipureintro
      rcases Hst.2 with h | ⟨o, h⟩ <;> subst h <;> simp [apply.ApplyOut.waived, Hsk]
    · iright; iexact HG
  · obtain ⟨Har, hns⟩ := Hnil
    subst Har
    iunfold apply.adminReady at Hkv
    icases Hkv with ⟨%R, HR, -, #Hrestore, -⟩
    ihave ⟨Hkv, Hrt, HPre⟩ := Hrestore $$ HR
    iapply HΦ
    iframe Htt Hrt HRD
    isplitr
    · iunfold apply.resultErrOk; ileft; ipureintro; rfl
    isplitr
    · iapply apply.resTrace_null
    isplitr
    · ipureintro; rfl
    iexists x, .skipped, True
    simp only [apply.applyResultIs, apply.adminOut, apply.adminRejErr]
    iframe HW Ho Hrc
    isplitl [Hown Hkv Hco]
    · iunfold apply.applyKV; iexists p; iframe Hown Hkv Hco; ipureintro; rfl
    isplitl [HPre]
    · iapply (apply.cPost_of_pre _ _ _ True trivial); iexact HPre
    isplitr
    · ipureintro; simp [apply.applyStep, hns]
    isplitr
    · ipureintro; exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    iright; iexact HG

end proof

end EtcdGrove
end Perennial

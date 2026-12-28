/-
**`apply.Apply(lg, e, uberApply, w, shouldApplyV3)` on an admitted admin request with the admin
check at the latest state** (the auth plan's E3c, 2026-10-27; `notes/decisions.md`, "E3c of the
auth plan"). Lean-first (no Rocq counterpart).

A third triple of `apply.Apply` (`apply.go`), beside its spec and E2o's admin triple
(`ApplyFnAdmin.lean`): the same code, with the call to the uber-applier through its latest-state
admin triple (`uberApplier.Apply.adminSpecL`, `ApplyAdminL.lean`). With no alarm set, the base
applier's latest-state `Apply` (`applierAdmL`) and the latest-state resource lent by the authority
family: a rejected entry's admin check refused at the latest state, a dispatched one's passed.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.ApplyFnAdmin
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.ApplyAdminL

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

/-- **The `UberApplier` `ua` with its base applier's admin triples and latest-state `Apply`**
(persistent): `uberAuthSteps`' with the base applier's `applierAdmL` for the latest-state family
`L`. -/
def apply.uberAuthStepsL (ua : GoInterface) (E : apply.AEnv GF) (Ch : apply.KChan GF) (W : IProp GF)
    (Own : auth.AuthNames → List auth.AuthState → IProp GF) (L : List auth.AuthState → IProp GF)
    (G : Prop := True) : IProp GF :=
  iprop(∃ (p : Loc) (opts : go_etcd_io.etcd.server.v3.etcdserver.apply.ApplierOptions),
    ⌜ua = interface.mkOk (go.GoType.PointerType uberApplier.ty) #p⌝ ∗ apply.uberIs E Ch p opts ∗
    ∃ base : GoInterface, structFieldRef uberApplier go!"applyV3base" p ↦□ base ∗
      apply.applierAdmin E (apply.baseChain E.authOn) base W Own G ∗
      apply.applierAdmL E (apply.baseChain E.authOn) base L)

instance apply.uberAuthStepsL_persistent (ua : GoInterface) (E : apply.AEnv GF) (Ch : apply.KChan GF) (W : IProp GF)
    (Own : auth.AuthNames → List auth.AuthState → IProp GF) (L : List auth.AuthState → IProp GF) (G : Prop) :
    Persistent (apply.uberAuthStepsL ua E Ch W Own L G) := by
  unfold apply.uberAuthStepsL; infer_instance

variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **The `UberApplier` `ua`'s admin contract at the latest state** (step 6 of the auth-mode
merge, 2026-10-30; persistent): `ua` is the uber-applier `p`, whose `Apply` method has
`uberApplier.Apply.adminSpecL`'s triple at the base applier's admin steps `W`/`Own` and its
latest-state family `L` (what `uberAuthStepsL` gives with that triple, `uberAdmC_of`); the
family's lending (`adminSpecL`'s premise) a pure premise of the triple. In the method form
`apply.Apply.spec` calls it in. (Strict M1, 2026-11-06: at `adminSpecL`'s restated resources,
`kvOwnPre` and the thread's token, the token and a reader token back.) -/
def apply.uberAdmC (ua : GoInterface) (E : apply.AEnv GF) (Ch : apply.KChan GF) (W : IProp GF)
    (Own : auth.AuthNames → List auth.AuthState → IProp GF) (L : List auth.AuthState → IProp GF)
    (AG : Prop := True) : IProp GF :=
  iprop(∃ p : Loc, ⌜ua = interface.mkOk (go.GoType.PointerType uberApplier.ty) #p⌝ ∗
    □ ∀ (x : apply.ApplyKV) (r : Loc) (rq : apply.IRRModel) (skip v3 : Bool)
      (Pre Q Post : IProp GF) (γa : auth.AuthNames) (hs : List auth.AuthState) (T : List w64)
      (BLf : mvcc.KBReal → Loc → backend.RView → IProp GF) (cl : w64),
    {{ ⌜∀ h, Own γa h ∗ W ⊢ L h ∗ (L h -∗ Own γa h ∗ W)⌝ ∗
        apply.irrWrapperFullIs r rq skip ∗ apply.uberOwn E Ch p x.chain ∗
        apply.kvOwnPre v3 E Ch x.chain rq x.log T (fun _ => True) Pre Q Post cl BLf ∗ apply.applyTok E ∗
        ⌜E.authMode = .on γa ∧ apply.adminKindOk rq ∧ apply.dispatchOk E.authOn rq ∧
          receiptBound GF ≤ 2 ^ 48 ∧ (apply.needAdminPermission rq = true → AG) ∧
          (apply.needAdminPermission rq = true → BLf = apply.noRd)⌝ ∗ ⌜skip = true → rq.txn.isSome = true⌝ ∗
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

instance apply.uberAdmC_persistent (ua : GoInterface) (E : apply.AEnv GF) (Ch : apply.KChan GF) (W : IProp GF)
    (Own : auth.AuthNames → List auth.AuthState → IProp GF) (L : List auth.AuthState → IProp GF) (AG : Prop) :
    Persistent (apply.uberAdmC ua E Ch W Own L AG) := by
  unfold apply.uberAdmC; infer_instance

/-- **`apply.Apply(lg, e, ua, w, shouldApplyV3)` on an admitted admin request with no alarm set or a `NOSPACE` one,
the admin check at the latest state** (see the file header): `Apply.adminSpec`'s triple with
`uberAuthStepsL`, the current chain the base one and the authority family lending `L`
(`hsplit`); its postcondition but for `applyAuthRes`, with a rejected entry's check refused at the
latest state and a dispatched one's passed. (Strict M1, 2026-11-06: as `Apply.kvSpecL`, the apply
thread's KV resources `kvOwnPre` in place of the hook's triple, `Pre` and `applyKV`; the thread's
token in and back with a reader token of the backend.) -/
abbrev apply.Apply.adminSpecL : Prop :=
  ∀ (AG : Prop) (lg e : Loc) (m : EntryModel) (ua w : GoInterface) (v3 : Bool) (E : apply.AEnv GF) (Ch : apply.KChan GF)
    (Pre Q Post : IProp GF) (x : apply.ApplyKV) (rq : apply.IRRModel) (id : w64) (RD : IProp GF)
    (K G : Option GName → w64 → IProp GF) (ot : Option GName) (W : IProp GF)
    (γa : auth.AuthNames) (hs : List auth.AuthState) (Own : auth.AuthNames → List auth.AuthState → IProp GF)
    (L : List auth.AuthState → IProp GF) (T : List w64) (BLf : mvcc.KBReal → Loc → backend.RView → IProp GF) (cl : w64),
  (∀ h, Own γa h ∗ W ⊢ L h ∗ (L h -∗ Own γa h ∗ W)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.uberAdmC ua E Ch W Own L AG ∗ waitOk w RD K G ∗ RD ∗ K ot id ∗ zapLoggerOk lg ∗ entryAt e m ∗
      (∃ p : Loc, ⌜ua = interface.mkOk (go.GoType.PointerType uberApplier.ty) #p⌝ ∗
        apply.uberOwn E Ch p x.chain ∗ apply.kvOwnPre v3 E Ch x.chain rq x.log T (fun _ => True) Pre Q Post cl BLf ∗ apply.cmpOwn E x.crev Ch.loan) ∗
      apply.applyTok E ∗
      ⌜apply.irrDecodeLe m.data rq ∧ apply.irrId rq = some id ∧ apply.adminKindOk rq ∧
        apply.dispatchOk E.authOn rq ∧ E.authMode = .on γa ∧ receiptBound GF ≤ 2 ^ 48 ∧
        (apply.needAdminPermission rq = true → AG) ∧ (apply.needAdminPermission rq = true → BLf = apply.noRd)⌝ ∗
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

/-- **`uberAuthStepsL` gives `uberAdmC`** with the uber-applier's `adminSpecL`. -/
theorem apply.uberAdmC_of (hUA : apply.uberApplier.Apply.adminSpecL (GF := GF) (hG := hG))
    (ua : GoInterface) (E : apply.AEnv GF) {Ch : apply.KChan GF} (W : IProp GF)
    (Own : auth.AuthNames → List auth.AuthState → IProp GF) (L : List auth.AuthState → IProp GF) {G : Prop} :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.uberAuthStepsL ua E Ch W Own L G ⊢ apply.uberAdmC ua E Ch W Own L G := by
  iintro ⟨#Hpkg, #H⟩
  iunfold apply.uberAuthStepsL at H
  icases H with ⟨%p, %opts, %Hua, #Hu, %base, #Hbf, #Hsteps, #HstepsL⟩
  iunfold apply.uberAdmC
  iexists p
  isplitr
  · ipureintro; exact Hua
  iintro !> %x %r %rq %skip %v3 %Pre %Q %Post %γa %hs %T %BLf %cl
  wp_start_folded as ⟨%hsplit, #Hwr, Hown, Hkv, Htt, %Hp1, %Hp2, %Hch, Ho, Hrc, Hwb, HW, Hx⟩
  wp_apply (hUA G E Ch p opts x r rq skip v3 Pre Q Post W γa hs Own L T BLf cl hsplit)
      $$ [Hown Hkv Htt Ho Hrc Hwb HW Hx] as %ar HQ
  · iframe # Hown Hkv Htt Ho Hrc Hwb HW Hx
    isplitr
    · ipureintro; exact Hp1
    isplitr
    · ipureintro; exact Hp2
    ipureintro; exact Hch
  iapply HΦ; iexact HQ

/-- **`Apply.adminSpecL` from `Apply.spec`**: the method contract is `uberAdmC`'s. -/
theorem apply.Apply.wp_adminL (hA : apply.Apply.spec (GF := GF) (hG := hG)) :
    apply.Apply.adminSpecL (GF := GF) (hG := hG) := by
  intro AG lg e m ua w v3 E Ch Pre Q Post x rq id RD K G ot W γa hs Own L T BLf cl hsplit
  wp_start_folded as ⟨#Hfor, #Hwok, HRD, HK, #Hlg, #He, Hkv, Htt, %Hprem, %Hch, Ho, Hrc, Hwb, HW, Hx⟩
  obtain ⟨Hdec, Hid, Hadm, Hdk, Hmode, Hrb, Hag, Hbl⟩ := Hprem
  iunfold apply.uberAdmC at Hfor
  icases Hfor with ⟨%p, %Hua, #Htr⟩
  icases Hkv with ⟨%p', %Hua', Hown, Hkv, Hco⟩
  subst Hua
  have := apply.mkOk_ptr_inj _ _ _ Hua'
  subst this
  wp_apply (hA lg e m (interface.mkOk (go.GoType.PointerType uberApplier.ty) #p) w v3 rq id RD K G ot
      iprop(apply.uberOwn E Ch p x.chain ∗ apply.kvOwnPre v3 E Ch x.chain rq x.log T (fun _ => True) Pre Q Post cl BLf ∗ apply.applyTok E ∗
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
    wp_apply Htr $$ %x %r %rq %sk %v3 %Pre %Q %Post %γa %hs %T %BLf %cl
        [Hown Hkv Htt Ho Hrc Hwb HW Hx] as %ar HQ
    · iframe # Hown Hkv Htt Ho Hrc Hwb HW Hx
      isplitr
      · ipureintro; exact hsplit
      isplitr
      · ipureintro; exact ⟨Hmode, Hadm, Hdk, Hrb, Hag, Hbl⟩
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
      rw [apply.applyStep_crev_nonCmp rq v3 x x' out (fun h => by simp [apply.adminKindOk, h] at Hadm) Hst.1]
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
    ihave ⟨Hkv, Hrt, HPre⟩ := apply.kvOwnPre_kvOwn v3 E _ _ _ x.log _ Pre Q Post $$ Hkv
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

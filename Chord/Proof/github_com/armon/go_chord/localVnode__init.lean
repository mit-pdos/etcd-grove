/- Lean-first (no Rocq counterpart).

The proof of `localVnode.init.spec`, over `genId`'s and `LocalTransport.Register`'s specs.
-/
module

public import Chord.Spec.github_com.armon.go_chord.localVnode__init
public import Chord.Spec.github_com.armon.go_chord.localVnode__genId
public import Chord.Spec.github_com.armon.go_chord.LocalTransport__Register
public import Perennial.Proof.sync.Base
public import Chord.Proof.github_com.armon.go_chord.SuccList

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode Net

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

theorem localVnode.init.wp_proof (wp_genId : localVnode.genId.spec (GF := GF) (hG := hG))
    (wp_Register : LocalTransport.Register.spec (GF := GF) (hG := hG)) :
    localVnode.init.spec (GF := GF) (hG := hG) := by
  intro ok r lt t cfg cv lv idx Hfips Hcfg Hhb Hown Hi0 Hi8
  wp_start as ⟨#Hrs, #Hin, #Hcfgp, #Hcv, HV, Hring, Hmu, Hsucc, Hfing, Hlf, Hpred, Hstab, Htmr⟩
  obtain ⟨Hnv, Hns, Hhf, Hdl⟩ := Hcfg
  ipersist Hring
  ihave %HVnn := typedPointsto_not_null _ _ _ $$ HV
  iStructNamed HV
  ihave #Hcv2 := Hcv
  iStructNamed Hcv2
  wp_auto
  wp_apply wp_genId lv r cfg cv _ _ Hfips ⟨Hnv, Hns, Hhf, Hdl⟩ $$ [Id] as ⟨%s, Id, Hs⟩
  · iframe Hring Hcfgp Hcv Id
  rw [Hns]
  wp_apply (wp_slice_make2 (V := Loc) (W64 8)) as %succS ⟨HsuccS, -⟩
  · ipureintro; decide
  (try wp_auto)
  rw [Hhb]
  wp_apply (wp_slice_make2 (V := Loc) (W64 160)) as %fingS ⟨HfingS, -⟩
  · ipureintro; decide
  (try wp_auto)
  have hidx : uint.nat (W16 (sint.Z idx)) = sint.nat idx := by word
  have hok : ok ⟨chordId cv.Hostname' (sint.nat idx), cv.Hostname'⟩ := Hown _ (by word)
  imod ownSlice_persist _ _ _ $$ Hs with #Hs
  ihave HVn := typedPointsto_combine (lv.[localVnode, go!"Vnode"])
    (github_com.armon.go_chord.Vnode.mk s cv.Hostname') (DFrac.own 1) HVnn $$ [Id Host]
  · simp only [TypedPointsto.typedPointstoDef]
    iframe
  ipersist HVn
  imod dghostVar_alloc (GF := GF) false with ⟨%γ, Hg⟩
  ihave Hg : dghostVar γ (DFrac.own (1 : Qp).half • DFrac.own (1 : Qp).half) false $$ [Hg]
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hg
  icases dghostVar_split (GF := GF) γ false _ _ $$ Hg with ⟨Hg1, Hg2⟩
  imod sync.init_Mutex (vnLockInv ok lv γ) ⊤ _ $$ Hmu [Hsucc HsuccS Hfing HfingS Hlf Hpred Hstab Htmr Hg1]
    with #Hmx
  · inext
    iunfold vnLockInv
    iexists succS, fingS, _, _, _, _, _, _, false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe Hsucc HsuccS Hfing HfingS Hlf Hpred Hstab Htmr Hg1
    isplitr
    · ipureintro
      refine ⟨by simp, by simp, by decide, by decide, Or.inl (by simp; rfl), fun _ p hp => ?_⟩
      exact (List.eq_of_mem_replicate hp).trans (by rfl)
    isplitr
    · ihave Hid : vnodeId (lv.[localVnode, go!"Vnode"]) (chordId cv.Hostname' (sint.nat idx)) $$ []
      · iunfold vnodeId
        iexists (github_com.armon.go_chord.Vnode.mk s cv.Hostname')
        iframe HVn
        rw [← hidx]
        iexact Hs
      iapply (succList_nulls (GF := GF) ok lv _ 8) $$ Hid
    isplitr
    · iapply optVnodePtr_replicate_null
    iunfold optVnodePtr; ileft; ipureintro; rfl
  ihave #Hvg : vnLocalG ok r lv γ $$ []
  · iunfold vnLocalG
    iframe Hring Hmx
    iunfold vnodePtr
    iexists (github_com.armon.go_chord.Vnode.mk s cv.Hostname'), (chordId cv.Hostname' (sint.nat idx))
    iframe HVn
    rw [← hidx]
    iframe Hs
    ipureintro
    exact ⟨HVnn, by rw [hidx]; exact hok⟩
  ihave #Hrs2 := Hrs
  iunfold isRingSharedAt at Hrs2
  icases Hrs2 with ⟨%cfg', %cv', -, -, -, #Htr, -, -⟩
  wp_auto
  rw [show (interface.mkOk (go.GoType.PointerType localVnode.ty) #lv) = vnodeRPCVal lv from rfl]
  wp_apply wp_Register ok r lt t lv $$ []
  · iframe Hrs Hin
    iunfold vnLocal
    iexists γ; iexact Hvg
  iapply HΦ
  iexists γ
  iframe Hvg Hg2
  iunfold vnIdAt
  iexists (github_com.armon.go_chord.Vnode.mk s cv.Hostname')
  iframe HVn
  rw [← hidx]
  iexact Hs

end proof

end github_com.armon.go_chord

end Perennial

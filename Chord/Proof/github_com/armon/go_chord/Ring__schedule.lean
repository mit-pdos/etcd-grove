/- Lean-first (no Rocq counterpart).

The proof of `Ring.schedule.spec`, over its callees' specs: no delegate (`cfgOk`), then each local
vnode's `schedule`, a vnode core (`vnLocal` with the ring's shared part).
-/
module

public import Chord.Spec.github_com.armon.go_chord.Ring__schedule
public import Chord.Spec.github_com.armon.go_chord.localVnode__schedule
import all Chord.Proof.github_com.armon.go_chord.Api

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

theorem Ring.schedule.wp_proof
    (wp_lvSchedule : localVnode.schedule.spec (GF := GF) (hG := hG)) :
    Ring.schedule.spec (GF := GF) (hG := hG) := by
  intro ok r lt t vsl lvs
  wp_start as ⟨#Hsh, #Hvs, #Hsl, #Hlvs⟩
  ihave #Hsh' := Hsh
  unfold isRingSharedAt
  icases Hsh' with ⟨%cfg, %cv, #Hcfg, #Hcv, %Hcok, -⟩
  iStructNamed Hcv
  obtain ⟨⟨-, -, -, Hdel⟩, -⟩ := Hcok
  ihave %Hlen := ownSlice_len $$ Hsl
  wp_auto
  rw [Hdel]
  wp_auto
  ihave HI : (∃ k : w64, "i" ∷ i_ptr ↦ k ∗ "%Hk" ∷ ⌜0 ≤ sint.Z k⌝ : IProp GF) $$ [i]
  · iexists _; iframe i; ipureintro; word
  wp_for HI
  wp_if_destruct
  · have hb : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z vsl.len := ⟨Hk, by assumption⟩
    simp only [hb, _root_.and_self, ↓reduceIte]
    list_elem lvs (sint.nat k) as lv
    wp_apply wp_load_slice_index vsl (sint.Z k) lvs _ lv hb.1 $$ [] as -
    · iframe Hsl; ipureintro; exact Hlv_lookup
    ihave #Hlv := BigSepL.bigSepL_lookup (Φ := fun _ lv => vnLocal (GF := GF) ok r lv) Hlv_lookup $$ Hlvs
    wp_apply wp_lvSchedule ok lv
    · unfold isVnodeCore isRingShared isRingSharedAt
      iexists r
      iframe Hlv
      iexists lt, t
      iexact Hsh
    wp_for_post
    iframe
    iexists _; iframe i; ipureintro; word
  · (try wp_auto)
    iapply HΦ
    itrivial

end proof

end github_com.armon.go_chord

end Perennial

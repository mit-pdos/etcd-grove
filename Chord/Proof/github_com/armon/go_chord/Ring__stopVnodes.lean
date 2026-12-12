/- Lean-first (no Rocq counterpart).

The proof of `Ring.stopVnodes.spec`, over its callees' specs: the channel `sd` is a bag of
booleans with no content (`shutChOk`, the body of `isChanBag γ sd (fun _ => True)`), published
under `ring.mu`; the receives need nothing of what they get.
-/
module

public import Chord.Spec.github_com.armon.go_chord.Ring__stopVnodes
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import Perennial.Golang.Theory.Chan.Idioms.Bag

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

/-- `shutChOk` is a bag of no content. -/
theorem shutChOk_bag (sd : Loc) :
    shutChOk (GF := GF) sd ⊣⊢ ∃ γ, isChanBag γ sd (fun _ : Bool => iprop(True : IProp GF)) := by
  rw [isChanBag_unseal]
  unfold shutChOk isChanBagDef chanBagInv
  apply BIBase.BiEntails.of_eq
  congr 1; funext γ; congr 2; congr 1; funext s
  congr 1
  rcases s with (_ | ⟨_, _⟩) | _ | _ | _ | _ | _ | _ <;> rfl

theorem Ring.stopVnodes.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    Ring.stopVnodes.spec (GF := GF) (hG := hG) := by
  intro ok r lt t
  wp_start as #Hsh
  unfold isRingSharedAt
  icases Hsh with ⟨%cfg, %cv, #Hcfg, #Hcv, %Hcok, -, #Hmu, -⟩
  iStructNamed Hcv
  obtain ⟨⟨Hnv, -, -, -⟩, -⟩ := Hcok
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_auto
  rw [Hnv]
  wp_apply (chan.wp_make2 (V := Bool) (W64 8))
  · ipureintro; exact ⟨by decide, by decide⟩
  iintro %sd %γ ⟨#Hsdc, %Hcap, Hso⟩
  simp only [show ¬ (W64 8 = W64 0) by decide, ↓reduceIte]
  imod start_bag (fun _ : Bool => iprop(True : IProp GF)) _ sd γ trivial $$ Hsdc Hso with #Hbag
  ihave #Hsok : shutChOk (GF := GF) sd $$ []
  · iapply (shutChOk_bag sd).2
    iexists γ; iexact Hbag
  (try wp_auto)
  wp_apply wp_Lock _ (ringMuInv (GF := GF) r) $$ [] as ⟨Hlk, Hinv⟩
  · iframe Hmu
  iunfold ringMuInv at Hinv
  icases Hinv with ⟨%sd0, Hsd, -⟩
  (try wp_auto)
  wp_apply wp_Unlock _ (ringMuInv (GF := GF) r) $$ [Hlk Hsd]
  · iframe Hmu Hlk
    inext
    iunfold ringMuInv
    iexists sd
    iframe Hsd
    iright; iexact Hsok
  (try wp_auto)
  ihave HI : (∃ k : w64, "i" ∷ i_ptr ↦ k : IProp GF) $$ [i]
  · iexists _; iexact i
  wp_for HI
  wp_if_destruct
  · wp_apply (wp_bag_receive γ sd (fun _ : Bool => iprop(True : IProp GF))) as %v -
    · iexact Hbag
    (try wp_auto)
    wp_for_post
    iframe
    iexists _; iexact i
  · (try wp_auto)
    iapply HΦ
    itrivial

end proof

end github_com.armon.go_chord

end Perennial

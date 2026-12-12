/- Lean-first (no Rocq counterpart).

The proof of `chordnet.LookupOk.spec`: the length checks, then `IsVnode` of each vnode, true by
`vnodePtr (isDeplVnode d)`.
-/
module

public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.LookupOk
public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.IsVnode

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.armon.go_chord.examples.chordnet

open github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.examples.chordnet.Assumptions]
variable [π : Net.NetProtoGS]

set_option goose.wp.extras true

open Classical in
theorem LookupOk.wp_proof
    (wp_IsVnode : IsVnode.spec (GF := GF) (hG := hG)) :
    LookupOk.spec (GF := GF) (hG := hG) := by
  intro v d n res ps hfips hl1 hl2
  wp_start as ⟨#Hd, #Hres, #Hps⟩
  ihave %Hls := ownSlice_len _ _ _ $$ Hres
  wp_auto
  wp_if_destruct
  · exfalso; word
  wp_if_destruct
  · exfalso; word
  ihave HI : (∃ (k : Nat) (pv : Loc), "i" ∷ i_ptr ↦ W64 (k : Int) ∗ "vn" ∷ vn_ptr ↦ pv ∗
      "%Hk" ∷ ⌜k ≤ ps.length⌝ : IProp GF) $$ [i vn]
  · iexists 0, _
    iframe
    ipureintro
    omega
  wp_for HI
  wp_if_destruct
  · have hk : k < ps.length := by word
    have hc : sint.Z (W64 (k : Int)) < sint.Z res.len := by word
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
    simp only [h0, hc, _root_.and_self, ↓reduceIte]
    have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨p, hp⟩ : ∃ p, ps[k]? = some p := ⟨_, List.getElem?_eq_getElem hk⟩
    wp_apply (wp_load_slice_index res (sint.Z (W64 (k : Int))) ps DFrac.discard p h0) $$ [] as -
    · iframe #; ipureintro; rw [hsk]; exact hp
    ihave #Hp := (BigSepL.bigSepL_lookup (Φ := fun _ p => vnodePtr (GF := GF)
      (chord_dist.isDeplVnode d) p) hp) $$ Hps
    iunfold vnodePtr at Hp
    icases Hp with ⟨%vn, %id, %Hnn, #Hpv, #Hid, %Hok⟩
    try wp_auto
    rw [decide_eq_false Hnn]
    wp_auto
    wp_apply (wp_IsVnode v d p vn id hfips) $$ []
    · iframe #
    rw [decide_eq_true Hok]
    wp_auto
    wp_for_post
    iframe
    iexists (k + 1), p
    have hwk : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by
      rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, W64, W64, W64, BitVec.ofInt_add]
    rw [hwk]
    iframe
    ipureintro
    omega
  · have hkl : k = ps.length := by word
    try wp_auto
    iapply HΦ
    itrivial

end proof

end github_com.armon.go_chord.examples.chordnet

end Perennial

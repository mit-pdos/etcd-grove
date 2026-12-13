/- Lean-first (no Rocq counterpart).

The proof of `chordnet.IsVnode.spec`: the first node address equal to the host (the deployment's
addresses are distinct or not, the first equal one is the host itself), then its eight ids.
-/
module

public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.IsVnode
public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.VnodeId
public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.equalBytes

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
theorem IsVnode.wp_proof
    (wp_VnodeId : VnodeId.spec (GF := GF) (hG := hG))
    (wp_equalBytes : equalBytes.spec (GF := GF) (hG := hG)) :
    IsVnode.spec (GF := GF) (hG := hG) := by
  intro v d p vn id hfips
  wp_start as ⟨#Hd, #Hp, #Hid⟩
  ihave #Hd' := Hd
  iunfold chord_dist.deployRepr at Hd'
  ihave %Hls := ownSlice_len _ _ _ $$ Hd'
  wp_auto
  ihave HI : (∃ (k : Nat) (av : GoString), "i" ∷ i_ptr ↦ W64 (k : Int) ∗ "a" ∷ a_ptr ↦ av ∗
      "%Hk" ∷ ⌜k ≤ d.nodes.length ∧ vn.Host' ∉ d.nodes.take k⌝ : IProp GF) $$ [i a]
  · iexists 0, _
    iframe
    ipureintro
    simp
  wp_for HI
  obtain ⟨Hk1, Hnot⟩ := Hk
  wp_if_destruct
  · have hk : k < d.nodes.length := by word
    have hc : sint.Z (W64 (k : Int)) < sint.Z v.Nodes'.len := by word
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
    simp only [h0, hc, _root_.and_self, ↓reduceIte]
    have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨x, hx⟩ : ∃ x, d.nodes[k]? = some x := ⟨_, List.getElem?_eq_getElem hk⟩
    wp_apply (wp_load_slice_index v.Nodes' (sint.Z (W64 (k : Int))) d.nodes DFrac.discard x h0) $$ [] as -
    · iframe #; ipureintro; rw [hsk]; exact hx
    ihave #Hp2 := Hp
    iStructNamed Hp2
    try wp_auto
    wp_if_destruct
    · -- the first node address equal to the host: its eight ids
      have hhm : vn.Host' ∈ d.nodes := List.mem_of_getElem? hx
      ihave HJ : (∃ (j : Nat), "idx" ∷ idx_ptr ↦ W64 (j : Int) ∗
          "%Hj" ∷ ⌜j ≤ 8 ∧ ∀ m < j, id ≠ chordId vn.Host' m⌝ : IProp GF) $$ [idx]
      · iexists 0
        iframe
        ipureintro
        exact ⟨by omega, fun m hm => absurd hm (Nat.not_lt_zero _)⟩
      wp_for HJ
      obtain ⟨Hj1, Hjn⟩ := Hj
      wp_if_destruct
      · have hj8 : j < 8 := by word
        have hjn : uint.nat (W64 (j : Int)) = j := by word
        wp_apply (wp_VnodeId vn.Host' (W64 (j : Int)) hfips) as %s Hs
        rw [hjn]
        wp_apply (wp_equalBytes vn.Id' s id (chordId vn.Host' j) DFrac.discard (DFrac.own 1)) $$ [Hs]
          as ⟨-, -⟩
        · iframe
          iframe #
        by_cases heq : id = chordId vn.Host' j
        · rw [decide_eq_true heq]
          wp_auto
          wp_for_post
          wp_for_post
          rw [decide_eq_true ⟨hhm, j, hj8, heq⟩]
          iapply HΦ
          itrivial
        · rw [decide_eq_false heq]
          wp_auto
          wp_for_post
          iframe
          iexists (j + 1)
          have hwj : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by
            rw [show ((j + 1 : Nat) : Int) = (j : Int) + 1 by omega, W64, W64, W64, BitVec.ofInt_add]
          rw [hwj]
          iframe
          ipureintro
          refine ⟨by omega, fun m hm => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
          · exact Hjn m hm
          · exact heq
      · have hj8 : j = 8 := by word
        subst hj8
        try wp_auto
        wp_for_post
        rw [decide_eq_false (fun h => by
          obtain ⟨-, m, hm, hid⟩ := h
          exact Hjn m hm hid)]
        iapply HΦ
        itrivial
    · wp_for_post
      iframe
      iexists (k + 1), _
      have hwk : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by
        rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, W64, W64, W64, BitVec.ofInt_add]
      rw [hwk]
      iframe
      ipureintro
      refine ⟨by omega, ?_⟩
      rw [List.take_add_one, hx, Option.toList_some, List.mem_append, List.mem_singleton]
      rintro (h | h)
      · exact Hnot h
      · exact Hif h
  · have hkl : k = d.nodes.length := by word
    subst hkl
    rw [List.take_length] at Hnot
    try wp_auto
    rw [decide_eq_false (fun h => Hnot h.1)]
    iapply HΦ
    itrivial

end proof

end github_com.armon.go_chord.examples.chordnet

end Perennial

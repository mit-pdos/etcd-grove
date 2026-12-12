/- Lean-first (no Rocq counterpart).

The proof of `decoder.getVnodes.spec`, over its callees' specs.
-/
module

public import Chord.Spec.github_com.armon.go_chord.decoder__getVnodes

public import Chord.Spec.github_com.armon.go_chord.decoder__getInt
public import Chord.Spec.github_com.armon.go_chord.decoder__getVnode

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

theorem decoder.getVnodes.wp_proof (wp_getInt : decoder.getInt.spec (GF := GF) (hG := hG))
    (wp_getVnode : decoder.getVnode.spec (GF := GF) (hG := hG)) :
    decoder.getVnodes.spec (GF := GF) (hG := hG) := by
  intro d vs rest hl
  wp_start as Hd
  wp_auto
  unfold encVnodes at hl ⊢
  rw [List.append_assoc]
  wp_apply wp_getInt d _ _ $$ [Hd] as Hd
  · iframe Hd
  iunfold decAt at Hd
  icases Hd with ⟨%sl, Hb, #Hsl, Hok⟩
  ihave %Hlen := ownSlice_len $$ Hsl
  have hfl := encVnodes_flat_length_ge8 vs
  simp only [List.length_append, u64Le_length] at hl Hlen
  have hvs : vs.length < 2 ^ 61 := by omega
  have hvn : uint.nat (W64 (vs.length : Int)) = vs.length := by word
  have hnot : ¬ uint.Z (sl.len / W64 8) < uint.Z (W64 (vs.length : Int)) := by
    have : uint.Z (W64 (vs.length : Int)) = vs.length := by word
    word
  wp_auto
  rw [decide_eq_false hnot]
  wp_auto
  wp_apply (wp_slice_make3 (V := Loc) (W64 0) (W64 (vs.length : Int))) as %vsl ⟨Hvsl, Hcap, -⟩
  ihave Hcap := ownSliceCapZero_ownSliceCap $$ Hcap
  ihave HI : (∃ (i : w64) (vsl : GoSlice) (ps : List Loc),
      "i" ∷ i_ptr ↦ i ∗ "vns" ∷ vns_ptr ↦ vsl ∗ "Hvsl" ∷ vsl ↦* ps ∗
      "Hcap" ∷ ownSliceCap Loc vsl (DFrac.own 1) ∗
      "Hps" ∷ ([∗list] p; o ∈ ps; vs.take (uint.nat i), vnodeIs o p) ∗
      "Hd" ∷ decAt d (((vs.drop (uint.nat i)).map encVnode).flatten ++ rest) ∗
      "%Hi" ∷ ⌜uint.nat i ≤ vs.length⌝ : IProp GF) $$ [i vns Hvsl Hcap Hb Hok]
  · iexists W64 0, vsl, []
    iframe i vns Hcap
    simp only [List.replicate, show uint.nat (W64 0) = 0 from rfl, List.take_zero, List.drop_zero]
    iframe Hvsl
    isplitr
    · iapply BigSepL2.bigSepL2_nil.2; itrivial
    isplitl
    · iunfold decAt; iexists sl; iframe Hb Hsl Hok
    ipureintro; exact Nat.zero_le _
  wp_for HI
  wp_if_destruct
  · -- one more vnode
    have hi' : uint.nat i < vs.length := by
      have : uint.Z (W64 (vs.length : Int)) = vs.length := by word
      word
    have hdrop : vs.drop (uint.nat i) = vs[uint.nat i] :: vs.drop (uint.nat i + 1) :=
      List.drop_eq_getElem_cons hi'
    rw [hdrop]
    simp only [List.map_cons, List.flatten_cons, List.append_assoc]
    wp_apply wp_getVnode d vs[uint.nat i] _ (by
        have hm : encVnode vs[uint.nat i] ∈ vs.map encVnode :=
          List.mem_map_of_mem (List.getElem_mem hi')
        have := (List.infix_of_mem_flatten hm).length_le
        omega) $$ [Hd] as %p ⟨Hd, #Hp⟩
    · iframe Hd
    wp_apply wp_slice_literal (V := Loc) [p]
    isplitr
    · ipureintro; rfl
    iintro %sl2p ⟨Hsl2, -⟩
    wp_apply (wp_slice_append vsl ps _ [p] (DFrac.own 1)) $$ [Hvsl Hcap Hsl2]
      as %vsl' ⟨Hvsl, Hcap, -⟩
    · iframe Hvsl Hcap Hsl2
    wp_for_post
    iframe
    have hi1 : uint.nat (i + W64 1) = uint.nat i + 1 := by word
    iexists (i + W64 1), vsl', ps ++ [p]
    rw [hi1]
    iframe i vns Hvsl Hcap Hd
    isplitl
    · rw [List.take_add_one, List.getElem?_eq_getElem hi']
      simp only [Option.toList]
      iapply BigSepL2.bigSepL2_snoc.2
      iframe Hps Hp
    ipureintro; omega
  · -- done
    have hin : uint.nat i = vs.length := by
      have : uint.Z (W64 (vs.length : Int)) = vs.length := by word
      word
    rw [hin, List.take_length, List.drop_length]
    simp only [List.map_nil, List.flatten_nil, List.nil_append]
    iunfold decAt at Hd
    icases Hd with ⟨%sl', Hb, #Hsl', Hok⟩
    wp_auto
    iapply HΦ
    isplitl [Hb Hok]
    · iunfold decAt; iexists sl'; iframe Hb Hsl' Hok
    iexists ps
    iframe Hvsl Hps

end proof

end github_com.armon.go_chord

end Perennial

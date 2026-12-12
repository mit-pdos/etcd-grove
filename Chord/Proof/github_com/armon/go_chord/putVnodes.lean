/- Lean-first (no Rocq counterpart).

The proof of `putVnodes.spec`, over its callees' specs.
-/
module

public import Chord.Spec.github_com.armon.go_chord.putVnodes
public import Chord.Spec.github_com.armon.go_chord.putVnode
public import Chord.Spec.github_com.armon.go_chord.putInt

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

private theorem wp_slice_for_range_ro {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (t : go.GoType)
    [IntoValTyped (GF := GF) V t] (sl : GoSlice) (vs : List V) (dq : DFrac) (body : GoFunc)
    (P : Nat → IProp GF) (Φ : val → IProp GF) :
    sl ↦*{dq} vs -∗ P 0 -∗
    □ (∀ (i : Nat) (x : V), ⌜vs[i]? = some x⌝ -∗ P i -∗ sl ↦*{dq} vs -∗
        WP (App (App (Val #body) (Val #(W64 i))) (Val #x))
          {{ bv, ⌜bv = executeVal⌝ ∗ P (i + 1) ∗ sl ↦*{dq} vs }}) -∗
    (P vs.length -∗ sl ↦*{dq} vs -∗ Φ executeVal) -∗
    WP (App (App (Val (slice.forRange t)) (Val #sl)) (Val #body)) {{ Φ }} := by
  iintro Hs HP #Hiter HΦ
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  unfold slice.forRange
  wp_auto
  ihave Hinv : (∃ (j : Nat), "i" ∷ i_ptr ↦ W64 j ∗ "HP" ∷ P j ∗ "Hs" ∷ sl ↦*{dq} vs ∗
      "HΦ" ∷ (P vs.length -∗ sl ↦*{dq} vs -∗ Φ executeVal) ∗ "%Hj" ∷ ⌜j ≤ vs.length⌝ :
      IProp GF) $$ [i HP Hs HΦ]
  · iexists 0
    iframe
    ipureintro; omega
  wp_for Hinv
  by_cases hj : j < vs.length
  · have hc : sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_true hc, ↓reduceIte]
    wp_auto
    have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    simp only [h0, hc, and_self, ↓reduceIte]
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    obtain ⟨x, hx⟩ : ∃ x, vs[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
    wp_apply (wp_load_slice_index (t := t) sl (sint.Z (W64 (j : Int))) vs dq x h0) $$ [Hs] as Hs
    · iframe; ipureintro; rw [hsj]; exact hx
    iapply wp_wand $$ (Hiter $$ %j %x %hx HP Hs)
    iintro %bv ⟨%hbv, HP, Hs⟩
    subst hbv
    iapply wp_for_post_do
    wp_auto
    iframe
    iexists (j + 1)
    have hw : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word
    rw [hw]
    have hj1 : j + 1 ≤ vs.length := hj
    iframe
    ipureintro; exact hj1
  · have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hjl : j = vs.length := by omega
    subst hjl
    iapply HΦ $$ HP Hs

theorem putVnodes.wp_proof (wp_putInt : putInt.spec (GF := GF) (hG := hG))
    (wp_putVnode : putVnode.spec (GF := GF) (hG := hG)) :
    putVnodes.spec (GF := GF) (hG := hG) := by
  intro b bs vns ps vs dq hb
  wp_start as ⟨Hb, Hc, Hvns, Hps⟩
  icases Hps with #Hps
  ihave %Hl := BigSepL2.bigSepL2_length $$ Hps
  ihave %Hlen := ownSlice_len $$ Hvns
  have hfl := encVnodes_flat_length_ge vs
  simp only [encVnodes, List.length_append, u64Le_length] at hb
  have hvl : vns.len = W64 (vs.length : Int) := by
    have := Hlen.1; have := Hlen.2; word
  wp_auto
  rw [hvl]
  wp_apply wp_putInt b bs (W64 (vs.length : Int)) (by omega) $$ [Hb Hc] as %b1 ⟨Hb, Hc⟩
  · iframe Hb Hc
  ihave HI : (∃ (j : Nat) (bc : GoSlice) (pv : Loc), "i" ∷ i_ptr ↦ W64 (j : Int) ∗ "b1" ∷ b1_ptr ↦ bc ∗
      "vn" ∷ vn_ptr ↦ pv ∗
      "Hb" ∷ bc ↦* (bs ++ u64Le (W64 (vs.length : Int)) ++ ((vs.take j).map encVnode).flatten) ∗
      "Hc" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hvns" ∷ vns ↦*{dq} ps ∗ "%Hj" ∷ ⌜j ≤ vs.length⌝ :
      IProp GF) $$ [i b1 vn Hb Hc Hvns]
  · iexists 0, b1, _
    iframe i b1 vn Hc Hvns
    isplitl
    · simp only [List.take_zero, List.map_nil, List.flatten_nil, List.append_nil]; iexact Hb
    · ipureintro; omega
  wp_for HI
  by_cases hj : j < vs.length
  · have hc : sint.Z (W64 (j : Int)) < sint.Z vns.len := by rw [hvl]; word
    simp only [decide_eq_true hc, ↓reduceIte]
    wp_auto
    have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    simp only [h0, hc, and_self, ↓reduceIte]
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    obtain ⟨x, hx⟩ : ∃ x, ps[j]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨o, ho⟩ : ∃ o, vs[j]? = some o := ⟨_, List.getElem?_eq_getElem hj⟩
    wp_apply (wp_load_slice_index vns (sint.Z (W64 (j : Int))) ps dq x h0) $$ [Hvns] as Hvns
    · iframe; ipureintro; rw [hsj]; exact hx
    ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ p o => vnodeIs (GF := GF) o p) hx ho $$ Hps
    have hpre : ((bs ++ u64Le (W64 (vs.length : Int)) ++ ((vs.take j).map encVnode).flatten ++
        encVnode o).length : Int) + 8 ≤ 2 ^ 62 := by
      have hle : ((vs.take (j+1)).map encVnode).flatten.length ≤ ((vs.map encVnode).flatten).length := by
        have h := congrArg (fun l => (l.map encVnode).flatten.length) (List.take_append_drop (j+1) vs)
        simp only [List.map_append, List.flatten_append, List.length_append] at h
        omega
      have e1 : ((vs.take (j+1)).map encVnode).flatten.length =
          ((vs.take j).map encVnode).flatten.length + (encVnode o).length := by
        rw [List.take_add_one, ho]; simp
      simp only [List.length_append, u64Le_length]
      push_cast at hb ⊢
      omega
    wp_apply wp_putVnode _ _ o x hpre $$ [Hb Hc] as %b2 ⟨Hb, Hc⟩
    · iframe Hb Hc Hx
    wp_for_post
    iframe
    iexists (j + 1), b2, x
    have hw : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word
    rw [hw]
    iframe
    isplitl
    · rw [List.take_add_one, ho]
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
        List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
      iexact Hb
    · ipureintro; omega
  · have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z vns.len := by rw [hvl]; word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hjl : j = vs.length := by omega
    subst hjl
    wp_auto
    iapply HΦ
    iframe Hc Hvns
    have e : bs ++ encVnodes vs =
        bs ++ u64Le (W64 (vs.length : Int)) ++ ((vs.take vs.length).map encVnode).flatten := by
      simp [encVnodes]
    rw [e]
    iexact Hb

end proof

end github_com.armon.go_chord

end Perennial

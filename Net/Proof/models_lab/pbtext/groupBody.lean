/-
The proof of `Net/Spec/models_lab/pbtext/groupBody.lean`.
-/
module

public import Net.Spec.models_lab.pbtext.groupBody
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Proof.models_lab.pbtext.WireLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace models_lab.pbtext

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.pbtext.Assumptions]

set_option goose.wp.extras true

theorem groupBody.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG)) :
    groupBody.spec (GF := GF) (hG := hG) := by
  intro num b dq body etag htag
  wp_start as Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  wp_auto
  ihave HI : (∃ (nw : w64), "n" ∷ n_ptr ↦ nw ∗ "Hb" ∷ b ↦*{dq} (body ++ etag) ∗
      "%Hn" ∷ ⌜∃ k, k ≤ etag.length ∧ uint.nat nw = body.length + k ∧
        ∀ (i : Nat) (h : i < etag.length), k ≤ i → (etag[i]).toNat % 128 = 0⌝ : IProp GF) $$ [n Hb]
  · iexists _
    iframe
    ipureintro
    refine ⟨etag.length, Nat.le_refl _, ?_, fun i h hk => absurd h (by omega)⟩
    simp only [List.length_append] at Hlen
    word
  wp_for HI
  obtain ⟨k, hk, hnw, hz⟩ := Hn
  obtain ⟨hs1, hsk, hend⟩ := EtcdGrove.TextWire.groupTrim htag k hk hz
  obtain ⟨-, hnum, -⟩ := id htag
  simp only [Bool.false_eq_true, ↓reduceIte] at hnum
  simp only [List.length_append] at Hlen
  rw [decide_eq_true (by word : uint.Z (W64 0) < uint.Z nw)]
  wp_auto
  have hidx : 0 ≤ sint.Z (nw - W64 1) ∧ sint.Z (nw - W64 1) < sint.Z b.len := ⟨by word, by word⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true hidx)]
  wp_apply (wp_load_slice_index (V := w8) b (sint.Z (nw - W64 1)) (body ++ etag) dq
    (etag[k - 1]'(by omega)) hidx.1) $$ [Hb] as Hb
  · iframe
    ipureintro
    rw [show (sint.Z (nw - W64 1)).toNat = body.length + (k - 1) by word,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    exact List.getElem?_eq_getElem _
  try wp_auto
  have hand : ∀ x : w8, x &&& W8 127 = W8 0 ↔ x.toNat % 128 = 0 := by decide
  by_cases hx : (etag[k - 1]'(by omega)).toNat % 128 = 0
  · rw [decide_eq_true ((hand _).2 hx)]
    try wp_auto
    try simp only [false_neq_true, _root_.decide_false, _root_.decide_true, Bool.false_eq_true, ↓reduceIte]
    try wp_auto
    wp_for_post
    iframe
    iexists _
    iframe
    ipureintro
    refine ⟨k - 1, by omega, EtcdGrove.TextWire.wordPred hnw (by omega), fun i hi hik => ?_⟩
    rcases Nat.eq_or_lt_of_le hik with e | h
    · subst e; exact hx
    · exact hz i hi (by omega)
  · rw [decide_eq_false (fun h => hx ((hand _).1 h))]
    try wp_auto
    try simp only [false_neq_true, _root_.decide_false, _root_.decide_true, Bool.false_eq_true, ↓reduceIte]
    have hks := hend (by omega) hx
    try wp_auto
    wp_apply wp_SizeVarint
    try wp_auto
    have hsh : uint.nat (num <<< W64 3) = uint.nat num * 8 := by word
    rw [hsh, ← hks]
    rw [EtcdGrove.TextWire.wordSub hnw]
    clear hend hand hz hx hks hsh
    have hsn : sint.nat (W64 (body.length : Int)) = body.length := by word
    have hin : 0 ≤ sint.Z (W64 (body.length : Int)) ∧ sint.Z (W64 (body.length : Int)) ≤ sint.Z b.len :=
      ⟨by word, by word⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true
      (⟨by decide, hin.1, by omega⟩ : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 (body.length : Int)) ∧
        sint.Z (W64 (body.length : Int)) ≤ sint.Z b.cap))]
    wp_auto
    icases (ownSlice_split_all (W64 (body.length : Int)) b dq (body ++ etag) hin).1 $$ Hb with ⟨H1, H2⟩
    iapply HΦ
    rw [hsn, List.take_left]
    iframe H1
    iintro H1
    iapply (ownSlice_split_all (W64 (body.length : Int)) b dq (body ++ etag) hin).2
    rw [hsn, List.take_left]
    iframe

end proof

end models_lab.pbtext
end Perennial

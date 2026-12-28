/-
`csv.Writer.Write` (see its spec).
-/
module

public import Spec.encoding.csv.Writer__Write
public import Spec.encoding.csv.Writer__fieldNeedsQuotes
public import Spec.bufio.Writer__WriteByte
public import Spec.bufio.Writer__WriteString
public import Perennial.Spec.strings.IndexAny
public import Perennial.Spec.unicode.utf8.ValidRune

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `strings.IndexAny`'s index is `-1` or in the text. -/
theorem csv.indexAnyByte_range (s chars : GoString) :
    strings.indexAnyByte s chars = -1 ∨ ∃ k : Nat, strings.indexAnyByte s chars = k ∧ k < s.length := by
  unfold strings.indexAnyByte
  split
  · rename_i h
    exact Or.inr ⟨_, rfl, h⟩
  · exact Or.inl rfl

/-- `WriteByte` of a healthy writer with room for the byte. -/
theorem csv.wp_WriteByte_room [_root_.Perennial.bufio.Assumptions] (wp_WriteByte : bufio.Writer.WriteByte.spec (GF := GF) (hG := hG))
    (bw : Loc) (wi : GoInterfaceOk) (J : List w8 → IProp GF) (Ew : GoInterface → IProp GF) (sent pend : List w8) (c : w8)
    (hp : pend.length + 1 ≤ 4096) :
    {{ bufio.ownBufWriter bw wi J (fun _ => iprop(True)) Ew 4096 sent pend interface.nil }}
      (App (Val (bw @!! go.GoType.PointerType _root_.Perennial.bufio.Writer.ty @!! go!"WriteByte")) (Val #c))
    {{ RET #interface.nil; bufio.ownBufWriter bw wi J (fun _ => iprop(True)) Ew 4096 sent (pend ++ [c]) interface.nil }} := by
  iintro %Φ Hb HΦ
  iapply wp_WriteByte bw wi J (fun _ => iprop(True)) Ew 4096 sent pend interface.nil c $$ [Hb]
  · iframe Hb
    iintro - !>
    ipureintro; trivial
  inext
  iintro %e ⟨%sent', %pend', %h, Hb⟩
  obtain ⟨-, h1, -, -, h2⟩ := h
  obtain ⟨rfl, rfl⟩ := h2 ⟨rfl, hp⟩
  have h3 := h1 rfl
  rw [List.append_assoc] at h3
  obtain rfl := List.append_cancel_left h3
  iapply HΦ
  iexact Hb

variable [package_sem : _root_.Perennial.encoding.csv.Assumptions]
variable [bufio_sem : _root_.Perennial.bufio.Assumptions]

attribute [-instance] pure_wp_slice_for_range in
theorem csv.Writer.Write.wp_proof
    (wp_ValidRune : _root_.Perennial.unicode.utf8.ValidRune.spec (GF := GF) (hG := hG))
    (wp_fieldNeedsQuotes : csv.Writer.fieldNeedsQuotes.spec (GF := GF) (hG := hG))
    (wp_WriteString : bufio.Writer.WriteString.spec (GF := GF) (hG := hG))
    (wp_WriteByte : bufio.Writer.WriteByte.spec (GF := GF) (hG := hG))
    (wp_IndexAny : _root_.Perennial.strings.IndexAny.spec (GF := GF) (hG := hG)) :
    csv.Writer.Write.spec (GF := GF) (hG := hG) := by
  intro w wi J Ew sent sl dq record hr
  wp_start as ⟨H, Hs⟩
  iunfold csv.ownWriter at H
  icases H with ⟨%bw, Hw, Hb⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  try wp_auto
  wp_func_call
  wp_call
  try wp_auto
  wp_apply wp_ValidRune as %b %hb
  obtain rfl : b = true := hb.2 (Or.inl (by decide))
  try wp_auto
  unfold slice.forRange
  try wp_auto
  rename_i i_ptr
  ihave Hinv : (∃ (j : Nat) (text : List w8), "i" ∷ i_ptr ↦ W64 (j : Int) ∗ "field" ∷ (∃ f : GoString, field_ptr ↦ f) ∗
      "n" ∷ (∃ m : w64, n_ptr ↦ m) ∗ "Hs" ∷ sl ↦*{dq} record ∗ "w" ∷ w_ptr ↦ w ∗
      "Hw" ∷ w ↦ _root_.Perennial.encoding.csv.Writer.mk (W32 44) false bw ∗
      "Hb" ∷ bufio.ownBufWriter bw wi J (fun _ => iprop(True)) Ew 4096 sent text interface.nil ∗
      "%Hj" ∷ ⌜(j = 0 ∧ text = []) ∨ (j = record.length ∧ text.length + 1 ≤ 4096)⌝ : IProp GF) $$ [i field n Hs w Hw Hb]
  · iexists 0, []
    unfold named
    iframe
    ipureintro; exact Or.inl ⟨rfl, rfl⟩
  wp_for Hinv
  have hr1 := hr.1
  wp_if_destruct
  · try simp only [intoVal_eq_iff, decide_eq_true_eq] at Hif
    have hjl : j < record.length := by have := Hlen; revert Hif; word
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ text = [] := by
      rcases Hj with h | h
      · exact h
      · omega
    obtain ⟨g, rfl⟩ : ∃ g, record = [g] := by
      match record, hr1, hjl with
      | [g], _, _ => exact ⟨g, rfl⟩
    have hg : 2 * g.length + 3 ≤ 4096 := hr.2 g (by simp)
    icases field with ⟨%f0, field⟩
    icases n with ⟨%m0, n⟩
    try wp_auto
    rw [ite_eq_left (by simp only [List.length_cons, List.length_nil] at Hlen; word)]
    wp_apply (wp_load_slice_index (t := go.string) sl (sint.Z (W64 ((0 : Nat) : Int))) [g] _ g (by decide)) $$ [Hs] as Hs
    · iframe; ipureintro; rfl
    try wp_auto
    wp_apply wp_fieldNeedsQuotes $$ [$Hw] as %q Hw
    cases q
    · try wp_auto
      wp_apply wp_WriteString bw wi J (fun _ => iprop(True)) Ew 4096 sent [] g (by simp; omega) $$ [$Hb] as Hb
      · iintro !>; ipureintro; trivial
      try wp_auto
      wp_for_post
      iframe
      iexists 1, _
      iframe Hb Hs w Hw
      isplitl [i]
      · unfold named
        rw [show W64 ((1 : Nat) : Int) = W64 ((0 : Nat) : Int) + W64 1 by decide]
        iexact i
      isplitl [field]
      · unfold named
        iexists _; iexact field
      isplitl [n]
      · unfold named
        iexists _; iexact n
      ipureintro
      exact Or.inr ⟨rfl, by simp only [List.nil_append]; omega⟩
    try wp_auto
    wp_apply csv.wp_WriteByte_room wp_WriteByte bw wi J Ew sent [] (W8 34) (by simp) $$ Hb as Hb
    try wp_auto
    ihave Hinv : (∃ (h : GoString) (q : List w8), "field" ∷ field_ptr ↦ h ∗
        "Hb" ∷ bufio.ownBufWriter bw wi J (fun _ => iprop(True)) Ew 4096 sent q interface.nil ∗
        "%Hq" ∷ ⌜q.length + 2 * h.length + 2 ≤ 4096⌝ : IProp GF) $$ [field Hb]
    · iexists g, _
      unfold named
      iframe
      ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]; omega
    wp_for Hinv
    wp_apply _root_.Perennial.github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hl
    wp_if_destruct
    · try simp only [intoVal_eq_iff, decide_eq_true_eq] at Hif
      wp_apply wp_IndexAny as %k %hk
      replace hk := hk (by decide)
      try wp_auto
      wp_bind (if: #(decide _) then _ else _)
      iapply (wp_wand (Φ := fun r => iprop(⌜r = executeVal⌝ ∗ "field" ∷ field_ptr ↦ h ∗
          ∃ m : Nat, i_ptr ↦ W64 (m : Int) ∗ ⌜m ≤ h.length⌝))) $$ [field i]
      · rcases csv.indexAnyByte_range h [34#8, 13#8, 10#8] with hx | ⟨m, hx, hm⟩
        · rw [hx] at hk; subst hk
          rw [decide_eq_true (by decide)]
          try wp_auto
          wp_apply _root_.Perennial.github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
          try wp_auto
          unfold named
          iframe field
          isplitr
          · ipureintro; rfl
          iexists h.length
          iframe
          ipureintro; exact Nat.le_refl _
        · rw [hx] at hk; subst hk
          rw [decide_eq_false (by word)]
          try wp_auto
          unfold named
          iframe field
          isplitr
          · ipureintro; rfl
          iexists m
          iframe
          ipureintro; omega
      iintro %r ⟨%hr0, field, %m, i, %hm⟩
      subst hr0
      unfold named
      try wp_auto
      rw [ite_eq_left (by refine ⟨by decide, ?_, ?_⟩ <;> word)]
      rw [show List.take (sint.nat (W64 (m : Int)) - 0) (List.drop 0 h) = h.take m by
        rw [show sint.nat (W64 (m : Int)) = m by word]; rfl]
      try wp_auto
      have hml : (h.take m).length = m := by rw [List.length_take]; omega
      wp_apply wp_WriteString bw wi J (fun _ => iprop(True)) Ew 4096 sent q (h.take m) (by rw [hml]; omega) $$ [$Hb] as Hb
      · iintro !>; ipureintro; trivial
      try wp_auto
      wp_apply _root_.Perennial.github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
      try wp_auto
      rw [ite_eq_left (by refine ⟨?_, ?_, ?_⟩ <;> word)]
      rw [show List.take (sint.nat (W64 (h.length : Int)) - sint.nat (W64 (m : Int))) (List.drop (sint.nat (W64 (m : Int))) h) = h.drop m by
        rw [show sint.nat (W64 (m : Int)) = m by word, show sint.nat (W64 (h.length : Int)) = h.length by word]
        exact List.take_of_length_le (by rw [List.length_drop]; exact Nat.le_refl _)]
      try wp_auto
      have hdl : (h.drop m).length = h.length - m := List.length_drop
      have hpl : (q ++ h.take m).length = q.length + m := by rw [List.length_append, hml]
      generalize h.drop m = h' at hdl
      generalize q ++ h.take m = q' at hpl
      wp_apply _root_.Perennial.github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hl'
      wp_if_destruct
      · try simp only [intoVal_eq_iff, decide_eq_true_eq] at Hif
        obtain ⟨c, t, rfl⟩ : ∃ c t, h' = c :: t := by
          match h', Hif with
          | c :: t, _ => exact ⟨c, t, rfl⟩
          | [], hh => exfalso; revert hh; simp
        simp only [List.length_cons] at hdl
        try wp_auto
        wp_bind (if: #(decide _) then _ else _)
        iapply (wp_wand (Φ := fun r => iprop(⌜r = executeVal⌝ ∗ err_ptr ↦ interface.nil ∗ w_ptr ↦ w ∗
            w ↦ _root_.Perennial.encoding.csv.Writer.mk (W32 44) false bw ∗
            ∃ q2 : List w8, bufio.ownBufWriter bw wi J (fun _ => iprop(True)) Ew 4096 sent q2 interface.nil ∗
              ⌜q2.length ≤ q'.length + 2⌝))) $$ [err w Hw Hb]
        · by_cases h1 : c = W8 34
          · rw [decide_eq_true h1]
            try wp_auto
            wp_apply wp_WriteString bw wi J (fun _ => iprop(True)) Ew 4096 sent q' go!"\"\"" (by simp; omega) $$ [$Hb] as Hb
            · iintro !>; ipureintro; trivial
            try wp_auto
            iframe err w Hw
            isplitr
            · ipureintro; rfl
            iexists _
            iframe Hb
            ipureintro; simp
          rw [decide_eq_false h1]
          try wp_auto
          by_cases h2 : c = W8 13
          · rw [decide_eq_true h2]
            try wp_auto
            wp_apply csv.wp_WriteByte_room wp_WriteByte bw wi J Ew sent q' (W8 13) (by omega) $$ Hb as Hb
            try wp_auto
            iframe err w Hw
            isplitr
            · ipureintro; rfl
            iexists _
            iframe Hb
            ipureintro; simp
          rw [decide_eq_false h2]
          try wp_auto
          by_cases h3 : c = W8 10
          · rw [decide_eq_true h3]
            try wp_auto
            wp_apply csv.wp_WriteByte_room wp_WriteByte bw wi J Ew sent q' (W8 10) (by omega) $$ Hb as Hb
            try wp_auto
            iframe err w Hw
            isplitr
            · ipureintro; rfl
            iexists _
            iframe Hb
            ipureintro; simp
          rw [decide_eq_false h3]
          try wp_auto
          iframe err w Hw
          isplitr
          · ipureintro; rfl
          iexists _
          iframe Hb
          ipureintro; omega
        iintro %r ⟨%hr0, err, w, Hw, %q2, Hb, %hq2⟩
        subst hr0
        try wp_auto
        wp_apply _root_.Perennial.github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
        try wp_auto
        have hlen2 : (c :: t).length = t.length + 1 := rfl
        rw [ite_eq_left (by refine ⟨by decide, ?_, ?_⟩ <;> word)]
        rw [show List.take (sint.nat (W64 ((c :: t).length : Int)) - 1) (List.drop 1 (c :: t)) = t by
          rw [show sint.nat (W64 ((c :: t).length : Int)) = t.length + 1 by word]
          simp]
        try wp_auto
        wp_for_post
        iframe
        ipureintro; omega
      · try simp only [intoVal_eq_iff, decide_eq_true_eq] at Hif
        try wp_auto
        wp_for_post
        iframe
        ipureintro; omega
    · try simp only [intoVal_eq_iff, decide_eq_true_eq, decide_eq_false_iff_not] at Hif
      try simp only [Hif, decide_false, _root_.decide_true, Bool.false_eq_true, ↓reduceIte]
      try wp_auto
      wp_apply csv.wp_WriteByte_room wp_WriteByte bw wi J Ew sent q (W8 34) (by omega) $$ Hb as Hb
      try wp_auto
      try wp_for_post
      iframe
      iexists 1, _
      iframe Hb Hs w Hw
      isplitl [i]
      · unfold named
        rw [show W64 ((1 : Nat) : Int) = W64 ((0 : Nat) : Int) + W64 1 by decide]
        iexact i
      isplitl [field]
      · unfold named
        iexists _; iexact field
      isplitl [n]
      · unfold named
        iexists _; iexact n
      ipureintro
      exact Or.inr ⟨rfl, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩
  · have hjl : record.length ≤ j := by
      try simp only [intoVal_eq_iff, decide_eq_true_eq] at Hif
      have := Hlen
      rcases Hj with h | h
      · rw [h.1] at Hif ⊢; revert Hif; word
      · omega
    have ht : text.length + 1 ≤ 4096 := by
      rcases Hj with h | h
      · rw [h.2]; simp
      · exact h.2
    try simp only [intoVal_eq_iff, decide_eq_true_eq] at Hif
    try simp only [Hif, decide_false, _root_.decide_true, Bool.false_eq_true, ↓reduceIte]
    try wp_auto
    wp_apply csv.wp_WriteByte_room wp_WriteByte bw wi J Ew sent text (W8 10) ht $$ Hb as Hb
    try wp_auto
    iapply HΦ
    iframe Hs
    iunfold csv.ownWriter
    iexists bw
    iframe

end proof

end EtcdGrove
end Perennial

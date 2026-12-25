/-
`csv.Writer.fieldNeedsQuotes` (see its spec).
-/
module

public import Spec.encoding.csv.Writer__fieldNeedsQuotes
public import Perennial.Spec.unicode.IsSpace
public import Perennial.Spec.unicode.utf8.DecodeRuneInString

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
variable [package_sem : _root_.Perennial.encoding.csv.Assumptions]
variable [bufio_sem : _root_.Perennial.bufio.Assumptions]

theorem csv.Writer.fieldNeedsQuotes.wp_proof
    (wp_Decode : _root_.Perennial.unicode.utf8.DecodeRuneInString.spec (GF := GF) (hG := hG))
    (wp_IsSpace : _root_.Perennial.unicode.IsSpace.spec (GF := GF) (hG := hG)) :
    csv.Writer.fieldNeedsQuotes.spec (GF := GF) (hG := hG) := by
  intro w bw field
  wp_start as Hw
  try wp_auto
  wp_if_destruct
  · iapply HΦ
    iframe
  try wp_auto
  wp_if_destruct
  · iapply HΦ
    iframe
  try wp_auto
  ihave Hinv : (∃ j : Nat, "i" ∷ i_ptr ↦ W64 (j : Int) ∗ "%Hj" ∷ ⌜j ≤ field.length⌝ : IProp GF) $$ [i]
  · iexists 0
    iframe
    ipureintro; exact Nat.zero_le _
  wp_for Hinv
  wp_apply _root_.Perennial.github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hl
  wp_if_destruct
  · try simp only [intoVal_eq_iff, decide_eq_true_eq] at Hif
    have Hjl : j < field.length := by revert Hif; word
    have Hk : sint.nat (W64 (j : Int)) = j := by word
    have Hk0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    obtain ⟨c, Hc⟩ : ∃ c, field[j]? = some c := ⟨_, List.getElem?_eq_getElem Hjl⟩
    try wp_auto
    simp only [Hk, Hk0, ↓reduceIte, Hc]
    try wp_auto
    by_cases h0 : c = W8 10
    · rw [decide_eq_true h0]
      try wp_auto
      wp_for_post
      iapply HΦ
      iframe
    rw [decide_eq_false h0]
    try wp_auto
    by_cases h1 : c = W8 13
    · rw [decide_eq_true h1]
      try wp_auto
      wp_for_post
      iapply HΦ
      iframe
    rw [decide_eq_false h1]
    try wp_auto
    by_cases h2 : c = W8 34
    · rw [decide_eq_true h2]
      try wp_auto
      wp_for_post
      iapply HΦ
      iframe
    rw [decide_eq_false h2]
    try wp_auto
    wp_if_destruct
    · try wp_auto
      wp_for_post
      iapply HΦ
      iframe
    · try wp_auto
      wp_for_post
      iframe
      iexists j + 1
      isplitl [i]
      · rw [show W64 (((j + 1 : Nat) : Int)) = W64 (j : Int) + W64 1 by word]
        iexact i
      ipureintro; omega
  · simp only [intoVal_eq_iff, decide_eq_true_eq] at Hif
    simp only [Hif, decide_false, Bool.false_eq_true, ↓reduceIte]
    try wp_auto
    wp_apply wp_Decode as %r %n -
    try wp_auto
    wp_apply wp_IsSpace
    try wp_auto
    iapply HΦ
    iframe

end proof

end EtcdGrove
end Perennial

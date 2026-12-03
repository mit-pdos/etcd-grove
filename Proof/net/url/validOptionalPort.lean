/-
The proof of `validOptionalPort.spec` (`Spec/net/url/validOptionalPort.lean`): the range loop over
`port[1:]` (`wp_string_for_range`) returns `false` at the first rune outside `'0'`..`'9'`.
-/
module

public import Spec.net.url.validOptionalPort

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

namespace net.url

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : net.url.Assumptions]

theorem validOptionalPort.wp_proof : validOptionalPort.spec (GF := GF) (hG := hG) := by
  intro port
  wp_start
  wp_auto
  wp_if_destruct
  · rw [show validOptionalPortF [] = true from rfl]
    iapply HΦ; itrivial
  obtain ⟨c, rest, rfl⟩ : ∃ c rest, port = c :: rest := by
    cases port with
    | nil => exact absurd rfl Hif
    | cons c rest => exact ⟨c, rest, rfl⟩
  wp_auto
  wp_if_destruct
  rotate_left
  · have hF : validOptionalPortF (c :: rest) = false := by
      simp only [validOptionalPortF, decide_eq_false_iff_not, not_and]
      intro h; exact absurd h Hif
    rw [hF]
    iapply HΦ; itrivial
  wp_apply wp_string_len as %Hl
  have hsl : 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ sint.Z (W64 ((W8 58 :: rest).length : Int)) ∧
      sint.Z (W64 ((W8 58 :: rest).length : Int)) ≤ ((W8 58 :: rest).length : Int) := by
    simp only [List.length_cons] at Hl ⊢
    refine ⟨by word, by word, by word⟩
  rw [ite_eq_left hsl]
  have hdrop : List.take (sint.nat (W64 ((W8 58 :: rest).length : Int)) - 1)
      (List.drop 1 (W8 58 :: rest)) = rest := by
    simp only [List.length_cons] at Hl ⊢
    rw [show sint.nat (W64 ((rest.length + 1 : Nat) : Int)) = rest.length + 1 by word]
    simp
  rw [hdrop]
  wp_auto
  wp_apply (wp_string_for_range rest _ (fun j => iprop(
      (∃ v : w32, b_ptr ↦ v) ∗ (∃ v : Bool, «$res0_ptr» ↦ v) ∗
      (True -∗ Φ #(validOptionalPortF (W8 58 :: rest))) ∗
      ⌜∀ e ∈ (go.runes rest).take j, portRune e.2 = true⌝))) $$ [b «$res0» HΦ]
  · iframe HΦ
    isplitl [b]
    · iexists _; iexact b
    isplitl [«$res0»]
    · iexists _; iexact «$res0»
    ipureintro
    simp
  · imodintro
    iintro %j %k %r %hk ⟨⟨%v, Hb⟩, ⟨%rv, Hres⟩, HΦ, %Hall⟩
    wp_auto
    have hF : portRune r = false → validOptionalPortF (W8 58 :: rest) = false := by
      intro hr
      simp only [validOptionalPortF, decide_eq_false_iff_not, not_and, List.all_eq_true]
      intro _ hall
      have := hall (k, r) (List.mem_of_getElem? hk)
      rw [hr] at this; exact Bool.false_ne_true this
    wp_if_destruct
    · -- `b < '0'`
      have hr : portRune r = false := by
        simp only [portRune, decide_eq_false_iff_not, Classical.not_not]; left; word
      iapply forRangePostcondition_return
      wp_auto
      rw [hF hr]; iapply HΦ; itrivial
    · wp_if_destruct
      · -- `b > '9'`
        have hr : portRune r = false := by
          simp only [portRune, decide_eq_false_iff_not, Classical.not_not]; right; word
        iapply forRangePostcondition_return
        wp_auto
        rw [hF hr]; iapply HΦ; itrivial
      · have hr : portRune r = true := by
          simp only [portRune, decide_eq_true_eq, not_or]; constructor <;> word
        iapply forRangePostcondition_do
        iframe
        ipureintro
        intro e he
        rw [List.take_add_one, hk] at he
        simp only [Option.toList_some, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact Hall e he
        · exact hr
  · iintro ⟨Hb, ⟨%rv, Hres⟩, HΦ, %Hall⟩
    rw [List.take_length] at Hall
    wp_auto
    have hT : validOptionalPortF (W8 58 :: rest) = true := by
      simp only [validOptionalPortF, decide_eq_true_eq, List.all_eq_true]
      exact ⟨trivial, fun e he => Hall e he⟩
    rw [hT]
    iapply HΦ; itrivial

end proof

end net.url
end Perennial

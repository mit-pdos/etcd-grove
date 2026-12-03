/-
The proof of `validUserinfo.spec` (`Spec/net/url/validUserinfo.lean`): the range loop over `s`
(`wp_string_for_range`) returns `false` at the first rune `userinfoRune` refuses.
-/
module

public import Spec.net.url.validUserinfo

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace net.url

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : net.url.Assumptions]

theorem validUserinfo.wp_proof : validUserinfo.spec (GF := GF) (hG := hG) := by
  intro s
  wp_start
  wp_auto
  wp_apply (wp_string_for_range s _ (fun j => iprop(
      (∃ v : w32, r_ptr ↦ v) ∗ (∃ v : Bool, «$res0_ptr» ↦ v) ∗
      (True -∗ Φ #(validUserinfoF s)) ∗
      ⌜∀ e ∈ (go.runes s).take j, userinfoRune e.2 = true⌝))) $$ [r «$res0» HΦ]
  · iframe HΦ
    isplitl [r]
    · iexists _; iexact r
    isplitl [«$res0»]
    · iexists _; iexact «$res0»
    ipureintro
    simp
  · imodintro
    iintro %j %k %r %hk ⟨⟨%v, Hr⟩, ⟨%rv, Hres⟩, HΦ, %Hall⟩
    have hF : userinfoRune r = false → validUserinfoF s = false := by
      intro hr
      simp only [validUserinfoF, List.all_eq_false]
      exact ⟨(k, r), List.mem_of_getElem? hk, by simp [hr]⟩
    have hT : userinfoRune r = true →
        ∀ e ∈ (go.runes s).take (j + 1), userinfoRune e.2 = true := by
      intro hr e he
      rw [List.take_add_one, hk] at he
      simp only [Option.toList_some, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact Hall e he
      · exact hr
    wp_auto
    repeat' (first | wp_if_destruct | wp_auto)
    all_goals first
      | (iapply forRangePostcondition_continue
         iframe
         ipureintro
         apply hT
         first
           | decide
           | (simp only [userinfoRune, decide_eq_true_eq]
              first
                | (left; constructor <;> word)
                | (right; left; constructor <;> word)
                | (right; right; left; constructor <;> word)))
      | (iapply forRangePostcondition_return
         wp_auto
         rw [hF ?_]
         · iapply HΦ; itrivial
         simp only [userinfoRune, decide_eq_false_iff_not, not_or, not_and, List.mem_cons,
           List.not_mem_nil]
         and_intros <;> (try intro) <;> word)
      | (exfalso; word)
  · iintro ⟨Hr, ⟨%rv, Hres⟩, HΦ, %Hall⟩
    rw [List.take_length] at Hall
    wp_auto
    have hT : validUserinfoF s = true := by
      simp only [validUserinfoF, List.all_eq_true]
      exact fun e he => Hall e he
    rw [hT]
    iapply HΦ; itrivial

end proof

end net.url
end Perennial

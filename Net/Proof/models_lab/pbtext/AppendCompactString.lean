/-
The proof of `Net/Spec/models_lab/pbtext/AppendCompactString.lean`.
-/
module

public import Net.Spec.models_lab.pbtext.AppendCompactString

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace models_lab.pbtext

set_option hygiene false in
/-- A branch's bytes appended, and the next iteration. -/
local macro "as_branch" : tactic => `(tactic| (
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %s1 ⟨Hs1, -⟩
  try wp_auto
  wp_apply wp_slice_append $$ [Hbs Hcap Hs1] as %o1 ⟨Hbs, Hcap, -⟩
  · iframe
  try wp_auto
  wp_for_post
  iframe
  iexists _, _, _
  iframe
  ipureintro
  refine ⟨by word, by word, ?_⟩
  simp only [List.length_append, List.length_set, List.length_cons, List.length_nil]
  word))

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.pbtext.Assumptions]

set_option goose.wp.extras true

set_option maxHeartbeats 4000000 in
theorem AppendCompactString.wp_proof : AppendCompactString.spec (GF := GF) (hG := hG) := by
  intro out bs s
  wp_start as ⟨Hbs, Hcap⟩
  wp_auto
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %s0 ⟨Hs0, -⟩
  try wp_auto
  wp_apply wp_slice_append $$ [$Hbs $Hcap $Hs0] as %o0 ⟨Hbs, Hcap, -⟩
  try wp_auto
  ihave HI : (∃ (o : GoSlice) (cs : List w8) (iw : w64), "b" ∷ b_ptr ↦ o ∗ "Hbs" ∷ o ↦* cs ∗
      "Hcap" ∷ ownSliceCap w8 o (DFrac.own 1) ∗ "i" ∷ i_ptr ↦ iw ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z iw ∧ sint.Z iw ≤ s.length ∧ (cs.length : Int) ≤ bs.length + (4 * sint.Z iw + 1)⌝ : IProp GF) $$ [b Hbs Hcap i]
  · iexists _, _, _
    iframe
    ipureintro
    refine ⟨by decide, by simp, ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil, show sint.Z (W64 0) = 0 from rfl]
    omega
  wp_for HI
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl
  by_cases hc : sint.Z iw < sint.Z (W64 (s.length : Int))
  · simp only [decide_eq_true hc, _root_.decide_true, ↓reduceIte]
    wp_auto
    have hx : s[sint.nat iw]? = some (s[sint.nat iw]'(by word)) := List.getElem?_eq_getElem _
    rw [if_pos Hi.1, hx]
    try wp_auto
    generalize s[sint.nat iw]'(by word) = c
    try wp_auto
    repeat any_goals first | as_branch | wp_if_destruct
  · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    try simp only [false_neq_true, _root_.decide_false, _root_.decide_true, Bool.false_eq_true, ↓reduceIte]
    try wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %s1 ⟨Hs1, -⟩
    try wp_auto
    wp_apply wp_slice_append $$ [$Hbs $Hcap $Hs1] as %o1 ⟨Hbs, Hcap, -⟩
    try wp_auto
    iapply HΦ
    iframe
    ipureintro
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

end proof

end models_lab.pbtext
end Perennial

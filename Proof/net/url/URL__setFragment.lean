/-
The proof of `URL.setFragment.spec` (`Spec/net/url/URL__setFragment.lean`).
-/
module

public import Spec.net.url.URL__setFragment
public import Spec.net.url.unescape
public import Spec.net.url.escape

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

theorem URL.setFragment.wp_proof (wp_unescape : unescape.spec (GF := GF) (hG := hG))
    (wp_escape : escape.spec (GF := GF) (hG := hG)) :
    URL.setFragment.spec (GF := GF) (hG := hG) := by
  intro u v p
  wp_start as Hu
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hu
  wp_auto
  wp_apply wp_unescape p mFragment (by decide)
  cases hu : unescapeF p mFragment with
  | error e =>
    simp only [unescRes, hu]
    cases e <;> (
      simp only [unescErrV, interface.mkOk]
      wp_auto
      iapply HΦ
      simp only [setRawF, hu]
      iframe
      ipureintro
      simp)
  | ok d =>
    simp only [unescRes, hu]
    iStructNamed Hu
    wp_auto
    wp_apply wp_escape d mFragment (by decide)
    by_cases he : p = escapeF d mFragment
    · rw [decide_eq_true he]
      wp_auto
      iapply HΦ
      rw [setRawF, hu]
      dsimp only
      rw [if_pos he]
      isplitr
      · ipureintro; rfl
      iapply typedPointsto_combine _ _ _ Hnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    · rw [decide_eq_false he]
      wp_auto
      iapply HΦ
      rw [setRawF, hu]
      dsimp only
      rw [if_neg he]
      isplitr
      · ipureintro; rfl
      iapply typedPointsto_combine _ _ _ Hnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe

end proof

end net.url
end Perennial

/-
The proof of `Parse.spec` (`Spec/net/url/Parse.lean`).
-/
module

public import Spec.net.url.Parse
public import Spec.net.url.parse
public import Spec.net.url.URL__setFragment
public import Perennial.Spec.strings.Cut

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

theorem Parse.wp_proof
    (wp_Cut : _root_.Perennial.strings.Cut.spec (GF := GF) (hG := hG))
    (wp_parse : parse.spec (GF := GF) (hG := hG))
    (wp_setFragment : URL.setFragment.spec (GF := GF) (hG := hG)) :
    Parse.spec (GF := GF) (hG := hG) := by
  intro raw hok
  wp_start
  wp_auto
  wp_apply wp_Cut
  have hU : parseURL raw = (parseF (internal.stringslite.cut raw go!"#").1).bind fun r =>
      if (internal.stringslite.cut raw go!"#").2.1 = [] then .ok r
      else match setRawF (internal.stringslite.cut raw go!"#").2.1 mFragment with
        | some (f, rf) => .ok { r with fragment := f, rawFragment := rf }
        | none => .err := rfl
  have hex : (parseF (internal.stringslite.cut raw go!"#").1).isExcluded = false := by
    unfold parseOk at hok
    rw [hU] at hok
    cases h : parseF (internal.stringslite.cut raw go!"#").1
    · rfl
    · rfl
    · rw [h] at hok; simp [URes.bind, URes.isExcluded] at hok
  wp_apply (wp_parse _ hex) as %u %e Hp
  cases hF : parseF (internal.stringslite.cut raw go!"#").1 with
  | excluded => rw [hF] at hex; exact Bool.noConfusion hex
  | err =>
    try dsimp only
    icases Hp with %He
    obtain ⟨ei, rfl⟩ : ∃ ei, e = .ok ei := by
      cases e with
      | nil => exact absurd rfl He
      | ok ei => exact ⟨ei, rfl⟩
    try dsimp only
    wp_auto
    wp_alloc_anon
    wp_auto
    iapply HΦ
    rw [hU, hF]
    simp only [URes.bind]
    ipureintro
    simp
  | ok r =>
    try dsimp only
    icases Hp with ⟨%He, ⟨%ul, Hu, Huser⟩⟩
    subst He
    try dsimp only
    wp_auto
    by_cases hfe : (internal.stringslite.cut raw go!"#").2.1 = []
    · rw [decide_eq_true hfe]
      wp_auto
      iapply HΦ
      rw [hU, hF]
      simp only [URes.bind, hfe, ↓reduceIte]
      isplitr
      · ipureintro; first | rfl | trivial
      iexists ul
      iframe
    · rw [decide_eq_false hfe]
      wp_auto
      wp_apply (wp_setFragment u _ (internal.stringslite.cut raw go!"#").2.1) $$ [Hu] as %e2 Hpost
      · iexact Hu
      cases hsf : setRawF (internal.stringslite.cut raw go!"#").2.1 mFragment with
      | none =>
        try dsimp only
        icases Hpost with ⟨%He2, -⟩
        obtain ⟨ei, rfl⟩ : ∃ ei, e2 = .ok ei := by
          cases e2 with
          | nil => exact absurd rfl He2
          | ok ei => exact ⟨ei, rfl⟩
        try dsimp only
        wp_auto
        wp_alloc_anon
        wp_auto
        iapply HΦ
        rw [hU, hF]
        simp only [URes.bind, hfe, ↓reduceIte, hsf]
        ipureintro
        simp
      | some frf =>
        obtain ⟨f, rf⟩ := frf
        try dsimp only
        icases Hpost with ⟨%He2, Hu⟩
        subst He2
        try dsimp only
        wp_auto
        iapply HΦ
        rw [hU, hF]
        simp only [URes.bind, hfe, ↓reduceIte, hsf]
        isplitr
        · ipureintro; first | rfl | trivial
        iexists ul
        simp only [URLRec.val]
        iframe

end proof

end net.url
end Perennial

/-
The proof of `parseQuery.spec` (`Spec/net/url/parseQuery.lean`).
Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Spec.net.url.parseQuery
public import Spec.net.url.urlParamsWithinMax
public import Perennial.Spec.strings.Count
public import Perennial.Spec.errors.New

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace net.url

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : net.url.Assumptions]

theorem parseQuery.wp_proof
    (wp_urlParamsWithinMax : urlParamsWithinMax.spec (GF := GF) (hG := hG))
    (wp_Count : _root_.Perennial.strings.Count.spec (GF := GF) (hG := hG))
    (wp_New : _root_.Perennial.errors.New.spec (GF := GF) (hG := hG)) :
    parseQuery.spec (GF := GF) (hG := hG) := by
  intro _S _ok _hX mp
  wp_start as #Hpkg
  wp_auto
  wp_apply wp_Count
  wp_apply wp_urlParamsWithinMax as %b -
  cases b with
  | false =>
    wp_auto
    wp_apply wp_New as %e -
    iapply HΦ; itrivial
  | true =>
    wp_auto
    ihave HI : ("query" ∷ query_ptr ↦ go!"" ∗ "err" ∷ err_ptr ↦ interface.nil : IProp GF) $$ [query err]
    · simp only [named]; iframe
    wp_for HI
    iapply HΦ; itrivial

end proof

end net.url
end Perennial

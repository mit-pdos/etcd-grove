/-
The proof of `ParseQuery.spec` (`Spec/net/url/ParseQuery.lean`).
Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Spec.net.url.ParseQuery
public import Spec.net.url.parseQuery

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

theorem ParseQuery.wp_proof
    (wp_parseQuery : parseQuery.spec (GF := GF) (hG := hG)) :
    ParseQuery.spec (GF := GF) (hG := hG) := by
  intro _S _ok _hX
  wp_start as #Hpkg
  wp_auto
  wp_apply (wp_map_make1 (K := GoString) (V := GoSlice)) as %mp Hm
  wp_apply wp_parseQuery as %err -
  iapply HΦ
  iframe

end proof

end net.url
end Perennial

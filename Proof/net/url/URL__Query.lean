/-
The proof of `URL.Query.spec` (`Spec/net/url/URL__Query.lean`).
Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Spec.net.url.URL__Query
public import Spec.net.url.ParseQuery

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

theorem URL.Query.wp_proof
    (wp_ParseQuery : ParseQuery.spec (GF := GF) (hG := hG)) :
    URL.Query.spec (GF := GF) (hG := hG) := by
  intro _S _ok _hX u dq
  wp_start as Hq
  wp_auto
  wp_apply wp_ParseQuery as %mp %err Hm
  iapply HΦ
  iframe

end proof

end net.url
end Perennial

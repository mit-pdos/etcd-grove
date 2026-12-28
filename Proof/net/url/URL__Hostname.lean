/-
The proof of `URL.Hostname.spec` (`Spec/net/url/URL__Hostname.lean`). Lean-first.
-/
module

public import Spec.net.url.URL__Hostname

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

theorem URL.Hostname.wp_proof
    (hSplit : splitHostPort.spec (GF := GF) (hG := hG)) :
    URL.Hostname.spec (GF := GF) (hG := hG) := by
  intro u dq v
  wp_start as Hu
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hu
  iStructNamed Hu
  wp_auto
  wp_apply hSplit $$ [$Hpkg]
  iapply HΦ
  iapply typedPointsto_combine _ _ _ Hnn
  simp only [TypedPointsto.typedPointstoDef]
  iframe

end proof

end net.url
end Perennial

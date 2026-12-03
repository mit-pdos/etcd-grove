/-
The proof of `UserPassword.spec` (`Spec/net/url/UserPassword.lean`).
-/
module

public import Spec.net.url.UserPassword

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

theorem UserPassword.wp_proof : UserPassword.spec (GF := GF) (hG := hG) := by
  intro username password
  wp_start
  wp_auto
  iapply HΦ
  iframe

end proof

end net.url
end Perennial

/-
The proof of `User.spec` (`Spec/net/url/User.lean`).
-/
module

public import Spec.net.url.User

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

theorem User.wp_proof : User.spec (GF := GF) (hG := hG) := by
  intro username
  wp_start
  wp_auto
  iapply HΦ
  iframe

end proof

end net.url
end Perennial

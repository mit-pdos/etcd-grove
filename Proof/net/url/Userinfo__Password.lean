/-
The proof of `Userinfo.Password.spec` (`Spec/net/url/Userinfo__Password.lean`).
-/
module

public import Spec.net.url.Userinfo__Password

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

theorem Userinfo.Password.wp_proof : Userinfo.Password.spec (GF := GF) (hG := hG) := by
  intro u dq v
  wp_start as Hu
  by_cases hu : u = null
  · subst hu
    simp only [↓reduceIte]
    wp_auto
    iapply HΦ
    itrivial
  · simp only [hu, ↓reduceIte]
    iStructNamed Hu
    wp_auto
    simp only [hu, decide_false]
    wp_auto
    iapply HΦ
    iapply typedPointsto_combine _ _ _ hu
    simp only [TypedPointsto.typedPointstoDef]
    iframe

end proof

end net.url
end Perennial

/-
The proof of `Net/Spec/net/TCPAddr__String.lean`: the model's `TCPAddr.String`
(`TCPAddr.String.impl`, `extAnyString`).
-/
module

public import Net.Spec.net.TCPAddr__String
public import Net.Proof.net.Errors

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : net.Assumptions]

theorem TCPAddr.String.wp_proof : TCPAddr.String.spec (GF := GF) (hG := hG) := by
  intro a
  wp_start as -
  wp_auto
  wp_apply wp_extAnyString as %s
  iapply HΦ
  itrivial

end proof

end net
end Perennial

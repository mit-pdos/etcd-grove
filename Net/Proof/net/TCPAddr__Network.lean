/-
The proof of `Net/Spec/net/TCPAddr__Network.lean`.
-/
module

public import Net.Spec.net.TCPAddr__Network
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

theorem TCPAddr.Network.wp_proof : TCPAddr.Network.spec (GF := GF) (hG := hG) := by
  intro a
  wp_start as -
  wp_auto
  iapply HΦ
  itrivial

end proof

end net
end Perennial

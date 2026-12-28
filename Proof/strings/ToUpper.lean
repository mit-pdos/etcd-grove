/-
`strings.ToUpper` of an ASCII string, from Perennial's proof of the real Go (`strings.wp_ToUpper`).
-/
module

public import Spec.strings.ToUpper
public import Perennial.Proof.strings.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.strings.Assumptions]

theorem strings.ToUpper.wp_proofAscii : strings.ToUpper.specAscii (GF := GF) (hG := hG) := by
  intro s h1 h2
  iintro %Φ #Hpkg HΦ
  wp_apply _root_.Perennial.strings.wp_ToUpper s h1 h2
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial

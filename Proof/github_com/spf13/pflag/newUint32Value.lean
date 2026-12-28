/-
`newUint32Value` (see its spec).
-/
module

public import Spec.github_com.spf13.pflag.newUint32Value

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode map

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.github_com.spf13.pflag.Assumptions]

theorem pflag.newUint32Value.wp_proof :
    pflag.newUint32Value.spec (GF := GF) (hG := hG) := by
  intro v p v0
  wp_start as Hp
  try wp_auto
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial

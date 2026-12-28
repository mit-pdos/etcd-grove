/-
`newStringSliceValue` (see its spec).
-/
module

public import Spec.github_com.spf13.pflag.newStringSliceValue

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

theorem pflag.newStringSliceValue.wp_proof :
    pflag.newStringSliceValue.spec (GF := GF) (hG := hG) := by
  intro sl p v0
  wp_start as Hp
  wp_auto
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial

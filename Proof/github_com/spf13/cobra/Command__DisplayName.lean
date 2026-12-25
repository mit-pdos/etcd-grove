/-
`Command.DisplayName` (see its spec).
-/
module

public import Spec.github_com.spf13.cobra.Command__DisplayName
public import Spec.github_com.spf13.cobra.Command__Name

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
variable [package_sem : _root_.Perennial.github_com.spf13.cobra.Assumptions]
variable [pflag_sem : _root_.Perennial.github_com.spf13.pflag.Assumptions]

theorem cobra.Command.DisplayName.wp_proof
    (wp_Name : cobra.Command.Name.spec (GF := GF) (hG := hG)) :
    cobra.Command.DisplayName.spec (GF := GF) (hG := hG) := by
  intro c v hv
  wp_start as Hc
  try wp_auto
  rw [hv.ann]
  try wp_auto
  wp_apply wp_Name c v $$ [$Hc] as %s Hc
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial

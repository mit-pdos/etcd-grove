/-
`stringSliceValue.String` (see its spec).
-/
module

public import Spec.github_com.spf13.pflag.stringSliceValue__String
public import Spec.github_com.spf13.pflag.writeAsCSV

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

theorem pflag.stringSliceValue.String.wp_proof
    (wp_writeAsCSV : pflag.writeAsCSV.spec (GF := GF) (hG := hG)) :
    pflag.stringSliceValue.String.spec (GF := GF) (hG := hG) := by
  intro q p sl vs dq b hv
  wp_start as ⟨Hq, Hp, Hs⟩
  try wp_auto
  wp_apply wp_writeAsCSV sl vs dq hv $$ [$Hs] as %s Hs
  try wp_auto
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial

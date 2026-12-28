/-
`FlagSet.VarP` (see its spec).
-/
module

public import Spec.github_com.spf13.pflag.FlagSet__VarP
public import Spec.github_com.spf13.pflag.FlagSet__VarPF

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

theorem pflag.FlagSet.VarP.wp_proof
    (wp_VarPF : pflag.FlagSet.VarPF.spec (GF := GF) (hG := hG)) :
    pflag.FlagSet.VarP.spec (GF := GF) (hG := hG) := by
  intro f names value name usage P hf
  wp_start as ⟨H, #Hstr, HP⟩
  try wp_auto
  wp_apply wp_VarPF f names value name usage P hf $$ [$H $HP] as %fl %v ⟨H, -, HP⟩
  · iexact Hstr
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial

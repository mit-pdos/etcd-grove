/-
`FlagSet.VarPF` (see its spec).
-/
module

public import Spec.github_com.spf13.pflag.FlagSet__VarPF
public import Spec.github_com.spf13.pflag.FlagSet__AddFlag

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

theorem pflag.FlagSet.VarPF.wp_proof
    (wp_AddFlag : pflag.FlagSet.AddFlag.spec (GF := GF) (hG := hG)) :
    pflag.FlagSet.VarPF.spec (GF := GF) (hG := hG) := by
  intro f names value name usage P hf
  wp_start as ⟨H, #Hstr, HP⟩
  try wp_auto
  unfold pflag.valueOk flag.valueText
  icases Hstr with ⟨%ii, %hii, #Hstr⟩
  subst hii
  try wp_auto
  wp_apply Hstr $$ HP as %text ⟨-, HP⟩
  try wp_auto
  wp_apply wp_AddFlag f _ names _ rfl hf $$ [$H $«$r0»] as ⟨H, Hfl⟩
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial

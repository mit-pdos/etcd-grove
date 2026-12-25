/-
`FlagSet.BoolVar` (see its spec).
-/
module

public import Spec.github_com.spf13.pflag.FlagSet__BoolVar
public import Spec.github_com.spf13.pflag.newBoolValue
public import Spec.github_com.spf13.pflag.boolValue__String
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

theorem pflag.FlagSet.BoolVar.wp_proof
    (wp_new : pflag.newBoolValue.spec (GF := GF) (hG := hG))
    (wp_String : pflag.boolValue.String.spec (GF := GF) (hG := hG))
    (wp_VarPF : pflag.FlagSet.VarPF.spec (GF := GF) (hG := hG)) :
    pflag.FlagSet.BoolVar.spec (GF := GF) (hG := hG) := by
  intro f names p name usage v v0 hf
  wp_start as ⟨H, Hp⟩
  try wp_auto
  wp_method_call
  wp_call
  try wp_auto
  wp_apply wp_new $$ [$Hp] as Hp
  try wp_auto
  wp_apply wp_VarPF f names (flag.ptrValue _root_.Perennial.github_com.spf13.pflag.boolValue.ty p) name usage iprop(p ↦ v) hf $$ [$H $Hp] as %fl %w ⟨H, Hfl, Hp⟩
  · iapply pflag.valueOk_ptr
    iintro !> %Φ Hp HΦ
    iapply wp_String p v $$ [Hp] HΦ
    iframe Hp Hpkg
  try wp_auto
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial

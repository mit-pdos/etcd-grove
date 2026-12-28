/-
`FlagSet.StringSliceVar` (see its spec).
-/
module

public import Spec.github_com.spf13.pflag.FlagSet__StringSliceVar
public import Spec.github_com.spf13.pflag.newStringSliceValue
public import Spec.github_com.spf13.pflag.stringSliceValue__String
public import Spec.github_com.spf13.pflag.FlagSet__VarP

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

theorem pflag.FlagSet.StringSliceVar.wp_proof
    (wp_new : pflag.newStringSliceValue.spec (GF := GF) (hG := hG))
    (wp_String : pflag.stringSliceValue.String.spec (GF := GF) (hG := hG))
    (wp_VarP : pflag.FlagSet.VarP.spec (GF := GF) (hG := hG)) :
    pflag.FlagSet.StringSliceVar.spec (GF := GF) (hG := hG) := by
  intro f names p name usage sl v0 vs dq hf hv
  wp_start as ⟨H, Hp, Hs⟩
  try wp_auto
  wp_apply wp_new sl p v0 $$ [$Hp] as %q ⟨Hq, Hp⟩
  wp_apply wp_VarP f names (flag.ptrValue _root_.Perennial.github_com.spf13.pflag.stringSliceValue.ty q) name usage
    iprop(q ↦ _root_.Perennial.github_com.spf13.pflag.stringSliceValue.mk p false ∗ p ↦ sl ∗ sl ↦*{dq} vs) hf $$ [$H Hq Hp Hs] as ⟨H, -, Hp, Hs⟩
  · isplitr
    · iapply pflag.valueOk_ptr
      iintro !> %Φ HP HΦ
      iapply wp_String q p sl vs dq false hv $$ [HP] HΦ
      iframe HP Hpkg
    · iframe
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial

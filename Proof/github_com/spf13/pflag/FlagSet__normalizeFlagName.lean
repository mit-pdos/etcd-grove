/-
`FlagSet.normalizeFlagName` (see its spec).
-/
module

public import Spec.github_com.spf13.pflag.FlagSet__normalizeFlagName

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

theorem pflag.FlagSet.normalizeFlagName.wp_proof :
    pflag.FlagSet.normalizeFlagName.spec (GF := GF) (hG := hG) := by
  intro f names name
  wp_start as H
  iunfold pflag.ownFlagSet at H
  icases H with ⟨%v, %fm, %fls, Hf, Hm, Hs, Hc, %h⟩
  try wp_auto
  wp_method_call
  wp_call
  try wp_auto
  rw [h.1]
  try wp_auto
  iapply HΦ
  iunfold pflag.ownFlagSet
  iexists _, fm, fls
  iframe Hf
  iframe Hm Hs Hc
  ipureintro; exact h

end proof

end EtcdGrove
end Perennial

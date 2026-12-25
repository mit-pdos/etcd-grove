/-
`NewFlagSet` (see its spec).
-/
module

public import Spec.github_com.spf13.pflag.NewFlagSet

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

theorem pflag.NewFlagSet.wp_proof :
    pflag.NewFlagSet.spec (GF := GF) (hG := hG) := by
  intro name eh
  wp_start
  try wp_auto
  ihave %hn := typedPointsto_not_null _ _ _ $$ «$r0»
  iapply HΦ
  isplitr
  · ipureintro; exact hn
  unfold pflag.ownFlagSet
  iexists _, ∅, []
  iframe «$r0»
  unfold flag.ownMapN
  isplitl
  · ileft; ipureintro; exact ⟨rfl, rfl⟩
  isplitl
  · iapply ownSlice_nil
  isplitl
  · iapply ownSliceCap_nil
  · ipureintro
    exact ⟨rfl, fun n => by simp⟩

end proof

end EtcdGrove
end Perennial

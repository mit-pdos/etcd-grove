/-
`Command.Name` (see its spec).
-/
module

public import Spec.github_com.spf13.cobra.Command__Name
public import Perennial.Proof.strings.Link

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

theorem cobra.Command.Name.wp_proof :
    cobra.Command.Name.spec (GF := GF) (hG := hG) := by
  intro c v
  wp_start as Hc
  try wp_auto
  wp_apply strings.wp_Index as %hlen
  have hb := internal.bytealg.index_bounds v.Use' go!" "
  have hl := hlen (by simp)
  simp only [List.length_cons, List.length_nil] at hb
  try wp_auto
  wp_if_destruct
  · have hf : 0 ≤ internal.bytealg.index v.Use' go!" " := by
      refine Classical.byContradiction fun h => ?_
      have e : internal.bytealg.index v.Use' go!" " = -1 := by omega
      exact absurd Hif (by rw [e]; decide)
    have hle := hb.2 hf
    rw [ite_eq_left (by refine ⟨?_, ?_, ?_⟩ <;> word)]
    try wp_auto
    iapply HΦ
    iframe
  · iapply HΦ
    iframe

end proof

end EtcdGrove
end Perennial

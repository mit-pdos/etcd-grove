/-
Proof of `Spec/github_com/Masterminds/semver/v3/containsOnly.lean` over the real code, over the specs of
`strings.IndexFunc` (Perennial's) and `strings.ContainsRune`.
-/
module

public import Spec.github_com.Masterminds.semver.v3.containsOnly
public import Spec.strings.ContainsRune
public import Perennial.Spec.strings.IndexFunc
public import Proof.github_com.Masterminds.semver.v3.StrictLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.Masterminds.semver.v3.Assumptions]

theorem semver.containsOnly.wp_proof
    (wp_IndexFunc : _root_.Perennial.strings.IndexFunc.spec (GF := GF) (hG := hG))
    (wp_ContainsRune : strings.ContainsRune.spec (GF := GF) (hG := hG)) :
    semver.containsOnly.spec (GF := GF) (hG := hG) := by
  intro s comp hc hl
  wp_start as -
  ihave #Hss : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  wp_auto
  wp_apply (wp_IndexFunc s _ (fun r => !decide (0 ≤ strings.indexRune comp r)) iprop(comp_ptr ↦ comp))
    $$ [comp] as ⟨%Hlt, comp⟩
  · iframe comp
    imodintro
    iintro %r %Ψ !> comp HΨ
    wp_auto
    wp_apply (wp_ContainsRune comp r hl)
    iapply HΨ
    iframe
  have hb := (strings.indexPred_bounds (fun r => !decide (0 ≤ strings.indexRune comp r)) s).1
  have hi := semver.indexPred_only hc s
  have e : (W64 (strings.indexPred (fun r => !decide (0 ≤ strings.indexRune comp r)) s) = W64 (-1)) ↔
      ∀ b ∈ s, b ∈ comp := by
    rw [← hi]
    constructor
    · intro h
      have := congrArg sint.Z h
      revert this; word
    · intro h; rw [h]
  simp only [e]
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial

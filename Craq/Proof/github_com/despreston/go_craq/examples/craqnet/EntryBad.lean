/- Lean-first (no Rocq counterpart).

The four entry points on a malformed deployment, or an index that is no machine's: each returns at
once (`Orch.wp_proofBad`, `Client.wp_proofBad`, `Coordinator.wp_proofBad`, `Node.wp_proofBad`), from
`WellFormed`'s spec.
-/
module

public import Craq.Spec.github_com.despreston.go_craq.examples.craqnet.Orch
public import Craq.Spec.github_com.despreston.go_craq.examples.craqnet.Client
public import Craq.Spec.github_com.despreston.go_craq.examples.craqnet.Coordinator
public import Craq.Spec.github_com.despreston.go_craq.examples.craqnet.Node
public import Craq.Spec.github_com.despreston.go_craq.examples.craqnet.WellFormed

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.despreston.go_craq.examples.craqnet

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : github_com.despreston.go_craq.examples.craqnet.Assumptions]
variable [store.Assumptions] [store.kv.Assumptions] [transport.Assumptions]
variable [transport.netrpc.Assumptions] [node.Assumptions] [coordinator.Assumptions]
variable [net.rpc.Assumptions] [π : NetProtoGS]

/-- The deployment's slices' lengths. -/
theorem deployRepr_lens (v : Deployment) (D : craq_dist.Deployment) :
    craq_dist.deployRepr (GF := GF) v D ⊢
      ⌜D.nn = sint.nat v.Nodes'.len ∧ 0 ≤ sint.Z v.Nodes'.len ∧
        D.nc = sint.nat v.Clients'.len ∧ 0 ≤ sint.Z v.Clients'.len⌝ := by
  iintro #H
  iunfold craq_dist.deployRepr at H
  icases H with ⟨-, #Hn, #Hc⟩
  ihave %Hln := ownSlice_len _ _ _ $$ Hn
  ihave %Hlc := ownSlice_len _ _ _ $$ Hc
  rw [List.length_map] at Hln Hlc
  ipureintro
  exact ⟨Hln.1, Hln.2, Hlc.1, Hlc.2⟩

theorem Orch.wp_proofBad (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG)) :
    Orch.specBad (GF := GF) (hG := hG) := by
  intro v D hD
  wp_start as #Hrepr
  wp_auto
  wp_apply wp_WellFormed v D $$ [Hrepr]
  · iframe #
  rw [decide_eq_false hD]
  wp_auto
  iapply HΦ
  itrivial

theorem Coordinator.wp_proofBad (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG)) :
    Coordinator.specBad (GF := GF) (hG := hG) := by
  intro v D hD
  wp_start as #Hrepr
  wp_auto
  wp_apply wp_WellFormed v D $$ [Hrepr]
  · iframe #
  rw [decide_eq_false hD]
  wp_auto
  iapply HΦ
  itrivial

theorem Client.wp_proofBad (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG)) :
    Client.specBad (GF := GF) (hG := hG) := by
  intro v D c hbad
  wp_start as #Hrepr
  ihave %Hlen := deployRepr_lens v D $$ Hrepr
  wp_auto
  wp_apply wp_WellFormed v D $$ [Hrepr]
  · iframe #
  by_cases hD : D.WF
  · have hc : D.nc ≤ uint.nat c := hbad.resolve_left (fun h => h hD)
    rw [decide_eq_true hD]
    wp_auto
    repeat' wp_if_destruct
    all_goals first
      | (iapply HΦ; itrivial)
      | (exfalso; simp only [craq_dist.Deployment.nc] at *; word)
  · rw [decide_eq_false hD]
    wp_auto
    iapply HΦ
    itrivial

theorem Node.wp_proofBad (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG)) :
    Node.specBad (GF := GF) (hG := hG) := by
  intro v D i hbad
  wp_start as #Hrepr
  ihave %Hlen := deployRepr_lens v D $$ Hrepr
  wp_auto
  wp_apply wp_WellFormed v D $$ [Hrepr]
  · iframe #
  by_cases hD : D.WF
  · have hi : D.nn ≤ uint.nat i := hbad.resolve_left (fun h => h hD)
    rw [decide_eq_true hD]
    wp_auto
    repeat' wp_if_destruct
    all_goals first
      | (iapply HΦ; itrivial)
      | (exfalso; simp only [craq_dist.Deployment.nn] at *; word)
  · rw [decide_eq_false hD]
    wp_auto
    iapply HΦ
    itrivial

end proof

end github_com.despreston.go_craq.examples.craqnet
end Perennial

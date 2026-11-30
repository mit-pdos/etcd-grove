/- Lean-first (no Rocq counterpart).

Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/k8s/dist/NodeDeployment.lean` (K12 S4): `WellFormed`, then
Go's `d.Node(n)` and `d.Workload(j)` inline (`Deployment.nodeOf`), `NodeMain` at the machine's share.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.NodeDeployment
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.Deployment__Node
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.NodeMain
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.WellFormed
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Deployment__Endpoints

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProofMode Net k8s client etcd_dist
open github_com.mit_pdos.etcd_grove.examples.k8s

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : dist.Assumptions]

theorem NodeDeployment.wp_proof (sN : Workload → w64 → List GoString → List GoString → IProp GF)
    (cN : w64 → List GoString → List GoString → IProp GF)
    (hWF : WellFormed.spec (GF := GF) (hG := hG))
    (hEp : etcd_dist.Deployment.Endpoints.spec (GF := GF) (hG := hG))
    (hNode : Deployment.Node.spec (GF := GF) (hG := hG))
    (hNM : NodeMain.spec (GF := GF) (hG := hG) sN cN) :
    NodeDeployment.spec (GF := GF) (hG := hG) sN cN := by
  intro π v d n hf
  wp_start as ⟨Htok, #Hd, Hsh⟩
  wp_auto
  wp_apply (hWF v d hf) as %err %Herr
  · iframe #
  cases err with
  | ok i =>
    wp_auto
    iapply HΦ; all_goals itrivial
  | nil =>
    have hwf := Herr rfl
    ispecialize Hsh $$ %hwf
    iunfold deploymentRepr at Hd
    icases Hd with ⟨#Hc, %Hsw, %Hcw, #Hsa, #Hca⟩
    wp_auto
    wp_method_call; wp_call; wp_auto
    wp_apply (hNode v d n Hsw Hcw) as %j %c %ok %Hn
    cases ok
    · wp_auto
      iapply HΦ; all_goals itrivial
    simp only [↓reduceIte] at Hn
    have hj : j = W64 0 ∨ j = W64 1 := by
      unfold Deployment.nodeOf at Hn
      repeat' (split at Hn)
      all_goals (simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at Hn)
      · exact .inl Hn.1.symm
      · exact .inr Hn.1.symm
    irevert Hsh
    rw [nodeShareK, Hn]
    simp only
    iintro Hsh
    wp_auto
    wp_method_call; wp_call; wp_auto
    wp_method_call; wp_call; wp_auto
    rcases hj with rfl | rfl
    · irevert Hsh
      simp only [↓reduceIte]
      iintro Hsh
      wp_if_destruct
      · wp_method_call; wp_call; wp_auto
        wp_apply (hEp v.Cluster' d.cluster) as %eps Heps
        · iframe #
        imod ownSlice_persist _ _ _ $$ Heps with #Heps
        rw [Hsw]
        wp_apply (hNM d.storeW c v.StoreAddrs' eps d.storeAddrs d.eps (wlPureK_store hwf)) $$ [Htok Hsh]
        · iframe #
          iframe
          unfold Deployment.eps
          iexact Heps
        iapply HΦ; all_goals itrivial
      · contradiction
    · irevert Hsh
      simp only [w1_ne_w0, ↓reduceIte]
      iintro Hsh
      wp_if_destruct
      · exact Hif.elim
      · wp_method_call; wp_call; wp_auto
        wp_apply (hEp v.Cluster' d.cluster) as %eps Heps
        · iframe #
        imod ownSlice_persist _ _ _ $$ Heps with #Heps
        rw [Hcw]
        wp_apply (hNM d.compW c v.CompAddrs' eps d.compAddrs d.eps (wlPureK_comp hwf)) $$ [Htok Hsh]
        · iframe #
          iframe
          unfold Deployment.eps
          iexact Heps
        iapply HΦ; all_goals itrivial

end proof

end k8s_dist
end EtcdGrove
end Perennial

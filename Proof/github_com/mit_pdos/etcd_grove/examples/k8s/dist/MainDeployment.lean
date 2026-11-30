/- Lean-first (no Rocq counterpart).

Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/k8s/dist/MainDeployment.lean` (K12 S4): `WellFormed`, then
Go's `d.Workload(j)` inline (workload `j`'s share `orchShareK`), `MainReady` over the members' endpoints.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.MainDeployment
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.MainReady
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.WellFormed
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.ended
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

set_option hygiene false in
/-- An `ended(...)` return: the post is `True`. -/
local macro "end_exit" : tactic =>
  `(tactic| (wp_apply hEnd as %r -; (try wp_auto); iapply HΦ; all_goals itrivial))

theorem MainDeployment.wp_proof (cO : List GoString → IProp GF)
    (hWF : WellFormed.spec (GF := GF) (hG := hG))
    (hEp : etcd_dist.Deployment.Endpoints.spec (GF := GF) (hG := hG))
    (hEnd : ended.spec (GF := GF) (hG := hG))
    (hMR : MainReady.spec (GF := GF) (hG := hG) cO) :
    MainDeployment.spec (GF := GF) (hG := hG) cO := by
  intro π v d j obs hf hm
  wp_start as ⟨Htok, #Hd, Hobs, Hsh⟩
  wp_auto
  wp_apply (hWF v d hf) as %err %Herr
  · iframe #
  cases err with
  | ok i =>
    wp_auto
    end_exit
  | nil =>
    have hwf := Herr rfl
    ispecialize Hsh $$ %hwf
    iunfold deploymentRepr at Hd
    icases Hd with ⟨#Hc, %Hsw, %Hcw, #Hsa, #Hca⟩
    wp_auto
    wp_method_call; wp_call; wp_auto
    wp_method_call; wp_call; wp_auto
    wp_if_destruct
    · irevert Hsh
      simp only [orchShareK, ↓reduceIte]
      iintro Hsh
      wp_method_call; wp_call; wp_auto
      wp_apply (hEp v.Cluster' d.cluster) as %eps Heps
      · iframe #
      imod ownSlice_persist _ _ _ $$ Heps with #Heps
      rw [Hsw]
      wp_apply (hMR d.storeW eps v.StoreAddrs' d.eps d.storeAddrs obs (wlPureK_store hwf) (eps_plain hwf) hm) $$ [Htok Hobs Hsh] as %r -
      · iframe #
        iframe
        unfold Deployment.eps
        iexact Heps
      iapply HΦ; all_goals itrivial
    wp_if_destruct
    · irevert Hsh
      simp only [orchShareK, w1_ne_w0, ↓reduceIte]
      iintro Hsh
      wp_method_call; wp_call; wp_auto
      wp_apply (hEp v.Cluster' d.cluster) as %eps Heps
      · iframe #
      imod ownSlice_persist _ _ _ $$ Heps with #Heps
      rw [Hcw]
      wp_apply (hMR d.compW eps v.CompAddrs' d.eps d.compAddrs obs (wlPureK_comp hwf) (eps_plain hwf) hm) $$ [Htok Hobs Hsh] as %r -
      · iframe #
        iframe
        unfold Deployment.eps
        iexact Heps
      iapply HΦ; all_goals itrivial
    end_exit

end proof

end k8s_dist
end EtcdGrove
end Perennial

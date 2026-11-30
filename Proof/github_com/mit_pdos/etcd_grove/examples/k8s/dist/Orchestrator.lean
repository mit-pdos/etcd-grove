/- Lean-first (no Rocq counterpart).

Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/k8s/dist/Orchestrator.lean` (K12 S4): `MainDeployment` with
the observer `Observer{Ready: func() {}}` (`storeObsOk`: its `Ready` returns, no `History`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.Orchestrator
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.MainDeployment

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

theorem Orchestrator.wp_proof (cO : List GoString → IProp GF)
    (hMD : MainDeployment.spec (GF := GF) (hG := hG) cO) :
    Orchestrator.spec (GF := GF) (hG := hG) cO := by
  intro π v d j hf hm
  wp_start as ⟨Htok, #Hd, Hsh⟩
  wp_auto
  wp_func_lits
  wp_auto
  wp_apply (hMD v d j _ hf hm) $$ [Htok Hsh] as %r -
  · iframe
    iframe #
    iunfold storeObsOk
    isplitl
    · iintro %Ψ' !> _ HΨ
      simp only
      wp_auto
      iapply HΨ
      all_goals itrivial
    · ileft
      ipureintro
      rfl
  iapply HΦ
  all_goals itrivial

end proof

end k8s_dist
end EtcdGrove
end Perennial

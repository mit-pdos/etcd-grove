/- Lean-first (no Rocq counterpart).

`AddrCount(w)`'s proof (`Spec/github_com/mit_pdos/etcd_grove/examples/k8s/dist/AddrCount.lean`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.AddrCount
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.storeClients
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.NodeCount
@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.k8s

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : dist.Assumptions]

theorem AddrCount.wp_proof
    (hStore : storeClients.spec (GF := GF) (hG := hG))
    (hNode : NodeCount.spec (GF := GF) (hG := hG)) :
    AddrCount.spec (GF := GF) (hG := hG) := by
  intro w
  wp_start
  wp_auto
  unfold distAddrCount
  by_cases h0 : w.Kind' = W64 0
  · simp only [h0, decide_true, ↓reduceIte]
    wp_auto
    wp_apply hStore
    try wp_auto
    wp_end
  simp only [h0, decide_false, ↓reduceIte]
  wp_auto
  wp_apply hNode
  try wp_auto
  wp_end

end proof

end k8s_dist
end EtcdGrove
end Perennial

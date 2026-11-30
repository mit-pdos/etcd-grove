/- Lean-first (no Rocq counterpart).

`storeClients(w)`'s proof (`Spec/github_com/mit_pdos/etcd_grove/examples/k8s/dist/storeClients.lean`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.storeClients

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

theorem storeClients.wp_proof :
    storeClients.spec (GF := GF) (hG := hG) := by
  intro w
  wp_start
  wp_auto
  wp_end

end proof

end k8s_dist
end EtcdGrove
end Perennial

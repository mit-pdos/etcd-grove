/- Lean-first (no Rocq counterpart); #102 item 15, 2026-12-24. The proof of `kubeRefused`: its two comparisons. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.kubeRefused

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.cache.v3
open etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open mvcc (findKey)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

set_option maxHeartbeats 1600000 in
theorem kubeRefused.wp_proof : kubeRefused.spec (GF := GF) (hG := hG) := by
  intro l o rev ho
  wp_start as #Hkv
  cases o with
  | none =>
    iunfold kubernetes.kvOut at Hkv
    icases Hkv with %Hl
    subst Hl
    simp only at ho
    wp_auto
    rw [decide_eq_false ho]
    wp_auto
    iapply HΦ
    itrivial
  | some v =>
    simp only at ho
    iunfold kubernetes.kvOut at Hkv
    icases Hkv with ⟨%Hl, #Hkv⟩
    iunfold txn.kvIs at Hkv
    icases Hkv with ⟨%ks, %vs, -, -, -, #Hm, -⟩
    wp_auto
    rw [decide_eq_false Hl]
    wp_auto
    rw [decide_eq_false Hl]
    wp_auto
    rw [decide_eq_false (by omega : ¬ sint.Z v.modRev ≤ sint.Z rev)]
    wp_auto
    iapply HΦ
    itrivial

end proof

end etcd_dist_client
end EtcdGrove
end Perennial

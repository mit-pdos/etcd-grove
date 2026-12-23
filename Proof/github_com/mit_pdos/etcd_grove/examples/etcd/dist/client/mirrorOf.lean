/- Lean-first (no Rocq counterpart); #102 item 8, 2026-12-22. The proof of `mirrorOf`: its loads. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.mirrorOf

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

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

theorem mirrorOf.wp_proof : mirrorOf.spec (GF := GF) (hG := hG) := by
  intro l kv
  wp_start as #Hkv
  iunfold kvValAt at Hkv
  icases Hkv with ⟨%ks, %vs, -, -, #Hc, #Hm, #Hver, #Hv, #Hvs, #Hl⟩
  wp_auto
  wp_apply wp_bytes_to_string vs kv.value DFrac.discard $$ [Hvs] as -
  · iframe #
  (try wp_auto)
  isimp only [mkvOf] at HΦ
  iapply HΦ
  itrivial

end proof

end etcd_dist_client
end EtcdGrove
end Perennial

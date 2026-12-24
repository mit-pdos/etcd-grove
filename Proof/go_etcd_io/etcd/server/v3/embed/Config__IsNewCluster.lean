/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/Config__IsNewCluster.lean`: one comparison. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.Config__IsNewCluster

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

-- The proof only reads the configuration, at any fraction: without the store instances the load ones are found.
attribute [-instance] go_etcd_io.etcd.server.v3.embed.Config.Config_access_store_ClusterState

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

theorem embed.Config.IsNewCluster.wp_proof :
    embed.Config.IsNewCluster.spec (GF := GF) (hG := hG) := by
  intro p dq c
  wp_start as Hc
  wp_auto
  iapply HΦ
  iexact Hc

end proof

end EtcdGrove
end Perennial

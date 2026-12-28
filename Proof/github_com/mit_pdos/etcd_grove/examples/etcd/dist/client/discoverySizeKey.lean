/- Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/client/discoverySizeKey.lean`. Lean-first (no Rocq counterpart). -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.discoverySizeKey

@[expose] public section

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

theorem discoverySizeKey.wp_proof : discoverySizeKey.spec (GF := GF) (hG := hG) := by
  intro token
  wp_start as -
  wp_auto
  iapply HΦ
  ipureintro
  rfl

end proof

end etcd_dist_client
end EtcdGrove
end Perennial

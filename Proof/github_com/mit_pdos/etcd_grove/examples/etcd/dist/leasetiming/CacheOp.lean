/-
Lean-first (no Rocq counterpart).

The proof of `CacheOp.spec` (`Spec/.../leasetiming/CacheOp.lean`), a cache machine's operation at the fixed slot update `ltUpd`
(`Ghost.lean`): **`sorry`**. It waits on the invariant's KV half (`ltInvKV`: the KV state, R1, R2) and the lost-write
alternative's resource (`ltLostWrite`, R1's pending token), both `True` until the KV ruling (#90).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.CacheOp

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Net client etcd_dist
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]

theorem CacheOp.wp_proof : CacheOp.spec (GF := GF) (hG := hG) := by
  sorry

end proof

end leasetiming
end EtcdGrove
end Perennial

/-
Lean-first (no Rocq counterpart).

# `SeedShared` linked (K8-31)

`wp_SeedShared`: `SeedShared.wp_proof` over the k8s etcd3 driver's linked specs (`Link.lean`) and the client's
`kv.Put` (`client.v3.kv.wp_Put`). Here, not in the generated `Link.lean`: its spec is over the net extension
(`[HasExt netExt]`, `kvClientAt`), which `Link.lean`'s sections do not take (as `k8s/dist/EtcdClientDistLinked.lean`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.SeedShared
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Link

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_etcd3

open Iris

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [NaInvG GF]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem wp_SeedShared [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] : SeedShared.spec (GF := GF) (hG := hG) := fun {_} =>
  SeedShared.wp_proof wp_splitKey wp_storeKey wp_encodeV0 wp_setItem client.v3.kv.wp_Put

end linked

end k8s_etcd3
end EtcdGrove
end Perennial

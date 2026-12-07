/- Lean-first (no Rocq counterpart).

`CacheOp(sys, input)` (`examples/etcd/dist/leasetiming`): a cache machine's operation, as `remote`'s far operation
(`svcOp`) of the machines' service `ltSvc (ltUpd γ Γ)`, at the fixed slot update `ltUpd` (`Ghost.lean`). For start
names `γ`, a view `Γ` meeting the client laws' premises (`ltViewOk`), the machines' invariant `ltInv γ Γ` and a
client `cl` of `Γ` (`ltClient`), after an update, some
resource `tok` of the cache's system (`cacheRes`'s, with the node's invariant's fragments: to be defined with the
proof) such that `CacheOp` is the service's operation over `tok`, and `Node`'s fresh cache with the level token is
`tok` of the boxed cache. Its proof is `sorry` (`Proof/.../CacheOp.lean`): it waits on the invariant's KV half
(`ltInvKV`, blocked, #90) and the lost-write alternative's resource (`ltLostWrite`); `Node`'s proof takes it as a
callee spec (`NodeSvc.lean`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.NodeDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Net client etcd_dist
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]

/-- See the file header. -/
abbrev CacheOp.spec : Prop :=
  ∀ (γ : LtNames) (Γ : DistView) (a : GoString) (eps : List GoString) (V : WEnv GF) (cl : Loc),
  ltViewOk Γ →
  isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming ∗
      ltInv (Gg := hG.goose_globalGS) γ Γ ∗ ltClient Γ eps V cl ⊢
    |={⊤}=> ∃ tok : GoInterface → IProp GF,
      svcOp (ltSvc (ltUpd (Gg := hG.goose_globalGS) γ Γ)).toRSvc a tok
        (functions github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.CacheOp []) ∗
      (∀ (c : Loc) (m : GoMap), levelTok 0 -∗ newCacheAt cl c m -∗
        tok (interface.mkOk (go.GoType.PointerType
          github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.cache.ty) #c))

end spec

end leasetiming
end EtcdGrove
end Perennial

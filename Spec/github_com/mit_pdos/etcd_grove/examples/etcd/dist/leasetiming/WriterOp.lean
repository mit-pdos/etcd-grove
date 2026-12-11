/- Lean-first (no Rocq counterpart).

`WriterOp(sys, input)` (`examples/etcd/dist/leasetiming`): a writer machine's operation, as `remote`'s far operation
(`svcOp`) of the machines' service `ltSvc (upd Γ)`, at the slot update `upd` (a parameter: `NodeDefs.lean`), with the node side's share `N Γ` (`ltNodePre`'s; class T's
`ltNodeShare γ`, `NodeInv.lean`). As
`CacheOp.spec`: for a view meeting the premises and a client `cl` of it, after an update, some resource `tok` of the
writer's system (its client's KV facts, with the node's invariant's fragments) such that `WriterOp` is the service's
operation over `tok`, and the boxed client with the level token is `tok` of it. No proof: it waits on the node's
invariant (blocked, #90); `Node`'s proof takes it as a callee spec (`NodeSvc.lean`).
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
abbrev WriterOp.spec (upd : LtUpd GF) (N : DistView → IProp GF) : Prop :=
  ∀ (Γ : DistView) (a : GoString) (eps : List GoString) (V : WEnv GF) (cl : Loc),
  ltViewOk Γ →
  isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming ∗
      ltClient Γ eps V cl ∗ N Γ ⊢
    |={⊤}=> ∃ tok : GoInterface → IProp GF,
      svcOp (ltSvc (upd Γ)).toRSvc a tok
        (functions github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.WriterOp []) ∗
      (levelTok 0 -∗ tok (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.Client.ty) #cl))

end spec

end leasetiming
end EtcdGrove
end Perennial

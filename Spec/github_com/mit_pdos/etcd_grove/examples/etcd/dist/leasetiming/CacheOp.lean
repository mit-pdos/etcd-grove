/- Lean-first (no Rocq counterpart).

`CacheOp(sys, input)` (`examples/etcd/dist/leasetiming`): a cache machine's operation, as `remote`'s far operation
(`svcOp`) of the machines' service `ltSvc (upd Γ)`, at the slot update `upd` (a parameter: `NodeDefs.lean`), with the node side's share `N Γ` (`ltNodePre`'s; class T's
`ltNodeShare γ`, `NodeInv.lean`). For a
view `Γ` meeting the client laws' premises (`ltViewOk`) and a client `cl` of it (`ltClient`), after an update, some
resource `tok` of the cache's system (`cacheRes`'s, with the node's invariant's fragments: to be defined with the
proof) such that `CacheOp` is the service's operation over `tok`, and `Node`'s fresh cache with the level token is
`tok` of the boxed cache. Proved (`Proof/.../leasetiming/CacheOp.lean`) at class T's `ltUpd γ ltEop` and
`ltNodeShare γ`; `Node`'s proof takes it as a callee spec (`NodeSvc.lean`). The view's clock
mirrors the clock extension's (`clockTieInv Γ.kv`, persistent, beside the share: ledger 2026-12-10, "the clock tie is a
mirror invariant") and the clock meets S3 (`ClockStepSat ReadingCond`): the cache's `get` and `put` take both, `renew`
S3 (ledger 2026-12-09, "the cache's `renew`/`release` answer an empty value; `CacheOp.spec` and `Node.specSvc` take
the clock tie and S3").
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.NodeDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.ClockTie

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Net client etcd_dist Clock
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]

/-- See the file header. -/
abbrev CacheOp.spec (upd : LtUpd GF) (N : DistView → IProp GF) : Prop :=
  ∀ (Γ : DistView) (a : GoString) (eps : List GoString) (V : WEnv GF) (cl : Loc),
  ltViewOk Γ →
  ClockStepSat ReadingCond →
  isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming ∗
      ltClient Γ eps V cl ∗ N Γ ∗ clockTieInv Γ.kv ⊢
    |={⊤}=> ∃ tok : GoInterface → IProp GF,
      svcOp (ltSvc (upd Γ)).toRSvc a tok
        (functions github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.CacheOp []) ∗
      (∀ (c : Loc) (m : GoMap), levelTok 0 -∗ newCacheAt cl c m -∗
        tok (interface.mkOk (go.GoType.PointerType
          github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.cache.ty) #c))

end spec

end leasetiming
end EtcdGrove
end Perennial

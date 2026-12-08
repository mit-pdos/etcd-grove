/- Lean-first (no Rocq counterpart).

`(*cache).release(in)` (`examples/etcd/dist/leasetiming`): the cache's Release, lease side. On the cache's resource
(`cacheRes`), it drops the entry's ownership, then revokes its lease (`revoke.law`), handing the law the entry's revoke
right; the resource is kept (the entry, no longer owned, holds no right). Its output is not constrained (the register
model ignores a Release). The caller supplies the revocation's KV update for every lease, `□ kvAu1 Γ.kv (kvOpStep
(.leaseRevoke L)) Q`: **blocked** (client KV updates unsatisfiable at auth off/`.revocable`, #90); it is to come from
the workload's invariant's KV half (R2: the owner dropped ownership before its `Revoke`). The cluster is auth off, in
the revocable lease mode, with distinct lessor names.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.CacheDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Net client etcd_dist go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [esrv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- See the file header. -/
abbrev cache.release.spec : Prop :=
  ∀ [π : NetProtoGS] (c : Loc) (Γ : DistView) (x : Input) (Q : w64 → KVState → IProp GF),
  Γ.kv.lm = .revocable →
  Γ.auth = false →
  (∀ a b : w64, Γ.ls a = Γ.ls b → a = b) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming ∗
      levelTok 0 ∗ cacheRes Γ c ∗ □ (∀ L : w64, kvAu1 Γ.kv (kvOpStep (.leaseRevoke L)) (Q L)) }}
    (App (Val (c @!! go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.cache.ty
      @!! go!"release")) (Val #x))
  {{ (o : Output), RET #o; levelTok 0 ∗ cacheRes Γ c }}

end spec

end leasetiming
end EtcdGrove
end Perennial

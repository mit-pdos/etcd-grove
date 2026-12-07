/- Lean-first (no Rocq counterpart).

`(*cache).renew(in)` (`examples/etcd/dist/leasetiming`): the cache's Renew, lease side. On the cache's resource
(`cacheRes`, lease side), it returns with the resource kept, and never panics: assertion 2's "the lease is gone before
the cache's deadline" is unreachable (the triple says so). Its output is not constrained: the register model ignores a
Renew (`step` does nothing on a kind other than Get and Put). The cluster is auth off, in the revocable lease mode, with
distinct lessor names (the lease laws' premises).

How the proof goes (`Proof/.../leasetiming/cache__renew.lean`; `notes/lease-timing-scw-proof.md`, "Phase 8"):
`t0 := time.Now()` at real time `τ0` with the entry's anchor as the clock bound (`realTimeLb τ0`, the reading noted);
`KeepAliveOnce` (`keepAliveOnce.law` at `τ0` and the entry's grant `g`, its right lent and returned). On TTL `≤ 0`,
`grantEnded` with the right gives `realTimeLb X` for the entry's promise `X`; the `time.Now()` after it reads at `τ' ≥ X`,
and the pairwise drift from the entry's anchor with `deadlineOk` puts the reading at or past the deadline, so
`Before` is false. On TTL `> 0`, `guaranteed`'s deadline from the anchor `t0` is covered by the new promise
`promiseUntil τ0 t` (`deadlineOk`: the margin `22.2223% ≥ 2ρ/(1+ρ)`); the entry keeps the later of the two deadlines.
The `ctx` premise `errors.AsTarget` is `ctx.spec`'s.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.CacheDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Net client etcd_dist github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [esrv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- See the file header. -/
abbrev cache.renew.spec : Prop :=
  ∀ [π : NetProtoGS] (c : Loc) (Γ : DistView) (x : Input),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  Γ.kv.lm = .revocable →
  Γ.auth = false →
  (∀ a b : w64, Γ.ls a = Γ.ls b → a = b) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming ∗
      levelTok 0 ∗ cacheRes Γ c }}
    (App (Val (c @!! go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.cache.ty
      @!! go!"renew")) (Val #x))
  {{ (o : Output), RET #o; levelTok 0 ∗ cacheRes Γ c }}

end spec

end leasetiming
end EtcdGrove
end Perennial

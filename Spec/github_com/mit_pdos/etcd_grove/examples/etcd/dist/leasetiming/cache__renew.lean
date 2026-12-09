/- Lean-first (no Rocq counterpart).

`(*cache).renew(in)` (`examples/etcd/dist/leasetiming`): the cache's Renew, lease side. On the cache's resource
(`cacheRes`, lease side), it returns with the resource kept, and never panics: assertion 2's "the lease is gone before
the cache's deadline" is unreachable (the triple says so). Its output is not constrained: the register model ignores a
Renew (`step` does nothing on a kind other than Get and Put). The cluster is auth off, in the revocable lease mode, with
distinct lessor names (the lease laws' premises).

How the proof goes (`notes/lease-timing-scw-proof.md`, "The node side"): `t0 := time.Now()` at real time `τ0`
(`time.Now.atomicSpec`, `realTimeLb τ0`); `KeepAliveOnce` (`keepAliveOnce.law` at `τ0` and the entry's grant `g`); on
TTL `≤ 0` the entry's revoke right gives `□ ∀ X, validUntil Γ L g X -∗ realTimeLb X` (`grantEnded`), so the entry's
promise `X` has passed; the `time.Now()`
after it reads at `τ' ≥ X`, and the pairwise drift from the entry's anchor with `deadlineOk` gives `mono' ≥ deadline`,
so `Before` is false. On TTL `> 0`, the new promise with `guaranteed`'s deadline and the anchor `t0`, when the renewed
grant is the entry's own (`g' = g`); when it is a later grant of the id, the entry's own has ended and its key is
another client's: the re-grant hazard, open (`notes/lease-timing-scw-proof.md`, "Per-grant rights"). Not provable yet:
S3's pairwise drift at a read, `Time.Add`'s monotonic spec (`guaranteed`), and the translation's `(*Client).KeepAliveOnce`
(the etcd project's goose filter names neither `Client.KeepAliveOnce` nor `lessor.KeepAliveOnce`). (2026-12-09) The
panic's refutation compares the expiry with the cache's clock read: the spec takes the clock tie `clockTie Γ.kv` and S3
(`ClockStepSat ReadingCond`) as premises (ledger 2026-12-09, "the cache's specs take the clock tie and S3").
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.CacheDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.ClockTie

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Net client etcd_dist Clock github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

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
abbrev cache.renew.spec : Prop :=
  ∀ [π : NetProtoGS] (γ : LtNames) (c : Loc) (Γ : DistView) (x : Input),
  Γ.kv.lm = .revocable →
  Γ.auth = false →
  (∀ a b : w64, Γ.ls a = Γ.ls b → a = b) →
  clockTie (hG := hG) Γ.kv →
  ClockStepSat ReadingCond →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming ∗
      levelTok 0 ∗ cacheRes γ Γ c }}
    (App (Val (c @!! go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.cache.ty
      @!! go!"renew")) (Val #x))
  {{ (o : Output), RET #o; levelTok 0 ∗ cacheRes γ Γ c }}

end spec

end leasetiming
end EtcdGrove
end Perennial

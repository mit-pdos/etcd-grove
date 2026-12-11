/- Lean-first (no Rocq counterpart).

`(*cache).get(in)` (`examples/etcd/dist/leasetiming`): the cache's Get. On the cache's resource (`cacheRes`) and the
slot update of a Get (`ltUpd γ ltEop i Φ`, persistent: a read), it returns with the resource kept and either `Φ` of its
output or the unknown output (`svcOp`'s two arms; the unknown output on an error of `Grant` or `Txn`). Never panics.

How the proof goes (`notes/lease-timing-scw-proof.md`, Phase 5, "Session 8"):
- an owned entry read before its deadline (`time.Now().Before(e.deadline)`) is the cached read: the clock's read update
  (`time.Now.atomicSpec`) fires `ltNode_cachedRead` at real time `τ < X` (the deadline's `deadlineOk` and S3's drift
  between the anchor and the reading), the expiry branch refuted under the clock tie's mirror (`clockTieInv`);
- otherwise the acquisition: `Grant` (`grantPromise.law` at `oτ = some τ0`, `τ0` the real time of `t0`'s reading:
  `revokeTok Γ L 0`, `grantedOnce Γ L`, `validUntil Γ L 0 (promiseUntil τ0 ttl)`), then the Txn
  `If(CreateRevision(k/own) = 0).Then(Put(k/own, "", WithLease(L)), Get(k)).Else(Get(k))` at `ltNode_acqAu` (the slot
  update at the key's value, `acqOut`; R2's element when the guard held and `L` was live), then `guaranteed(t0, TTL)`
  for the new deadline (`deadlineOk` from `t0`'s anchor).

Premises: the client laws' view (`ltViewOk`) and S3 (`ClockStepSat ReadingCond`) (ledger 2026-12-09, "the cache's
specs take the clock tie and S3"); the precondition holds the clock tie's mirror `clockTieInv Γ.kv` (persistent; ledger
2026-12-10, "the clock tie is a mirror invariant": coordinator-E #84 7577991271, allocated at the start,
`clusterStartDC_tie`, and carried by the node's share `ltNodeShare`).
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
abbrev cache.get.spec : Prop :=
  ∀ [π : NetProtoGS] (γ : LtNames) (c : Loc) (Γ : DistView) (i : Input) (Φ : Output → IProp GF),
  ltViewOk Γ →
  ClockStepSat ReadingCond →
  i.Kind' = W64 0 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming ∗
      levelTok 0 ∗ cacheRes γ Γ c ∗ ltUpd γ ltEop i Φ ∗ clockTieInv Γ.kv }}
    (App (Val (c @!! go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.cache.ty
      @!! go!"get")) (Val #i))
  {{ (o : Output), RET #o; levelTok 0 ∗ cacheRes γ Γ c ∗ (Φ o ∨ ⌜o = unkOutput⌝) }}

end spec

end leasetiming
end EtcdGrove
end Perennial

/- Lean-first (no Rocq counterpart).

`(*cache).put(in)` (`examples/etcd/dist/leasetiming`): the cache's Put, the owner's guarded write. On the cache's
resource (`cacheRes`) and the slot update of a Put (`ltUpd γ ltEop i Φ`), it returns with the resource kept and either
`Φ` of its output or the unknown output (`svcOp`'s two arms; the unknown output on an error of `Txn`). Never panics:
assertion 2's "the ownership key lost its lease before the cache's deadline" is unreachable (the triple says so).

How the proof goes (`notes/lease-timing-scw-proof.md`, Phase 5, "Session 8"):
- an entry not owned: the zero output, the slot update fired at once (`ltNode_fireKeep`);
- an owned entry: the Txn `If(LeaseValue(k/own) = L).Then(Put(k, v)).Else(Get(k/own))` at `ltNode_ownPutAu` (the
  owner's element passed in and back at the new value; `putOut` of the guard's verdict). On a refusal, `ownLost`
  (the Else's `k/own` absent or at another lease) means the entry is no longer in its ownership branch at the Txn's
  state, so the server's expiry evidence puts real time at the cache's promise `X`; the `time.Now()` after it then
  reads past the deadline (`deadlineOk` and S3's drift), so `Before` is false and the panic is not taken.

Premises: the client laws' view (`ltViewOk`) and S3 (`ClockStepSat ReadingCond`) (ledger 2026-12-09, "the cache's
specs take the clock tie and S3"); the precondition holds the clock tie's mirror `clockTieInv Γ.kv` (persistent; ledger
2026-12-10, "the clock tie is a mirror invariant", coordinator-E #84 7577991271), which puts the server's expiry
evidence (at the KV names' clock) below the extension's real time at the `time.Now()` read.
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
abbrev cache.put.spec : Prop :=
  ∀ [π : NetProtoGS] (γ : LtNames) (c : Loc) (Γ : DistView) (i : Input) (Φ : Output → IProp GF),
  ltViewOk Γ →
  ClockStepSat ReadingCond →
  i.Kind' = W64 1 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming ∗
      levelTok 0 ∗ cacheRes γ Γ c ∗ ltUpd γ ltEop i Φ ∗ clockTieInv Γ.kv }}
    (App (Val (c @!! go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.cache.ty
      @!! go!"put")) (Val #i))
  {{ (o : Output), RET #o; levelTok 0 ∗ cacheRes γ Γ c ∗ (Φ o ∨ ⌜o = unkOutput⌝) }}

end spec

end leasetiming
end EtcdGrove
end Perennial

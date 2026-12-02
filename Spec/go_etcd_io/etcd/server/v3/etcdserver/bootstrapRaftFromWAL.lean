/-
`bootstrapRaftFromWAL(cfg, bwal)` (`server/etcdserver/bootstrap.go` at the etcd fork's `fc5c79be47b2`),
with its body: `bootstrapRaft`'s branch on a restart (a WAL exists). Lean-first; bootstrap restart S3
(2026-11-30, GitHub #34's restart plan). Its vocabulary: `Proof/.../etcdserver/BootRestartParts.lean`
(`bootRaftBuiltR`), and `bootstrappedWAL.MemoryStorage.spec`'s (`walSnapCS`, `snapArg`, `hsOpt`,
`entsPtsZ`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootRestartParts
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedWAL__MemoryStorage

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`bootstrapRaftFromWAL(cfg, w)`** on the WAL record `w` (read at any fraction) whose metadata
`w.meta` names the member `mt.nodeID'` and whose records are the WAL's `σ` (`bootstrappedWAL.MemoryStorage
.spec`'s: the snapshot `bootstrap` built at the WAL's base with the conf state `cs`, the hard state, the
entries, sized, numbered from the base, the last index below `2^61`, term `0` at base `0`), with a zap
logger, an election timeout above one tick (`raft.Config.validate`'s), and the member id one raft
accepts (not `0`, raft's `None`, nor one of its two local targets): the raft record `bv` of
`bootRaftBuiltR` (no peers, `raftConfig`'s configuration at `mt.nodeID'`, the storage rebuilt from `σ`
at `cs`); the WAL record, its metadata, its snapshot (owned at `sdq`) and its entries given back.

Why it is true of Go: `bwal.MemoryStorage()` (`bootstrappedWAL.MemoryStorage.spec` at `sz := true`)
rebuilds the storage; the record `{lg: cfg.Logger, heartbeat: TickMs * time.Millisecond, config:
raftConfig(cfg, uint64(bwal.meta.nodeID), s), storage: s}` (`raftConfig.spec`), its `peers` nil. -/
abbrev bootstrapRaftFromWAL.spec : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (w : Loc) (dq : DFrac)
    (bw : bootstrappedWAL) (dqm : DFrac) (mt : snapshotMetadata) (σ : StorContents)
    (cs : ConfStateM) (sdq edq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      ⌜1 < sint.Z cfg.ElectionTicks' ∧
        mt.nodeID' ≠ W64 0 ∧ mt.nodeID' ≠ W64 18446744073709551615 ∧
        mt.nodeID' ≠ W64 18446744073709551614⌝ ∗
      ⌜(∀ (j : Nat) (e : EntryM), σ.ents[j]? = some e → uint.nat e.Index' = σ.b + 1 + j) ∧
        σ.last < 2^61 ∧ (σ.b = 0 → σ.base.term' = W64 0)⌝ ∗
      zapLoggerOk cfg.Logger' ∗ w ↦{dq} bw ∗ bw.meta' ↦{dqm} mt ∗
      snapArg bw.snapshot' sdq (walSnapCS σ cs) ∗ hsOpt bw.st' σ.hs ∗
      entsPtsZ true bw.ents' edq σ.ents }}
    (App (App (Val (@! bootstrapRaftFromWAL)) (Val #cfg)) (Val #w))
  {{ (r : Loc), RET #r;
      ∃ bv : bootstrappedRaft, r ↦ bv ∗ bootRaftBuiltR cfg mt.nodeID' σ cs bv ∗
        w ↦{dq} bw ∗ bw.meta' ↦{dqm} mt ∗ ownSnapM bw.snapshot' sdq (walSnapCS σ cs) ∗
        entsPtsZ true bw.ents' edq σ.ents }}

end spec

end EtcdGrove
end Perennial

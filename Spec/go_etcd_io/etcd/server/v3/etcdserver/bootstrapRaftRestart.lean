/-
`bootstrapRaft(cfg, cluster, bwal)`'s restart arm (`server/etcdserver/bootstrap.go`, the switch's third
case: `bwal.haveWAL`), through `bootstrapRaftFromWAL`. Lean-first; bootstrap restart S4-B (2026-12-02,
GitHub #34's restart plan): a second spec of `bootstrapRaft` (the first, `bootstrapRaft.spec`, is a first
start's). Its vocabulary: `Proof/.../etcdserver/BootRestartParts.lean` (`bootRaftBuiltR`) and
`bootstrapRaftFromWAL.spec`'s.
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

/-- **`bootstrapRaft(cfg, c, w)` with the WAL read** (`w.haveWAL`): `bootstrapRaftFromWAL.spec`'s
premises and post, for any cluster record `c` (not read). The raft record `bv` of `bootRaftBuiltR` (no
peers, `raftConfig`'s configuration at the WAL metadata's member `mt.nodeID'`, the storage rebuilt from
the WAL's records `σ` at the conf state `cs`); the WAL record, its metadata, its snapshot (owned at
`sdq`) and its entries given back.

Why it is true of Go: the switch's first two cases are `!bwal.haveWAL && ...` (false: `&&` does not
read `cfg.NewCluster`), its third `bwal.haveWAL`, so `bootstrapRaftFromWAL(cfg, bwal)`; `cluster` is not
used on this path. -/
abbrev bootstrapRaft.specRestart : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c w : Loc) (dq : DFrac)
    (bw : bootstrappedWAL) (dqm : DFrac) (mt : snapshotMetadata) (σ : StorContents)
    (cs : ConfStateM) (sdq edq : DFrac),
  bw.haveWAL' = true →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      ⌜1 < sint.Z cfg.ElectionTicks' ∧
        mt.nodeID' ≠ W64 0 ∧ mt.nodeID' ≠ W64 18446744073709551615 ∧
        mt.nodeID' ≠ W64 18446744073709551614⌝ ∗
      ⌜(∀ (j : Nat) (e : EntryM), σ.ents[j]? = some e → uint.nat e.Index' = σ.b + 1 + j) ∧
        σ.last < 2^61 ∧ (σ.b = 0 → σ.base.term' = W64 0)⌝ ∗
      zapLoggerOk cfg.Logger' ∗ w ↦{dq} bw ∗ bw.meta' ↦{dqm} mt ∗
      snapArg bw.snapshot' sdq (walSnapCS σ cs) ∗ hsOpt bw.st' σ.hs ∗
      entsPtsZ true bw.ents' edq σ.ents }}
    (App (App (App (Val (@! bootstrapRaft)) (Val #cfg)) (Val #c)) (Val #w))
  {{ (r : Loc), RET #r;
      ∃ bv : bootstrappedRaft, r ↦ bv ∗ bootRaftBuiltR cfg mt.nodeID' σ cs bv ∗
        w ↦{dq} bw ∗ bw.meta' ↦{dqm} mt ∗ ownSnapM bw.snapshot' sdq (walSnapCS σ cs) ∗
        entsPtsZ true bw.ents' edq σ.ents }}

end spec

end EtcdGrove
end Perennial

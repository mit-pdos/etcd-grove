/-
(bootstrap restart S6, 2026-12-03, P4: `notes/bootstrap-restart-s6.md`, "Proposed changes") **`bootstrapWALFromSnapshot(cfg,
be)` at a snapshot pair other than the files' base does not return** (`bootstrapWALFromSnapshot.specTorn`): its first
call is `openWALFromSnapshot(cfg, be.snapshot)`, which returns only at the files' base pair (`walReopened_base`); at
another pair (a torn restart's revival, `bootstrapBackend.specRestartAt`'s torn outcome) it `Fatal`s, before the
backend or the consistent index is touched. So its pre is only `openWALFromSnapshot`'s (and the backend record, for
its snapshot field), its post `False`. Proved: `Proof/.../bootstrapWALFromSnapshotTorn.lean`, over
`openWALFromSnapshot.spec`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapWALFromSnapshot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartSnaps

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
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- See the file header. -/
abbrev bootstrapWALFromSnapshot.specTorn : Prop :=
  ∀ [inj : go.BasicIntoValInj] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bp : Loc) (bdq : DFrac)
    (bb : bootstrappedBackend) (sdq : DFrac) (so : Option SnapC) (a : WalA GF) (id cid : w64)
    (σ : StorContents) (Hs : WalHist) (qp : Qp),
  cfg.UnsafeNoFsync' = false → a.dir = cfg.DedicatedWALDir' → a.dir ≠ [] →
  WalFs.InArea a.r a.dir go!"wal" → cleanAbsPath a.r → Fs.PathFits a.dir →
  snapPairOf (so.map SnapC.model) ≠ basePair σ →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      bp ↦{bdq} bb ∗ snapOptCC bb.snapshot' sdq so ∗ walFilesSnapT a id cid σ Hs (snapPairOf (so.map SnapC.model)) ∗
      walAreaHeld a qp }}
    (App (App (Val (@! bootstrapWALFromSnapshot)) (Val #cfg)) (Val #bp))
  {{ (bw : Loc) (err : GoInterface), RET (PairV #bw #err); False }}

end spec

end EtcdGrove
end Perennial

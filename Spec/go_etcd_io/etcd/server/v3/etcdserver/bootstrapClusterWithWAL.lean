/-
`bootstrapClusterWithWAL(cfg, meta)` (`server/etcdserver/bootstrap.go` at the etcd fork's `fc5c79be47b2`),
with its body: `bootstrap`'s cluster on a restart (a WAL exists). Lean-first; bootstrap restart S3
(2026-11-30, GitHub #34's restart plan). Its vocabulary: `Proof/.../etcdserver/BootRestartParts.lean`
(`bootFs.memberProbe`, `clusterBuiltR`).
-/
module

public import Spec.errors.ErrOf
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootRestartParts

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`bootstrapClusterWithWAL(cfg, meta)`**, with a zap logger, the member directory's probe name
(`bootFs.memberProbe`) and the WAL metadata's record `mp` (read at any fraction): an error, or a new
record `bc` naming the WAL's member (`bc.nodeID'` the metadata's node id), with no remotes, and its
cluster as `clusterBuiltR` says (no members, the metadata's ids, owned field by field), and the probe
name free again. The metadata is given back. Premises: the data directory shorter than `2^60` bytes (`MemberDir()`'s
`filepath.Join`) and a dedicated WAL directory set (`WALDir()`, which the discovery warning logs; the
restart contract's `srvWalDirOf`).

Why it is true of Go: `IsDirWriteable(cfg.MemberDir())` writes and removes `member/.touch` (an error is
wrapped by `fmt.Errorf` with `%w` and returned); `ShouldDiscover()` only adds a warning;
`NewCluster(cfg.Logger, WithMaxLearners(cfg.MaxLearners))` makes an owned cluster with no members;
`ValidateMaxLearnerConfig(cfg.MaxLearners, cl.Members(), false)` (`Members()` locking the owned, unlocked
mutex) counts no learner, so it fails only when `cfg.MaxLearners < 0`, returning `nil, err`; then
`cl.SetID(meta.nodeID, meta.clusterID)` and the record `{cl, nodeID: meta.nodeID}`. -/
abbrev bootstrapClusterWithWAL.spec : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (mp : Loc) (dqm : DFrac)
    (mt : snapshotMetadata),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      ⌜cfg.DataDir'.length < 2 ^ 60 ∧ cfg.DedicatedWALDir' ≠ []⌝ ∗
      zapLoggerOk cfg.Logger' ∗ bootFs.memberProbe (path.joinModel [cfg.DataDir', go!"member"]) ∗
      mp ↦{dqm} mt }}
    (App (App (Val (@! bootstrapClusterWithWAL)) (Val #cfg)) (Val #mp))
  {{ (c : Loc) (err : GoInterface), RET (PairV #c #err); mp ↦{dqm} mt ∗
      (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
      bootFs.memberProbe (path.joinModel [cfg.DataDir', go!"member"]) ∗
      ∃ bc : bootstrappedCluster, c ↦ bc ∗
        ⌜bc.nodeID' = mt.nodeID' ∧ bc.remotes' = slice.nil⌝ ∗
        clusterBuiltR bc.cl' cfg mt.nodeID' mt.clusterID') }}

/-- I-B. Probe at the run handle, which is needed only after success. -/
abbrev runProbe (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Q : IProp GF) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ Q }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable)) (Val #(path.joinModel [cfg.DataDir', go!"member"])))
  {{ (err : GoInterface), RET #err; fmtErrorOkOrNil err ∗ (⌜err ≠ GoInterface.nil⌝ ∨ Q) }}

/-- `runProbe` with `E` of the error in the place of `fmtErrorOk`: at `fmtErrorOk` it is that text (p2-su-err). -/
abbrev runProbeErr (E : GoInterface → IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Q : IProp GF) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ Q }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable)) (Val #(path.joinModel [cfg.DataDir', go!"member"])))
  {{ (err : GoInterface), RET #err; errOrNil E err ∗ (⌜err ≠ GoInterface.nil⌝ ∨ Q) }}

/-- The one wrap `bootstrapClusterWithWAL` makes, of the member probe's error: `Er` holds of the wrap of an error `E` holds
of (`fmt.ErrorfWrap.specErr` at this format; p2-su-err). -/
abbrev bootstrapClusterWithWAL.wrapErr (E Er : GoInterface → IProp GF) : Prop :=
  ∀ (args_sl : GoSlice) (inner : GoInterfaceOk),
  {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ args_sl ↦* [GoInterface.ok inner] ∗ E (GoInterface.ok inner) }}
    (App (App (Val (@! _root_.Perennial.fmt.Errorf)) (Val #(go!"cannot write to member directory: %w"))) (Val #args_sl))
  {{ (err : GoInterfaceOk), RET #(GoInterface.ok err); Er (GoInterface.ok err) }}

/-- I-B. The cluster uses only the run handle at the member probe. -/
abbrev clusterWithRun (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Q : IProp GF) : Prop :=
  ∀ (mp : Loc) (dqm : DFrac)
    (mt : snapshotMetadata),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      ⌜cfg.DataDir'.length < 2 ^ 60 ∧ cfg.DedicatedWALDir' ≠ []⌝ ∗
      zapLoggerOk cfg.Logger' ∗ Q ∗
      mp ↦{dqm} mt }}
    (App (App (Val (@! bootstrapClusterWithWAL)) (Val #cfg)) (Val #mp))
  {{ (c : Loc) (err : GoInterface), RET (PairV #c #err); mp ↦{dqm} mt ∗
      (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
      Q ∗
      ∃ bc : bootstrappedCluster, c ↦ bc ∗
        ⌜bc.nodeID' = mt.nodeID' ∧ bc.remotes' = slice.nil⌝ ∗
        clusterBuiltR bc.cl' cfg mt.nodeID' mt.clusterID') }}

/-- `clusterWithRun` with `Er` of the error in the place of `err ≠ nil` (`Spec/errors/ErrOf.lean`): at `errNe` it is that text (p2-su-err). -/
abbrev clusterWithRunErr (Er : GoInterface → IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Q : IProp GF) : Prop :=
  ∀ (mp : Loc) (dqm : DFrac)
    (mt : snapshotMetadata),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      ⌜cfg.DataDir'.length < 2 ^ 60 ∧ cfg.DedicatedWALDir' ≠ []⌝ ∗
      zapLoggerOk cfg.Logger' ∗ Q ∗
      mp ↦{dqm} mt }}
    (App (App (Val (@! bootstrapClusterWithWAL)) (Val #cfg)) (Val #mp))
  {{ (c : Loc) (err : GoInterface), RET (PairV #c #err); mp ↦{dqm} mt ∗
      (Er err ∨ ⌜err = GoInterface.nil⌝ ∗
      Q ∗
      ∃ bc : bootstrappedCluster, c ↦ bc ∗
        ⌜bc.nodeID' = mt.nodeID' ∧ bc.remotes' = slice.nil⌝ ∗
        clusterBuiltR bc.cl' cfg mt.nodeID' mt.clusterID') }}

end spec

end EtcdGrove
end Perennial

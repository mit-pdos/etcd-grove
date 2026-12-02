/-
`bootstrapCluster(cfg, bwal, prt)`'s restart arm (`server/etcdserver/bootstrap.go`, the switch's third
case: `bwal != nil && bwal.haveWAL`), through `bootstrapClusterWithWAL`. Lean-first; bootstrap restart S4-B
(2026-12-02, GitHub #34's restart plan): a second spec of `bootstrapCluster` (the first,
`bootstrapCluster.spec`, is a new cluster's first start). Its vocabulary:
`Proof/.../etcdserver/BootRestartParts.lean` (`bootFs.memberProbe`, `clusterBuiltR`).
-/
module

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

/-- **`bootstrapCluster(cfg, w, prt)` with the WAL read** (`w.haveWAL`): `bootstrapClusterWithWAL.spec`
at the WAL record's metadata `w.meta` (`mt`): an error, or a new record `bc` naming the WAL's member
(`bc.nodeID'` the metadata's node id: `bootOkR`'s `Hid`), with no remotes, its cluster as `clusterBuiltR`
says (no members, the metadata's ids, owned field by field), and the member directory's probe name free
again. The WAL record and its metadata are given back; the round tripper is not used.

Why it is true of Go: the switch's first two cases are `bwal == nil && ...` (false, `bwal` points to a
record; `&&` does not read `cfg.NewCluster`), its third `bwal != nil && bwal.haveWAL`, so
`bootstrapClusterWithWAL(cfg, bwal.meta)`; its error is returned with a nil record, and otherwise its
record with `nil`. -/
abbrev bootstrapCluster.specRestart : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (w : Loc) (dq : DFrac)
    (bw : bootstrappedWAL) (dqm : DFrac) (mt : snapshotMetadata) (prt : GoInterface),
  bw.haveWAL' = true →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      ⌜cfg.DataDir'.length < 2 ^ 60 ∧ cfg.DedicatedWALDir' ≠ []⌝ ∗
      zapLoggerOk cfg.Logger' ∗ bootFs.memberProbe (path.joinModel [cfg.DataDir', go!"member"]) ∗
      w ↦{dq} bw ∗ bw.meta' ↦{dqm} mt }}
    (App (App (App (Val (@! bootstrapCluster)) (Val #cfg)) (Val #w)) (Val #prt))
  {{ (c : Loc) (err : GoInterface), RET (PairV #c #err); w ↦{dq} bw ∗ bw.meta' ↦{dqm} mt ∗
      (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
      bootFs.memberProbe (path.joinModel [cfg.DataDir', go!"member"]) ∗
      ∃ bc : bootstrappedCluster, c ↦ bc ∗
        ⌜bc.nodeID' = mt.nodeID' ∧ bc.remotes' = slice.nil⌝ ∗
        clusterBuiltR bc.cl' cfg mt.nodeID' mt.clusterID') }}

end spec

end EtcdGrove
end Perennial

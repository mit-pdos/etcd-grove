module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterClaimRows
@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3

namespace X04
section incomingMode
open _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3.storage
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] [HasExt idIssueExt]
set_option maxHeartbeats 1800000

abbrev incomingTM (fresh : Bool) (cl : Cluster) (tag : Option Nat) (lw : GName)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF) : TMFam GF :=
  if fresh then freshClaimRow cl tag lw Ir Q else rtClaimRow cl tag lw Ir Q

abbrev incomingMeta (fresh : Bool) (cl : Cluster) (tag : Option Nat) (lw : GName) : TMFam GF :=
  if fresh then freshRtMeta cl tag lw else rtMeta cl tag

abbrev incomingCIP (fresh : Bool) (g lw : GName) (cl : Cluster) :=
  if fresh then ciSavedFreshAt (GF := GF) g lw cl else ciSavedAt g cl

abbrev incomingTrip (fresh : Bool) (lw : GName) :=
  if fresh then freshCITriple (GF := GF) lw else srvCITriple

end incomingMode
end X04
end Perennial.EtcdGrove.etcd_dist.Skel

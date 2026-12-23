/-
**The node API's results at the server's storage model** (2026-10-27, the server port): the node
API's specs (`Spec/go_etcd_io/raft/v3/`) are stated over any raft storage model (`[StorageModel GF]`);
the server states its node premises at the cluster's, `srvStor γr` (the `MemoryStorage` registry
of its `SrvRaft`), for every `γr` it allocates. These are the node API's linked results at it, the
terms `Link.lean` passes (`=` callees of `etc/link-lean-first-server.txt`); and raft's
`MemoryStorage.Snapshot` result (stated over any storage model, which it does not use) at one. A
linking module, as `Link.lean` (it imports raft's `Link.lean`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvRaftLog
public import Proof.go_etcd_io.raft.v3.Link
public import Proof.go_etcd_io.raft.v3.Linked

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section links
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

theorem srvApi_wp_StartNode [HasExt reflectExt] : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
    StartNode.spec (GF := GF) (hG := hG) := fun γr => by
  letI := srvStor (GF := GF) γr; exact wp_StartNode

/-- (restart S3 item 5, 2026-11-11) raft's `RestartNode`, `bootstrappedRaft.newRaftNode`'s restart
branch, at the server's storage model. -/
theorem srvApi_wp_RestartNode [HasExt reflectExt] : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
    RestartNode.spec (GF := GF) (hG := hG) := fun γr => by
  letI := srvStor (GF := GF) γr; exact wp_RestartNode

/-- (2026-10-30, the repair) raft's `node.Stop` (its whole running token to `nodeStopped`), the
`Stop` clause of `isRaftNodeIfc` (until then the premise `rnStopOk`). -/
theorem srvApi_wp_Stop : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
    node.Stop.spec (GF := GF) (hG := hG) := fun γr => by
  letI := srvStor (GF := GF) γr; exact node.wp_Stop

theorem srvApi_wp_Ready : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
    node.Ready.spec (GF := GF) (hG := hG) := fun γr => by
  letI := srvStor (GF := GF) γr; exact node.wp_Ready

theorem srvApi_wp_Advance : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
    node.Advance.spec (GF := GF) (hG := hG) := fun γr => by
  letI := srvStor (GF := GF) γr; exact node.wp_Advance

theorem srvApi_wp_Tick : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
    node.Tick.spec (GF := GF) (hG := hG) := fun γr => by
  letI := srvStor (GF := GF) γr; exact node.wp_Tick

/-- (srvloops2, 2026-11-21) raft's `node.Status`, the leadership check's `raftStatus`
(`srvLeadCheckOk`, made by `start`). -/
theorem srvApi_wp_Status : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
    node.Status.spec (GF := GF) (hG := hG) := fun γr => by
  letI := srvStor (GF := GF) γr; exact node.wp_Status

theorem srvApi_wp_ReadIndex : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
    node.ReadIndex.spec (GF := GF) (hG := hG) := fun γr => by
  letI := srvStor (GF := GF) γr; exact node.wp_ReadIndex

/-- (#101 item 10, 2026-12-21) raft's `node.TransferLeadership`, the `TransferLeadership` clause of
`isRaftNodeIfc` (`MoveLeader`). -/
theorem srvApi_wp_TransferLeadership : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
    node.TransferLeadership.spec (GF := GF) (hG := hG) := fun γr => by
  letI := srvStor (GF := GF) γr; exact _root_.Perennial.EtcdGrove.node.wp_TransferLeadership

theorem srvApi_wp_Propose : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
    node.Propose.spec (GF := GF) (hG := hG) := fun γr => by
  letI := srvStor (GF := GF) γr; exact node.wp_Propose

theorem srvApi_wp_ApplyConfChange : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
    node.ApplyConfChange.spec (GF := GF) (hG := hG) := fun γr => by
  letI := srvStor (GF := GF) γr; exact node.wp_ApplyConfChange

theorem srvApi_wp_Step : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
    node.Step.spec (GF := GF) (hG := hG) := fun γr => by
  letI := srvStor (GF := GF) γr; exact node.wp_Step

theorem srvApi_wp_ReportUnreachable : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
    node.ReportUnreachable.spec (GF := GF) (hG := hG) := fun γr => by
  letI := srvStor (GF := GF) γr; exact node.wp_ReportUnreachable

theorem srvApi_wp_ReportSnapshot : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
    node.ReportSnapshot.spec (GF := GF) (hG := hG) := fun γr => by
  letI := srvStor (GF := GF) γr; exact node.wp_ReportSnapshot

/-- `MemoryStorage.Snapshot`'s application triple (raft's linked result, whose `[StorageModel GF]`
its statement does not use), at the server's any-storage model. -/
theorem srvApi_wp_MemSnapshot : MemoryStorage.Snapshot.spec (GF := GF) (hG := hG) := by
  letI := srvAnyStor (GF := GF); exact MemoryStorage.wp_Snapshot

/- (2026-10-30, the repair) `MemoryStorage`'s methods `StartNode`'s `bootStorage` runs
(`srvMem_bootStorage`), raft's linked results at the server's any-storage model. -/

theorem srvApi_wp_MemInitialState : MemoryStorage.InitialState.spec (GF := GF) (hG := hG) := by
  letI := srvAnyStor (GF := GF); exact MemoryStorage.wp_InitialState

theorem srvApi_wp_MemLastIndex : MemoryStorage.LastIndex.spec (GF := GF) (hG := hG) := by
  letI := srvAnyStor (GF := GF); exact MemoryStorage.wp_LastIndex

theorem srvApi_wp_MemFirstIndex : MemoryStorage.FirstIndex.spec (GF := GF) (hG := hG) := by
  letI := srvAnyStor (GF := GF); exact MemoryStorage.wp_FirstIndex

theorem srvApi_wp_MemTerm : MemoryStorage.Term.spec (GF := GF) (hG := hG) := by
  letI := srvAnyStor (GF := GF); exact MemoryStorage.wp_Term

theorem srvApi_wp_MemEntries : MemoryStorage.Entries.spec (GF := GF) (hG := hG) := by
  letI := srvAnyStor (GF := GF); exact MemoryStorage.wp_Entries

/-- (2026-10-31, #3) `MemoryStorage.Append`, which the raft loop runs on a snapshot `Ready`'s
entries: raft's linked result at the server's any-storage model, as above. -/
theorem srvApi_wp_MemAppend : MemoryStorage.Append.spec (GF := GF) (hG := hG) := by
  letI := srvAnyStor (GF := GF); exact MemoryStorage.wp_Append

/-- (restart S3, D2 (b), 2026-11-11) `NewMemoryStorage` and `MemoryStorage.SetHardState`, which the
restarted storage's `bootstrappedWAL.MemoryStorage` runs: raft's linked results at the server's
any-storage model, as above. -/
theorem srvApi_wp_NewMemoryStorage : NewMemoryStorage.spec (GF := GF) (hG := hG) := by
  letI := srvAnyStor (GF := GF); exact wp_NewMemoryStorage

theorem srvApi_wp_MemSetHardState : MemoryStorage.SetHardState.spec (GF := GF) (hG := hG) := by
  letI := srvAnyStor (GF := GF); exact MemoryStorage.wp_SetHardState

end links

end EtcdGrove
end Perennial

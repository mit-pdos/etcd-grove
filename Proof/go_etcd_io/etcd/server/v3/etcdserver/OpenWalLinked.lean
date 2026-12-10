/-
**`openWALFromSnapshot`'s and `recoverSnapshot`'s WAL callees, linked** (B1 bridge, 2026-12-04; a linking module, "Import tiers"): the WAL
Link's results at the server's message model (`walSrvP`, `walSrvMr`, `walSrvU`), at every file-extension instance and
WAL generation, in the form `openWALFromSnapshot.wp_proof`'s binders take them, their premises proved: the decoder's
environment (`wal_decEnvSupply`), `walSrvU`'s laws (`walSrvU_ok`, `walSrvU_snapCoh`), the instance's laws
(`walSrvPb_laws`), and the hard states `ReadAll` owns at the raftpb model's `walRaftHsO` (`walRaftHsO_own`,
`walRaftP_cloneSt`: `walSrvP` and `walSrvU` are `walRaftP` and `walRaftU` on hard states). The server's `Link` passes
them as `=` terms. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Link
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.DecEnvSupply
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RaftModel.Srv
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RaftModel.Laws
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RaftModel.LawsHsMarshal
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RaftModel.PbHardStateCodecOkLinked
public import Proof.go_etcd_io.raft.v3.PbEntryCodecOkLinked
public import Proof.google_golang_org.protobuf.proto.ClonePb
public import Proof.google_golang_org.protobuf.proto.MarshalPb
public import Proof.google_golang_org.protobuf.proto.UnmarshalPb
public import Perennial.Proof.bytes.Link
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.openWALFromSnapshot
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Open
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__ReadAll
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__Close
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__Save
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__Sync
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__SaveSnapshot
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Repair
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__RecordSnapshotDrop
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartSnaps

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `wal.Open` at the server's marshaller. -/
theorem srvWalOpen_linked [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      go_etcd_io.etcd.server.v3.storage.wal.Open.spec (GF := GF) walSrvMr := by
  intros
  exact walfs.go_etcd_io.etcd.server.v3.storage.wal.wp_Open walSrvMr wal_decEnvSupply

/-- **The hard states `ReadAll` owns at the server's model**: `walSrvP`/`walSrvU` are `walRaftP`/`walRaftU` on hard
states, so the raftpb instance's `WalHsOwn` (`walRaftHsO_own`), field by field. -/
theorem srvHsOwn_linked :
    ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [go.BasicIntoValInj],
      WalHsOwn (walSrvP (GF := GF)) walSrvU walRaftHsO := by
  intros
  have hO := walRaftHsO_own (GF := GF) (hG := hG) pbHsC_codecOk_linked proto.UnmarshalPb.wp_proof
    bytes.wp_HasPrefix
  exact
    { zero := hO.zero, unmarshal := hO.unmarshal, unmarshalDrop := hO.unmarshalDrop,
      getCommit := hO.getCommit, reset := hO.reset, freeze := hO.freeze, notNull := hO.notNull }

/-- `WAL.ReadAll` at the server's model, the hard states owned at `walRaftHsO`. -/
theorem srvWalReadAll_linked [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      go_etcd_io.etcd.server.v3.storage.wal.WAL.ReadAll.spec (GF := GF) walSrvP walSrvMr := by
  intros
  have L := walSrvPb_laws (GF := GF) (hG := hG) pbEntryC_codecOk_linked
  -- `walSrvP`/`walSrvU` are `walRaftP`/`walRaftU` on hard states: the raftpb instance's laws, field by field
  have hO' := srvHsOwn_linked (GF := GF) (hG := hG)
  have hC : WalPbIn.CloneStLaw (walSrvP (GF := GF)) walSrvMr walRaftHsO :=
    walRaftP_cloneSt (GF := GF) (hG := hG) pbHsC_codecOk_linked proto.ClonePb.wp_proof
      proto.MarshalPb.wp_proof
  exact walfs.go_etcd_io.etcd.server.v3.storage.wal.WAL.wp_ReadAll walSrvP walSrvMr walSrvU walRaftHsO
    walSrvU_ok walSrvU_snapCoh wal_decEnvSupply hO' hC L.getIndex L.getTerm L.unmarshalEnt

/-- `WAL.Close` at the server's model, at every no-error set. -/
theorem srvWalClose_linked [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj]
      (Sio : Fs.IoSet) [Fs.FsStepSat (Fs.NoIoErr Sio)],
      go_etcd_io.etcd.server.v3.storage.wal.WAL.Close.spec (GF := GF) (Sio := Sio) walSrvP walSrvMr := by
  intros
  exact walfs.go_etcd_io.etcd.server.v3.storage.wal.WAL.wp_Close walSrvP walSrvMr

/-- `WAL.Save` at the server's model, at every no-error set (`catchUpWithBackend`'s, M5 bootfix step 3). -/
theorem srvWalSave_linked [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj]
      (Sio : Fs.IoSet) [Fs.FsStepSat (Fs.NoIoErr Sio)] [Fs.FsStepSat (Fs.NoMapLockErr Sio)],
      go_etcd_io.etcd.server.v3.storage.wal.WAL.Save.spec (GF := GF) (Sio := Sio) walSrvP walSrvMr := by
  intros
  have L := walSrvPb_laws (GF := GF) (hG := hG) pbEntryC_codecOk_linked
  have hHs := pbHsC_codecOk_linked (GF := GF) (hG := hG)
  have Lhs := walSrvP_marshalHs (GF := GF) (hG := hG) hHs proto.MarshalPb.wp_proof
  exact walfs.go_etcd_io.etcd.server.v3.storage.wal.WAL.wp_Save walSrvP walSrvMr L.getIndex L.isEmpty
    L.marshalEnt Lhs L.mustSync L.size L.zero (walSrvP_zeroSt hHs proto.MarshalPb.wp_proof)

/-- `WAL.Sync` at the server's model, at every no-error set. -/
theorem srvWalSync_linked [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj]
      (Sio : Fs.IoSet) [Fs.FsStepSat (Fs.NoIoErr Sio)],
      go_etcd_io.etcd.server.v3.storage.wal.WAL.Sync.spec (GF := GF) (Sio := Sio) walSrvP walSrvMr := by
  intros
  exact walfs.go_etcd_io.etcd.server.v3.storage.wal.WAL.wp_Sync walSrvP walSrvMr

/-- `WAL.SaveSnapshot` at the server's model, at every no-error set. -/
theorem srvWalSaveSnapshot_linked [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj]
      (Sio : Fs.IoSet) [Fs.FsStepSat (Fs.NoIoErr Sio)] [Fs.FsStepSat (Fs.NoMapLockErr Sio)],
      go_etcd_io.etcd.server.v3.storage.wal.WAL.SaveSnapshot.spec (GF := GF) (Sio := Sio) walSrvP walSrvMr := by
  intros
  have L := walSrvPb_laws (GF := GF) (hG := hG) pbEntryC_codecOk_linked
  have hHs := pbHsC_codecOk_linked (GF := GF) (hG := hG)
  have Lhs := walSrvP_marshalHs (GF := GF) (hG := hG) hHs proto.MarshalPb.wp_proof
  exact walfs.go_etcd_io.etcd.server.v3.storage.wal.WAL.wp_SaveSnapshot walSrvP walSrvMr L.isEmpty Lhs

/-- `wal.Repair` at the server's marshaller. -/
theorem srvWalRepair_linked [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Repair.spec (GF := GF) walSrvMr := by
  intros
  exact walfs.wal.wp_Repair walSrvMr wal_decEnvSupply

/-- `wal.Repair` on a held directory. -/
theorem srvWalRepairHeld_linked [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Repair.specHeld (GF := GF) := by
  intros
  exact walfs.wal.wp_RepairHeld

/-- `WAL.RecordSnapshotDrop` at the server's model (its drop record is the raftpb marshaller's: `DropOk`). -/
theorem srvWalDrop_linked [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      go_etcd_io.etcd.server.v3.storage.wal.WAL.RecordSnapshotDrop.spec (GF := GF) walSrvP walSrvMr := by
  intros
  exact walfs.go_etcd_io.etcd.server.v3.storage.wal.WAL.wp_RecordSnapshotDrop walSrvP walSrvMr (fun _ => rfl)

/-- `wal.ValidSnapshotEntries` at the server's marshaller (`recoverSnapshot`'s, through `specFilesR`). -/
theorem srvWalVSE_linked [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.ValidSnapshotEntries.spec (GF := GF) walSrvMr := by
  intros
  exact walfs.wal.wp_ValidSnapshotEntries walSrvMr walSrvP walSrvU walRaftHsO walSrvU_ok walSrvU_snapCoh
    wal_decEnvSupply (srvHsOwn_linked (GF := GF) (hG := hG))

/-- **`ValidSnapshotEntries` on a restart's files, not torn** (`specFilesR`), from the WAL's linked result
(`specFilesR_of_spec`). -/
theorem srvWalVSEFilesR_linked [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : wal.ValidSnapshotEntries.specFilesR (GF := GF) (hG := hG) :=
  wal.ValidSnapshotEntries.specFilesR_of_spec srvWalVSE_linked

end linked

end EtcdGrove
end Perennial

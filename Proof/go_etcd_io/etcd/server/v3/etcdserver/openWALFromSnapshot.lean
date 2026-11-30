/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/openWALFromSnapshot.lean` (bootstrap restart S2, 2026-11-30).
Over the WAL's specs at the area's instances (`Open`, `ReadAll.specTerm`, `Close`, `Repair`, `RecordSnapshotDrop`),
each callee's atomic update committed at once on the WAL directory the restart holds (`au_own`, `au_ownP`), and
the metadata's unmarshal (`MustUnmarshalMessage.specMeta`, a hypothesis) and getters. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.openWALFromSnapshot
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__WALDir
public import Spec.go_uber_org.zap.Logger__Fatal
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.Error
public import Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__GetIndex
public import Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__GetTerm
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Open
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__ReadAllTerm
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__Close
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Repair
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__RecordSnapshotDrop
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CloseFailedRepair
public import Spec.go_etcd_io.etcd.pkg.v3.pbutil.MustUnmarshalMessageMeta
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.Metadata__GetNodeID
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.Metadata__GetClusterID

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [os_sem : os.Assumptions] [ioutil_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]
variable [walpb_sem : go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]
variable [raftpb_sem : go_etcd_io.raft.v3.raftpb.Assumptions]
include walpb_sem raftpb_sem

theorem openWALFromSnapshot.wp_proof
    (hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (hFatal : zap.Logger.Fatal.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG))
    (hGI : raftpb.SnapshotMetadata.GetIndex.spec (GF := GF) (hG := hG))
    (hGT : raftpb.SnapshotMetadata.GetTerm.spec (GF := GF) (hG := hG))
    (hOpen : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj], go_etcd_io.etcd.server.v3.storage.wal.Open.spec (GF := GF) walSrvMr)
    (hReadAll : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj],
      go_etcd_io.etcd.server.v3.storage.wal.WAL.ReadAll.specTerm (GF := GF) walSrvP walSrvMr)
    (hClose : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj] (Sio : Fs.IoSet) [Fs.FsStepSat (Fs.NoIoErr Sio)],
      go_etcd_io.etcd.server.v3.storage.wal.WAL.Close.spec (GF := GF) (Sio := Sio) walSrvP walSrvMr)
    (hRepair : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj], wal.Repair.spec (GF := GF) walSrvMr)
    (hRepairH : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj], wal.Repair.specHeld (GF := GF))
    (hDrop : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj],
      go_etcd_io.etcd.server.v3.storage.wal.WAL.RecordSnapshotDrop.spec (GF := GF) walSrvP walSrvMr)
    (hUnm : go_etcd_io.etcd.pkg.v3.pbutil.MustUnmarshalMessage.specMeta (GF := GF) (hG := hG))
    (hGN : Metadata.GetNodeID.spec (GF := GF) (hG := hG))
    (hGC : Metadata.GetClusterID.spec (GF := GF) (hG := hG)) :
    openWALFromSnapshot.spec (GF := GF) (hG := hG) := by
  intro inj cfg sp dq so a id cid σ Hs qp hnf hdir hdne hia hca hpf
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  haveI := a.sat
  wp_start as ⟨#Hzap, Hsnap, Hfiles, Harea⟩
  iunfold walFilesSnap at Hfiles
  icases Hfiles with ⟨%i, %d, Hdisk, #Hn, Htok, Hcp1, %hf⟩
  iunfold walAreaHeld at Harea
  icases Harea with ⟨#Harea, Hpath, Hres, Hcp2⟩
  icases Fs.osPathS_callKey a.R a.r _ a.jr $$ Hpath with ⟨Hpath, %hkc⟩
  have hkw : Fs.callKey a.R a.dir = Fs.callKey a.R a.r := by
    obtain ⟨-, hd⟩ := hia
    have := hkc go!"wal"
    unfold Fs.child at this
    rw [hd]; simpa [slashB, List.append_assoc] using this
  ihave Hcp1 := Fs.osCallPerm_congr _ hkw $$ Hcp1
  ihave Hcp := WalFs.osCallPerm_halfJoin _ 1 $$ Hcp1 Hcp2
  ihave #Hcpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Hwpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal $$ []
  · iPkgInit
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hppkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.pbutil $$ []
  · iPkgInit
  ihave #Hepkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Hrpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  wp_auto
  ihave ⟨walsnap, %Hwsn⟩ := typedPointsto_not_null_dup _ _ _ $$ walsnap
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  -- `walsnap`: the snapshot argument's index and term, or nothing
  wp_if_destruct
  rcases so with _ | sn
  rotate_left
  · iunfold snapOpt at Hsnap
    iunfold ownSnapM at Hsnap
    iNamed Hsnap
    exact absurd rfl Hnn
  rcases so with _ | sn
  · iunfold snapOpt at Hsnap
    icases Hsnap with %Hspn
    exact absurd Hspn (by assumption)
  -- `snapshot != nil`: its metadata's index and term
  iunfold snapOpt at Hsnap
  iunfold ownSnapM at Hsnap
  iNamed Hsnap
  iStructNamed walsnap
  wp_auto
  ipersist «$r0»
  ipersist «$r1»
  imod walSnapIdTerm_litF walsnap_ptr _ _ _ _ _ _ (some sn.Metadata'.Index') (some sn.Metadata'.Term') Hwsn rfl rfl
    $$ state Index Term ConfState unknownFields sizeCache «$r0» «$r1» with #Hws
  ihave Hsnap : snapOpt sp dq (some sn) $$ [HD Hd HM Hm]
  · iunfold snapOpt; iunfold ownSnapM
    iexists ds, pm, uf
    iframe; iframe #
    ipureintro; exact Hnn
  generalize (some sn) = so at *
  rotate_left
  -- `snapshot == nil`: `walsnap` stays zero
  iStructNamed walsnap
  imod walSnapIdTerm_litF walsnap_ptr _ _ _ _ _ _ none none Hwsn rfl rfl $$ state Index Term ConfState
    unknownFields sizeCache [] [] with #Hws
  · ipureintro; rfl
  · ipureintro; rfl
  wp_auto
  generalize (none : Option SnapshotM) = so at *
  all_goals sorry

end proof

end EtcdGrove
end Perennial

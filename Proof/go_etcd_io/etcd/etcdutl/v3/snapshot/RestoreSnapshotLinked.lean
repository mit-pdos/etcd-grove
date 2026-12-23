/- etcdutl builds the snapshot from the very slice that received the
peer ID. The canonical WAL encoding has no AutoLeave field. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RaftModel.Marshal
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbSnapshotOwn

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.restore
open Iris Iris.BI Iris.ProofMode WalEnc go_etcd_io.raft.v3


variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

theorem ownFirstSnapshot (sp pi pt pc : Loc) (ns : GoSlice) (id : w64) :
    (sp ↦ (⟨zero_val _, pi, pt, pc, slice.nil, 0⟩ : _root_.Perennial.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot) ∗
      pi ↦ W64 1 ∗ pt ↦ W64 1 ∗
      pc ↦ ({ (zero_val raftpb.ConfState) with Voters' := ns } : raftpb.ConfState) ∗
      ns ↦* [id] : IProp GF) ⊢
      |={⊤}=> walSnapOwnAtP walRaftMr pc sp ⟨⟨[id], [], [], [], false⟩, W64 1, W64 1⟩ false true := by
  iintro ⟨Hsp, Hpi, Hpt, Hpc, Hv⟩
  ihave %hn := typedPointsto_not_null _ _ _ $$ Hsp
  iStructNamed Hsp
  ipersist Hpi
  ipersist Hpt
  let cs : raftpb.ConfState := { (zero_val raftpb.ConfState) with Voters' := ns }
  let c : WalCsC := ⟨[id], [], [], [], none, []⟩
  ihave Hcs : csOwnP pc c.toCSC cs.sizeCache' $$ [Hpc Hv]
  · iapply csOwnP_of_struct pc cs c.toCSC
    simp only [cs, c, WalCsC.toCSC]
    iframe Hpc Hv
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply ownSlice_nil
    isplitr
    · unfold optCell; ipureintro; rfl
    isplitr
    · iapply ownSlice_nil
    ipureintro; exact ufWire_nil _
  ihave Hus : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  imodintro
  iunfold walSnapOwnAtP
  iexists (⟨some (W64 1), some (W64 1), some c, []⟩ : WalSnapC)
  isplitl
  rotate_left
  · ipureintro
    let m : SnapshotMetadataM := ⟨⟨[id], [], [], [], false⟩, W64 1, W64 1⟩
    have hne : m.ConfState' ≠ walCsZero := by simp [m, walCsZero]
    have heq : (⟨some (W64 1), some (W64 1), some c, []⟩ : WalSnapC) = walSnapCanon m false := by
      rw [walSnapCanon, ite_eq_right hne]; rfl
    rw [heq]
    refine ⟨walSnapCanon_model _ _, rfl, rfl, ?_, rfl⟩
    rw [walSnapCanon, ite_eq_right hne]; rfl
  unfold snapOwnAnyAt snapOwnPin
  iexists (0 : w32), cs.sizeCache', (zero_val _), pi, pt, slice.nil
  iframe
  unfold recCell walCsOwnOpt
  iframe Hpi Hpt Hcs
  isplitr
  · ipureintro; exact hn
  ipureintro; exact ufWire_nil _

end Perennial.EtcdGrove.restore

-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/raft__handleSnapshot.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Port of election_proof/proof_raft__handleSnapshot.v.

raft v3.7 (stage R4): the message (`msgIn`, taken) lends its snapshot (`GetSnapshot`: owned,
`sn = some sv`); `pb.EnsureSnapshot` hands back the same pointer with its metadata set
(`ownSnapE`), read by `GetMetadata`/`GetIndex`/`GetTerm` (`raftpb.Snapshot.GetMetadata.wp_proofE`,
`LemmasSendRB.lean`: R1's `GetMetadata` spec is on `ownSnapM`) and handed to `restore`. The
reply `&pb.Message{To: m.From, Type: MsgAppResp.Enum(), Index: new(...)}` shares the request's
`From` cell.
-/
module

public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__handleSnapshot
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__restore
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftLog__lastIndex
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__send
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.Message__GetSnapshot
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.EnsureSnapshot
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__GetIndex
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__GetTerm
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.MessageType__Enum
public import RaftNoAx.Proof.go_etcd_io.raft.v3.LemmasSendRB
public import RaftNoAx.Proof.go_etcd_io.raft.v3.TracedUntraced

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- The reply of every exit: `SendOk`'s `MsgAppResp` clause, with no entries. -/
private theorem appResp_sendOk (id : w64) (s : NState) (dst idx : w64) (Hdst : dst ≠ id)
    (Htz : s.term ≠ W64 0) :
    SendOk id s ⟨W32 4, dst, 0, 0, 0, idx, 0, 0, false, 0⟩
      [] [] [appResp id s dst false idx (W64 0) (W64 0)] :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Htz, fun h => absurd h Hdst, rfl⟩)))

/-- The snapshot the message holds is the one `restore` gets (`EnsureSnapshot` of a non-`nil`
pointer is the pointer). Then `restore`'s three exits: on `true` (a restore) the reply carries
`lastIndex()`, the snapshot's index; on `false` it carries `committed`, the old one
(obsolete) or the snapshot's (fast-forward). Each `send` is `SendOk`'s `MsgAppResp`
clause with no entries, as in `handleAppendEntries`. -/
theorem raft.handleSnapshot.wp_proof
    (wp_raft_restore : raft.restore.spec (GF := GF) (hG := hG))
    (wp_raftLog_lastIndex : raftLog.lastIndex.spec (GF := GF) (hG := hG))
    (wp_raft_send : raft.send.spec (GF := GF) (hG := hG))
    (wp_GetSnapshot : raftpb.Message.GetSnapshot.spec (GF := GF) (hG := hG))
    (wp_EnsureSnapshot : raftpb.EnsureSnapshot.spec (GF := GF) (hG := hG))
    (wp_SnapshotMetadata_GetIndex : raftpb.SnapshotMetadata.GetIndex.spec (GF := GF) (hG := hG))
    (wp_SnapshotMetadata_GetTerm : raftpb.SnapshotMetadata.GetTerm.spec (GF := GF) (hG := hG))
    (wp_MessageType_Enum : raftpb.MessageType.Enum.spec (GF := GF) (hG := hG)) :
    raft.handleSnapshot.spec (GF := GF) (hG := hG) := by
  -- (Q8 stage 1, slice 5) `send`'s untraced instance (`TracedUntraced.lean`)
  have wp_raft_send := raft.send.untraced wp_raft_send
  intro c r id s ml m ents sn ctx rs sv cl Hrole Hvotes Hsn Hcl Hscope Hfid Hns Htz Htr
  subst Hsn
  wp_start as H
  iNamed H
  wp_auto
  wp_apply wp_GetSnapshot.1 $$ [$Hm] as %ps ⟨Hsnap, Hmback⟩
  ihave %Hps : ⌜ps ≠ null⌝ $$ [Hsnap]
  · simp only [snapOpt]; iunfold ownSnapM at Hsnap; iNamed Hsnap; ipureintro; exact Hnn
  -- (D22 S-d4 item 4) every pointer field set
  wp_apply wp_EnsureSnapshot.1 $$ [$Hsnap] as %sp ⟨Hsnap, %Hsp⟩
  obtain rfl := Hsp Hps
  simp only [Option.getD_some]
  wp_apply wp_Snapshot_GetMetadata_S $$ [$Hsnap] as %pm ⟨Hmd, Hsback⟩
  wp_apply wp_SnapshotMetadata_GetIndex_S pm _ _ $$ [$Hmd] as Hmd
  ihave Hsnap := Hsback $$ Hmd
  wp_apply wp_Snapshot_GetMetadata_S $$ [$Hsnap] as %pm ⟨Hmd, Hsback⟩
  wp_apply wp_SnapshotMetadata_GetTerm_S pm _ _ $$ [$Hmd] as Hmd
  ihave Hsnap := Hsback $$ Hmd
  try wp_auto
  wp_apply wp_raft_restore c _ _ _ sp sv cl Hrole Hvotes Hcl Hscope Hns
    $$ [$Hphys $Hsnap $Hcert] as %b %s1 ⟨Hphys, Hsnap, %Hres⟩
  ihave Hm := Hmback $$ [Hsnap]
  · simp only [snapOpt]; iapply ownSnapE_weaken $$ Hsnap
  rcases Hres with ⟨Hst, rfl, rfl⟩ | ⟨Hlt, Hin, Hmt, rfl, rfl⟩ | ⟨Hlt, Hin, Hnm, rfl, rfl⟩
  · -- obsolete: acknowledge the commit index
    wp_auto
    wp_apply raft.wp_load_idC $$ Hphys as Hphys
    wp_apply raft.wp_load_raftLogC $$ Hphys as Hphys
    icases ownRaftPhysC_log_same $$ Hphys with ⟨Hlog, Hlogback⟩
    icases ownRaftLog_struct $$ Hlog with ⟨%lv, Hl, %Hlv, Hlb⟩
    wp_auto
    ihave Hlog := Hlb $$ Hl
    ihave Hphys := Hlogback $$ Hlog
    wp_raft_logC
    icases msgPtsC_From_acc _ _ _ _ _ $$ Hm with ⟨%pfr, HFr, #cFr, HmB⟩
    wp_auto
    ihave Hm := HmB $$ HFr
    haveI : go.NotInterface go.int32 := ⟨by unfold go.int32; trivial⟩
    wp_apply wp_MessageType_Enum (W32 4)
    iintro %pty Hpty
    imod cellRO_alloc $$ Hpty with #cTy
    try wp_auto
    wp_apply raft.wp_load_raftLogC $$ Hphys as Hphys
    icases ownRaftPhysC_log_same $$ Hphys with ⟨Hlog, Hlogback⟩
    icases ownRaftLog_struct $$ Hlog with ⟨%lv2, Hl, %Hlv2, Hlb⟩
    wp_auto
    ihave Hlog := Hlb $$ Hl
    ihave Hphys := Hlogback $$ Hlog
    imod cellRO_alloc $$ «$v2» with #cIx
    imod msgOwnZ_lit0 _ «$a0_ptr» _ ⟨W32 4, m.From', 0, 0, 0, lv2.committed', 0, 0, false, 0⟩ ⊤
      $$ [«$a0»] with Hr
    · iframe «$a0» cTy cFr cIx
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      msg_nulls
    rw [Hlv2.1]
    wp_apply wp_raft_send _ _ _ _ _ _ [] none [] [] _ (Or.inl rfl)
      (appResp_sendOk id s1 m.From' s1.logst.committed Hfid (by first | exact Htz | simpa using Htz | simp_all)) (fun h => absurd h (by simp [MsgSnap]))
      (fun h => absurd h (by simp [MsgApp]))
      rfl (by tr_none) $$ [$Hphys $Hr] as Hphys
    · iapply tsSrc_ne; exact (fun h => absurd h (by simp [MsgSnap]))
    iapply HΦ $$ %_
    iframe Hphys
    ipureintro
    exact Or.inl ⟨Hst, rfl⟩
  · -- fast-forward: acknowledge the new commit index, the snapshot's
    wp_auto
    wp_apply raft.wp_load_idC $$ Hphys as Hphys
    wp_apply raft.wp_load_raftLogC $$ Hphys as Hphys
    icases ownRaftPhysC_log_same $$ Hphys with ⟨Hlog, Hlogback⟩
    icases ownRaftLog_struct $$ Hlog with ⟨%lv, Hl, %Hlv, Hlb⟩
    wp_auto
    ihave Hlog := Hlb $$ Hl
    ihave Hphys := Hlogback $$ Hlog
    wp_raft_logC
    icases msgPtsC_From_acc _ _ _ _ _ $$ Hm with ⟨%pfr, HFr, #cFr, HmB⟩
    wp_auto
    ihave Hm := HmB $$ HFr
    haveI : go.NotInterface go.int32 := ⟨by unfold go.int32; trivial⟩
    wp_apply wp_MessageType_Enum (W32 4)
    iintro %pty Hpty
    imod cellRO_alloc $$ Hpty with #cTy
    try wp_auto
    wp_apply raft.wp_load_raftLogC $$ Hphys as Hphys
    icases ownRaftPhysC_log_same $$ Hphys with ⟨Hlog, Hlogback⟩
    icases ownRaftLog_struct $$ Hlog with ⟨%lv2, Hl, %Hlv2, Hlb⟩
    wp_auto
    ihave Hlog := Hlb $$ Hl
    ihave Hphys := Hlogback $$ Hlog
    imod cellRO_alloc $$ «$v2» with #cIx
    imod msgOwnZ_lit0 _ «$a0_ptr» _ ⟨W32 4, m.From', 0, 0, 0, lv2.committed', 0, 0, false, 0⟩ ⊤
      $$ [«$a0»] with Hr
    · iframe «$a0» cTy cFr cIx
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      msg_nulls
    rw [Hlv2.1]
    wp_apply wp_raft_send _ _ _ _ _ _ [] none [] [] _ (Or.inl rfl)
      (appResp_sendOk id _ m.From' sv.Metadata'.Index' Hfid (by first | exact Htz | simpa using Htz | simp_all)) (fun h => absurd h (by simp [MsgSnap]))
      (fun h => absurd h (by simp [MsgApp]))
      rfl (by tr_none) $$ [$Hphys $Hr] as Hphys
    · iapply tsSrc_ne; exact (fun h => absurd h (by simp [MsgSnap]))
    iapply HΦ $$ %_
    iframe Hphys
    ipureintro
    exact Or.inr (Or.inl ⟨Hlt, Hin, Hmt, rfl⟩)
  · -- a restore: acknowledge the new last index, the snapshot's
    wp_auto
    wp_apply raft.wp_load_idC $$ Hphys as Hphys
    wp_apply raft.wp_load_raftLogC $$ Hphys as Hphys
    icases ownRaftPhysC_log_same $$ Hphys with ⟨Hlog, Hlogback⟩
    icases ownRaftLog_struct $$ Hlog with ⟨%lv, Hl, %Hlv, Hlb⟩
    wp_auto
    ihave Hlog := Hlb $$ Hl
    ihave Hphys := Hlogback $$ Hlog
    wp_raft_logC
    icases msgPtsC_From_acc _ _ _ _ _ $$ Hm with ⟨%pfr, HFr, #cFr, HmB⟩
    wp_auto
    ihave Hm := HmB $$ HFr
    haveI : go.NotInterface go.int32 := ⟨by unfold go.int32; trivial⟩
    wp_apply wp_MessageType_Enum (W32 4)
    iintro %pty Hpty
    imod cellRO_alloc $$ Hpty with #cTy
    try wp_auto
    wp_apply raft.wp_load_raftLogC $$ Hphys as Hphys
    icases ownRaftPhysC_log_same $$ Hphys with ⟨Hlog, Hlogback⟩
    wp_apply wp_raftLog_lastIndex $$ [$Hlog] as %li ⟨Hlog, %Hli⟩
    ihave Hphys := Hlogback $$ Hlog
    have Hli' : li = sv.Metadata'.Index' := by
      apply uint_Z_inj.1
      simp only [logRestore, List.length_nil, Int.natCast_zero, Int.add_zero] at Hli
      exact Hli
    subst Hli'
    try wp_auto
    imod cellRO_alloc $$ «$v2» with #cIx
    try wp_auto
    imod msgOwnZ_lit0 _ «$a0_ptr» _ ⟨W32 4, m.From', 0, 0, 0, sv.Metadata'.Index', 0, 0, false, 0⟩ ⊤
      $$ [«$a0»] with Hr
    · iframe «$a0» cTy cFr cIx
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      msg_nulls
    wp_apply wp_raft_send _ _ _ _ _ _ [] none [] [] _ (Or.inl rfl)
      (appResp_sendOk id _ m.From' sv.Metadata'.Index' Hfid (by first | exact Htz | simpa using Htz | simp_all)) (fun h => absurd h (by simp [MsgSnap]))
      (fun h => absurd h (by simp [MsgApp]))
      rfl (by tr_none) $$ [$Hphys $Hr] as Hphys
    · iapply tsSrc_ne; exact (fun h => absurd h (by simp [MsgSnap]))
    iapply HΦ $$ %_
    iframe Hphys
    ipureintro
    exact Or.inr (Or.inr ⟨Hlt, Hin, Hnm, rfl⟩)

end proof

end EtcdGrove
end Perennial

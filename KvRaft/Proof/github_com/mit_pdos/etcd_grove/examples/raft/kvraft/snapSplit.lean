/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/raft/kvraft/snapSplit.lean`. Lean-first (no Rocq
counterpart): the snapshot's index and term read, the log's start, then `holds`.
-/
module

public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.snapSplit
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.holds
public import KvRaft.Spec.go_etcd_io.raft.v3.raftpb.Snapshot__GetMetadata
public import KvRaft.Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__GetIndex
public import KvRaft.Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__GetTerm

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace kvraft

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

theorem snapSplit.wp_proof (wp_holds : holds.spec (GF := GF) (hG := hG))
    (wp_GetMetadata : raftpb.Snapshot.GetMetadata.spec (GF := GF) (hG := hG))
    (wp_GetIndex : raftpb.SnapshotMetadata.GetIndex.spec (GF := GF) (hG := hG))
    (wp_GetTerm : raftpb.SnapshotMetadata.GetTerm.spec (GF := GF) (hG := hG)) :
    snapSplit.spec (GF := GF) (hG := hG) := by
  intro p I sp dq sv
  wp_start as ⟨Himg, Hsn⟩
  ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_GetMetadata.1 sp dq sv $$ [$Hpb $Hsn] as %pm ⟨Hsm, Hback⟩
  try wp_auto
  iunfold ownImage at Himg
  icases Himg with ⟨%hsp, %sp', %es, Himg⟩
  iNamed Himg
  try wp_auto
  wp_apply wp_GetIndex pm dq sv.Metadata' $$ [$Hpb $Hsm] as Hsm
  try wp_auto
  ihave Himg : ownImage p I $$ [Hhs Hsnap Hprev HprevTerm Hents]
  · iunfold ownImage
    iexists hsp, sp', es
    iframe # ∗
    ipureintro; exact ⟨Hwf, Hnn⟩
  wp_if_destruct
  · wp_apply wp_GetIndex pm dq sv.Metadata' $$ [$Hpb $Hsm] as Hsm
    wp_apply wp_GetTerm pm dq sv.Metadata' $$ [$Hpb $Hsm] as Hsm
    wp_apply wp_holds p I sv.Metadata'.Index' sv.Metadata'.Term' $$ [$Hpkg $Himg] as %b ⟨%Hb, Himg⟩
    try wp_auto
    iapply HΦ
    iframe Himg
    isplitr
    · ipureintro
      subst Hb
      unfold SnapSplitP
      have : uint.nat I.prev < uint.nat sv.Metadata'.Index' := by word
      by_cases h : imgHoldsAt I sv.Metadata'.Index' sv.Metadata'.Term' <;> simp [h, this]
    iapply Hback $$ Hsm
  · try wp_auto
    iapply HΦ
    iframe Himg
    isplitr
    · ipureintro
      symm; simp only [decide_eq_false_iff_not]
      intro ⟨h1, _⟩; apply Hif; word
    iapply Hback $$ Hsm

end proof

end kvraft
end EtcdGrove
end Perennial

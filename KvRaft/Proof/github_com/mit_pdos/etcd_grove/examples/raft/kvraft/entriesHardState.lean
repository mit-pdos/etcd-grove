/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/raft/kvraft/entriesHardState.lean`. Lean-first
(no Rocq counterpart): the image's fields read, the commit's three `if`s joined each at "`commit` holds
`entriesCommit`'s value so far", the new hard state's cells frozen (`hsRO_of_struct`).
-/
module

public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.entriesHardState
public import KvRaft.Spec.go_etcd_io.raft.v3.raftpb.HardState__GetTerm
public import KvRaft.Spec.go_etcd_io.raft.v3.raftpb.HardState__GetVote
public import KvRaft.Spec.go_etcd_io.raft.v3.raftpb.HardState__GetCommit
public import KvRaft.Spec.go_etcd_io.raft.v3.raftpb.Snapshot__GetMetadata
public import KvRaft.Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__GetIndex

@[expose] public section

set_option linter.iris.style.nameCheck false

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

/-- The getters of a hard state that may be `nil` (the zero one). -/
private theorem wp_hsOpt_get (wp_GetTerm : raftpb.HardState.GetTerm.spec (GF := GF) (hG := hG))
    (wp_GetVote : raftpb.HardState.GetVote.spec (GF := GF) (hG := hG))
    (wp_GetCommit : raftpb.HardState.GetCommit.spec (GF := GF) (hG := hG))
    (p : Loc) (hs : HardStateM) :
    ({{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb ∗ hsOpt p hs }}
      (App (Val (p @!! go.GoType.PointerType raftpb.HardState.ty @!! go!"GetTerm")) (Val #()))
    {{ RET #hs.Term'; True }}) ∧
    ({{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb ∗ hsOpt p hs }}
      (App (Val (p @!! go.GoType.PointerType raftpb.HardState.ty @!! go!"GetVote")) (Val #()))
    {{ RET #hs.Vote'; True }}) ∧
    ({{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb ∗ hsOpt p hs }}
      (App (Val (p @!! go.GoType.PointerType raftpb.HardState.ty @!! go!"GetCommit")) (Val #()))
    {{ RET #hs.Commit'; True }}) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · iintro %Φ ⟨#Hpkg, H⟩ HΦ
    iunfold hsOpt at H
    icases H with (%H | #H)
    · obtain ⟨rfl, rfl⟩ := H
      first
        | iapply wp_GetTerm.2 $$ [$Hpkg] [HΦ]
        | iapply wp_GetVote.2 $$ [$Hpkg] [HΦ]
        | iapply wp_GetCommit.2 $$ [$Hpkg] [HΦ]
      iexact HΦ
    · first
        | iapply wp_GetTerm.1 p hs $$ [$Hpkg $H] [HΦ]
        | iapply wp_GetVote.1 p hs $$ [$Hpkg $H] [HΦ]
        | iapply wp_GetCommit.1 p hs $$ [$Hpkg $H] [HΦ]
      iexact HΦ
theorem entriesHardState.wp_proof
    (wp_GetTerm : raftpb.HardState.GetTerm.spec (GF := GF) (hG := hG))
    (wp_GetVote : raftpb.HardState.GetVote.spec (GF := GF) (hG := hG))
    (wp_GetCommit : raftpb.HardState.GetCommit.spec (GF := GF) (hG := hG))
    (wp_GetMetadata : raftpb.Snapshot.GetMetadata.spec (GF := GF) (hG := hG))
    (wp_MdGetIndex : raftpb.SnapshotMetadata.GetIndex.spec (GF := GF) (hG := hG)) :
    entriesHardState.spec (GF := GF) (hG := hG) := by
  intro ip M pc
  wp_start as HM
  have Hhs := wp_hsOpt_get wp_GetTerm wp_GetVote wp_GetCommit
  iunfold ownImage at HM
  icases HM with ⟨%hsp, %sp, %es, HM⟩
  iNamed HM
  ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  try wp_auto
  wp_apply wp_GetMetadata.1 sp _ M.snap $$ [$Hpb $HsnapO] as %pm ⟨Hpm, -⟩
  wp_apply wp_MdGetIndex pm _ _ $$ [$Hpb $Hpm] as -
  try wp_auto
  -- the commit: raised to the snapshot's index, then to the log's start
  wp_join iprop(∃ c : w64, commit_ptr ↦ c ∗ si_ptr ↦ M.snap.Metadata'.Index' ∗ ⌜c = (if uint.Z pc < uint.Z M.snap.Metadata'.Index'
      then M.snap.Metadata'.Index' else pc)⌝) with [commit si] as ⟨%c1, commit, si, %Hc1⟩
  · try wp_auto
    iexists _; iframe; ipureintro; rw [ite_eq_left (by word)]
  · iexists _; iframe; ipureintro; rw [ite_eq_right (by word)]
  wp_join iprop(∃ c : w64, commit_ptr ↦ c ∗ m_ptr ↦ ip ∗ ip.[KImage, go!"prev"] ↦ M.prev ∗ ⌜c = (if uint.Z c1 < uint.Z M.prev
      then M.prev else c1)⌝) with [commit m Hprev] as ⟨%c2, commit, m, Hprev, %Hc2⟩
  · try wp_auto
    iexists _; iframe; ipureintro; rw [ite_eq_left (by word)]
  · iexists _; iframe; ipureintro; rw [ite_eq_right (by word)]
  wp_apply (Hhs hsp M.hs).2.2 $$ [$Hpb $HhsO]
  try wp_auto
  wp_join iprop(∃ c : w64, commit_ptr ↦ c ∗ m_ptr ↦ ip ∗ ip.[KImage, go!"hs"] ↦ hsp ∗ ⌜c = (if uint.Z M.hs.Commit' < uint.Z c2
      then M.hs.Commit' else c2)⌝) with [commit m Hhs] as ⟨%c3, commit, m, Hhs, %Hc3⟩
  · try wp_auto
    wp_apply (Hhs hsp M.hs).2.2 $$ [$Hpb $HhsO]
    try wp_auto
    isplitr
    · ipureintro; rfl
    iexists _; iframe; ipureintro; rw [ite_eq_left (by word)]
  · iexists _; iframe; ipureintro; rw [ite_eq_right (by word)]
  have Hc : c3 = entriesCommit M pc := by
    unfold entriesCommit; simp only; rw [Hc3, Hc2, Hc1]
  iapply wp_fupd
  wp_apply (Hhs hsp M.hs).1 $$ [$Hpb $HhsO]
  try wp_auto
  wp_apply (Hhs hsp M.hs).2.1 $$ [$Hpb $HhsO]
  try wp_auto
  imod cellRO_alloc _ _ $$ «$v0» with #cT
  imod cellRO_alloc _ _ $$ «$v1» with #cV
  imod cellRO_alloc _ _ $$ «$v2» with #cC
  imod hsRO_of_struct «$r0_ptr» ⟨zeroValDef, «$v0_ptr», «$v1_ptr», «$v2_ptr», slice.nil, 0⟩
    (entriesHS M pc) ⊤ rfl $$ [«$r0»] with #Hro
  · iframe «$r0»; simp only [entriesHS]; rw [← Hc]; iframe cT cV cC
  imodintro
  iapply HΦ
  iframe Hro
  iunfold ownImage
  iexists hsp, sp, es
  iframe # ∗
  ipureintro; exact Hwf

end proof

end kvraft
end EtcdGrove
end Perennial

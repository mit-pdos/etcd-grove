/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/raft/kvraft/splitAllowed.lean`. Lean-first (no
Rocq counterpart): the getters of the two hard states, through the `&&`s.
-/
module

public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.splitAllowed
public import KvRaft.Spec.go_etcd_io.raft.v3.raftpb.HardState__GetTerm
public import KvRaft.Spec.go_etcd_io.raft.v3.raftpb.HardState__GetVote
public import KvRaft.Spec.go_etcd_io.raft.v3.raftpb.HardState__GetCommit

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace kvraft

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.IntoValInj GoString]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions] [KdStor GF]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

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
theorem splitAllowed.wp_proof
    (wp_GetTerm : raftpb.HardState.GetTerm.spec (GF := GF) (hG := hG))
    (wp_GetVote : raftpb.HardState.GetVote.spec (GF := GF) (hG := hG))
    (wp_GetCommit : raftpb.HardState.GetCommit.spec (GF := GF) (hG := hG)) :
    splitAllowed.spec (GF := GF) (hG := hG) := by
  intro snap hsp prevp hs prev
  wp_start as ⟨#Hh, #Hp⟩
  have Hg := wp_hsOpt_get wp_GetTerm wp_GetVote wp_GetCommit
  ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  cases snap
  · try wp_auto
    wp_apply (Hg hsp hs).1 $$ [$Hpb $Hh]
    wp_apply (Hg prevp prev).1 $$ [$Hpb $Hp]
    try wp_auto
    wp_if_destruct
    · wp_apply (Hg hsp hs).2.1 $$ [$Hpb $Hh]
      wp_apply (Hg prevp prev).2.1 $$ [$Hpb $Hp]
      try wp_auto
      iapply HΦ
      ipureintro; simp
    · try wp_auto
      iapply HΦ
      ipureintro; simp
  · try wp_auto
    iapply HΦ
    ipureintro; rfl

end proof

end kvraft
end EtcdGrove
end Perennial

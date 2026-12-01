-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/go_etcd_io/raft/v3/raftLog__entries.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Port of `election_proof/proof_raftLog__entries.v`.
-/
module

public import KvRaft.Spec.go_etcd_io.raft.v3.raftLog__entries
public import KvRaft.Spec.go_etcd_io.raft.v3.raftLog__lastIndex
public import KvRaft.Spec.go_etcd_io.raft.v3.raftLog__slice

@[expose] public section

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

theorem raftLog.entries.wp_proof
    (wp_raftLog_lastIndex : raftLog.lastIndex.spec (GF := GF) (hG := hG))
    (wp_raftLog_slice : raftLog.slice.spec (GF := GF) (hG := hG)) :
    raftLog.entries.spec (GF := GF) (hG := hG) := by
  intro l ls i maxSize k Hlo
  wp_start as Hlog
  iNamed Hlog
  wp_auto
  icases ownRaftLog_nowrap l ls $$ Hlog with ⟨%Hnw, Hlog⟩
  wp_apply wp_raftLog_lastIndex l ls $$ [$Hlog] as %li ⟨Hlog, %Hli⟩
  -- (#66 T2 phase 4a) a known compaction point is at most the last index
  imod ownRaftLog_storPast_le l ls k $$ Hlog Hk with ⟨%Hkl, Hlog⟩
  wp_if_destruct
  · -- `i` is past the end: `nil` and no error; the log is untouched.
    iapply HΦ $$ %_ %_ %interface.nil
    iframe Hlog
    ileft
    isplitr
    · ipureintro; rfl
    isplitl
    · iapply entsCutRO_nil
    · ipureintro
      exact ⟨fun e He => absurd He (List.not_mem_nil), List.nil_prefix,
        fun hs => by have := Hkl hs; word⟩
  · wp_apply wp_raftLog_lastIndex l ls $$ [$Hlog] as %li2 ⟨Hlog, %Hli2⟩
    wp_apply wp_raftLog_slice l ls _ _ _ k (by word) $$ [$Hlog $Hk] as %sl %es %err ⟨Hlog, Hr⟩
    iapply HΦ $$ %sl %es %err
    iframe Hlog
    icases Hr with (⟨%Herr, Hsl, %Hes, -⟩ | ⟨%Hle, #He, #Hc⟩)
    · obtain ⟨-, -, Hin, Hpre, Hklo⟩ := Hes
      ileft
      iframe Hsl
      ipureintro
      exact ⟨Herr, Hin, Hpre, Hklo⟩
    iright
    iframe He Hc
    ipureintro; exact Hle

end proof

end EtcdGrove
end Perennial

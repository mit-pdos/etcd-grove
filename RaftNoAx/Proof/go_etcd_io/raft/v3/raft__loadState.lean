-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/raft__loadState.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Port of `election_proof/proof_raft__loadState.v`.
-/
module

public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.HardState__GetCommit
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.HardState__GetTerm
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.HardState__GetVote
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__loadState
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftLog__lastIndex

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

theorem raft.loadState.wp_proof
    (wp_raftLog_lastIndex : raftLog.lastIndex.spec (GF := GF) (hG := hG))
    (wp_HardState_GetCommit : raftpb.HardState.GetCommit.spec (GF := GF) (hG := hG))
    (wp_HardState_GetTerm : raftpb.HardState.GetTerm.spec (GF := GF) (hG := hG))
    (wp_HardState_GetVote : raftpb.HardState.GetVote.spec (GF := GF) (hG := hG)) :
    raft.loadState.spec (GF := GF) (hG := hG) := by
  intro cfg r id s hp hs Hc Hle HnlL
  wp_start as ⟨Hphys, #Hhs⟩
  wp_auto
  wp_apply wp_HardState_GetCommit.1 hp hs $$ [$Hhs]
  -- Each `r.raftLog.f` loads the pointer through the struct first, so the log is taken
  -- out and put back around each use; the first two put it back unchanged.
  wp_apply raft.wp_load_raftLog $$ Hphys as Hphys
  icases ownRaftPhys_log_same $$ Hphys with ⟨HL, Hlogback⟩
  ihave ⟨%Hnw, HL⟩ := ownRaftLog_nowrap $$ HL
  icases ownRaftLog_struct $$ HL with ⟨%lv, Hl, %Hlv, HLback⟩
  wp_auto
  ihave HL := HLback $$ Hl
  ihave Hphys := Hlogback $$ HL
  have Hll : uint.Z (logLast s.logst)
      = uint.Z s.logst.prev.index' + (s.logst.sents.length : Int)
        + (s.logst.uents.length : Int) := by
    simp only [logLast]; word
  rw [Hll] at Hc
  rw [decide_eq_false (by rw [Hlv.1]; omega)]
  wp_auto
  -- `r.raftLog.lastIndex()`
  wp_apply wp_HardState_GetCommit.1 hp hs $$ [$Hhs]
  wp_apply raft.wp_load_raftLog $$ Hphys as Hphys
  icases ownRaftPhys_log_same $$ Hphys with ⟨HL, Hlogback⟩
  wp_apply wp_raftLog_lastIndex $$ [$HL] as %li ⟨HL, %Hli⟩
  ihave Hphys := Hlogback $$ HL
  rw [decide_eq_false (by omega)]
  wp_auto
  -- `r.raftLog.committed = state.Commit`
  wp_apply wp_HardState_GetCommit.1 hp hs $$ [$Hhs]
  wp_apply raft.wp_load_raftLog $$ Hphys as Hphys
  icases ownRaftPhys_log_at $$ Hphys with ⟨HL, %Hgh0, Hlogback⟩
  iNamed HL
  wp_auto
  ihave HL : ownRaftLog s.log { s.logst with committed := hs.Commit' } $$
      [Hl HStorage Huents Huents_cap]
  · reseal_raftLog
    all_goals first
      | exact FrOk.of_le Hfr rfl rfl Hc.1 (Int.le_refl _)
          (DtOk.mono Hfr.2.2 Hc.1 (fun _ _ h => ⟨h, rfl⟩))
      | word
  ihave Hphys := Hlogback $$ %_ HL %(LogGhOk.of_fields Hgh0 rfl rfl rfl rfl rfl (hcm := Hc.1))
    %(fun _ => logLast_le_of_fields rfl rfl rfl)
    %(fun _ _ => TermsKept.of_eq rfl rfl Hc.1)
  wp_apply wp_HardState_GetTerm.1 hp hs $$ [$Hhs]
  wp_apply raft.wp_store_Term cfg r id { s with logst := { s.logst with committed := hs.Commit' } }
    hs.Term' Hle (fun h => absurd h HnlL) $$ Hphys as Hphys
  wp_apply wp_HardState_GetVote.1 hp hs $$ [$Hhs]
  wp_apply raft.wp_store_Vote $$ Hphys as Hphys
  iapply HΦ
  iexact Hphys

end proof

end EtcdGrove
end Perennial

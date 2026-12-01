-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/raft__handleHeartbeat.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Port of election_proof/proof_raft__handleHeartbeat.v.

raft v3.7 (stage R4): the request is a pointer at any fraction, read by `GetCommit`/`GetContext`
and given back; the response `&pb.Message{To: m.From, Type: MsgHeartbeatResp.Enum(), Context:
m.GetContext()}` shares the request's `From` cell and `Context` bytes (both read-only), built
owned by `msgOwn_lit` (`LemmasSendR.lean`).
-/
module

public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__handleHeartbeat
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftLog__commitTo
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__send
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.Message__GetCommit
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.Message__GetContext
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.MessageType__Enum
public import RaftNoAx.Proof.go_etcd_io.raft.v3.LemmasSendRB
public import RaftNoAx.Proof.go_etcd_io.raft.v3.TracedSend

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

theorem raft.handleHeartbeat.wp_proof
    (wp_raftLog_commitTo : raftLog.commitTo.spec (GF := GF) (hG := hG))
    (wp_raft_send : raft.send.spec (GF := GF) (hG := hG))
    (wp_GetCommit : raftpb.Message.GetCommit.spec (GF := GF) (hG := hG))
    (wp_GetContext : raftpb.Message.GetContext.spec (GF := GF) (hG := hG))
    (wp_MessageType_Enum : raftpb.MessageType.Enum.spec (GF := GF) (hG := hG)) :
    raft.handleHeartbeat.spec (GF := GF) (hG := hG) := by
  intro c r id s ml dq dqe cap m ents sn cl rs G G' Hcommit Hfrom Htz Hctx
  wp_start as H
  iNamed H
  wp_auto
  wp_apply wp_GetCommit.1 $$ [$Hm] as Hm
  wp_apply raft.wp_load_raftLogC $$ Hphys as Hphys
  icases ownRaftPhysC_log_at c r id s $$ Hphys with ⟨Hlog, %Hgh0, Hlogback⟩
  wp_apply wp_raftLog_commitTo _ _ _ Hcommit $$ [$Hlog] as Hlog
  ihave Hphys := Hlogback $$ Hlog %(LogGhOk.of_fields Hgh0 rfl rfl rfl rfl rfl
    (hcm := plogCommitTo_ge _ _))
    %(fun _ => logLast_le_of_fields rfl rfl rfl)
    %(fun _ _ => TermsKept.of_eq rfl rfl)
  try wp_auto
  icases msgPtsC_From_acc _ _ _ _ _ $$ Hm with ⟨%pfr, HFr, #cFr, HmB⟩
  wp_auto
  ihave Hm := HmB $$ HFr
  haveI : go.NotInterface go.int32 := ⟨by unfold go.int32; trivial⟩
  wp_apply wp_MessageType_Enum (W32 9)
  iintro %pty Hpty
  imod cellRO_alloc $$ Hpty with #cTy
  wp_auto
  wp_apply wp_GetContext.1 $$ [$Hm] as %cs ⟨#Hcs, Hm⟩
  try wp_auto
  imod msgOwnZ_lit s.gh.sn.sz «$a0_ptr» _ ⟨W32 9, m.From', 0, 0, 0, 0, 0, 0, false, 0⟩ cl ⊤ Hctx
    $$ [«$a0»] with Hr
  · iframe «$a0» cTy cFr Hcs
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
    msg_nulls
  have Hok : ∀ s' : NState, s'.term ≠ W64 0 → SendOk id s' ⟨W32 9, m.From', 0, 0, 0, 0, 0, 0, false, 0⟩ [] cl
      [{ Msg.plain .heartbeatResp id m.From' s'.term false with ctx := cl }] := fun s' hs' =>
    Or.inr (Or.inl ⟨.heartbeatResp, Or.inr (Or.inr (Or.inr rfl)), rfl, rfl, Hfrom, hs', fun h => absurd h (by simp [MsgApp]), rfl⟩)
  ihave Hgate := Hgate $$ HG
  have Hns : s.gh.tr ≠ none → ∃ ty, mtypeOf (W32 9) = some ty ∧ ty ≠ MsgType.snap := fun _ => mtypeOf_send_eq rfl
  wp_apply wp_raft_send c r id
    { s with logst := { s.logst with committed := plogCommitTo s.logst.committed m.Commit' } }
    «$a0_ptr» _ [] none cl [] _ G' (Or.inl rfl) (Hok _ (by first | exact Htz | simpa using Htz | simp_all))
    (fun h => absurd h (by simp [MsgSnap]))
      (fun h => absurd h (by simp [MsgApp])) rfl Hns $$ [Hphys $Hr Hgate] as ⟨Hphys, HG'⟩
  · isplitl [Hphys]
    · iexact Hphys
    isplitr
    · iapply tsSrc_ne; exact (fun h => absurd h (by simp [MsgSnap]))
    iapply hookGateOpt_congr s.gh.tr _ r
      (sendOutGate id { s with logst :=
            { s.logst with committed := plogCommitTo s.logst.committed m.Commit' } } c MsgHeartbeatResp
          [{ Msg.plain .heartbeatResp id m.From' s.term false with ctx := cl }]) _ G' rfl (by rfl)
    iexact Hgate
  try wp_auto
  iapply HΦ
  iframe Hm HG'
  iapply ownRaftPhysC_eq c r id _ (heartbeatResult id s m cl) (by cases s; rfl) $$ Hphys

end proof

end EtcdGrove
end Perennial

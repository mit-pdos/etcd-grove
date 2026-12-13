-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/RawNode__TransferLeader.lean` (etc/copy-part.py; rerun it, do not edit).
/- Lean-first (no Rocq counterpart), 2026-10-13. 
raft v3.7 (2026-10-16, stage R5): the message is a fresh `&pb.Message{Type: MsgTransferLeader.Enum(), ...}`,
its scalar fields fresh cells, built as `msgIn` (`msgOwn_lit0`, `msgOwn_to_msgIn`) and given to
`Step` for good. -/
module

public import RaftNoAx.Spec.go_etcd_io.raft.v3.RawNode__TransferLeader
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__Step
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.MessageType__Enum
public import RaftNoAx.Proof.go_etcd_io.raft.v3.LemmasRawnodeR
public import RaftNoAx.Proof.go_etcd_io.raft.v3.LemmasP3bXw
-- `Step.commit_mono`
public import RaftNoAx.Proof.go_etcd_io.raft.v3.Protocol.Facts
public import RaftNoAx.Proof.go_etcd_io.raft.v3.TracedUntracedRaftStep

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3
open RawNodeOwnAccess

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- A premise of `Step` about another message type. -/
local macro "msg_ne" : tactic => `(tactic| (intro Hc; simp [MsgHup, MsgVote, MsgVoteResp,
  MsgPreVote, MsgPreVoteResp, MsgApp, MsgHeartbeat, MsgAppResp, MsgHeartbeatResp,MsgCheckQuorum, MsgSnap,
  MsgBeat, MsgProp, MsgStorageAppendResp, MsgStorageApplyResp, MsgReadIndex,
  MsgReadIndexResp, MsgForgetLeader, MsgUnreachable, MsgSnapStatus, MsgTimeoutNow,
  MsgTransferLeader] at Hc))

/-- `Step` on the literal message: a local message, the term unchanged. -/
theorem RawNode.TransferLeader.wp_proof
    (wp_raft_Step : raft.Step.spec (GF := GF) (hG := hG))
    (wp_MessageType_Enum : raftpb.MessageType.Enum.spec (GF := GF) (hG := hG)) :
    RawNode.TransferLeader.spec (GF := GF) (hG := hG) := by
  -- (2026-11-10, Q8 stage 1 slice 11) `Step`'s untraced instance (`TracedUntracedRaftStep.lean`)
  have wp_raft_Step := raft.Step.untraced wp_raft_Step
  intro γ rn id rs transferee HtrG
  wp_start as H
  iNamed H
  iNamed Hrn
  wp_auto_lc 1
  haveI : go.NotInterface go.int32 := ⟨by unfold go.int32; trivial⟩
  wp_apply wp_MessageType_Enum (W32 13) as %pty Hpty
  imod cellRO_alloc $$ Hpty with #cTy
  imod cellRO_alloc $$ «$v1» with #cFr
  imod msgOwnZ_lit0 true «$a0_ptr» _ ({ (zero_val MessageM) with Type' := W32 13, From' := transferee } : MessageM) ⊤ $$ [«$a0»] with Hm
  · iframe «$a0» cTy cFr
    isplitr
    · ipureintro; simp
    msg_nulls
  -- (out_size C3) a literal without entries or context: at a content of bounded size
  ihave Hm := msgOwnZ_to_msgInC _ _ _ (by simp [MsgApp]) $$ Hm
  imod rdCred_zero_upd (GF := GF) γ with Hcr
  icases ownRaftPhysC_preFacts cf rnv.raft' id s (Hpvoff.guard rs.capplied gc (ds := ds)) $$ Hphys with ⟨%Hpf, Hphys⟩
  icases ownRaftPhysC_sn cf rnv.raft' id s $$ Hphys with ⟨%Hns0, Hphys⟩
  wp_apply wp_raft_Step cf _ γ _ id s «$a0_ptr» ({ (zero_val MessageM) with Type' := W32 13, From' := transferee } : MessageM) [] [] none []
    (by simp [StepMsg, stepMsgTypes, MsgTransferLeader]) 
    (by msg_ne) (by msg_ne) (by msg_ne) (by msg_ne) (by msg_ne) (by msg_ne)
    (by msg_ne) (by msg_ne) (by msg_ne) (by msg_ne) (by msg_ne) (by msg_ne)
    (by msg_ne) (by msg_ne) (by msg_ne) (by msg_ne)
    (⟨fun h => absurd h (by msg_ne), fun h => absurd h (by msg_ne), fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ : RestMsgOk s _ [] []) Hwf
    (GMode.Pre.of_facts Hpf (by msg_ne) (by msg_ne) (RNMode.toG_tie Hcftie)) (fun h => absurd h (by msg_ne))
    (by tr_none) (PeRec.of_ne (by msg_ne) (by msg_ne)) $$ [$Hphys $Hghost $Hlc1 Hcr Hm]
  · -- the message: no entries, no `Context`, no snapshot
    have hP : (W32 13 : w32) ≠ MsgProp := by simp [MsgProp]
    simp only [hP, ↓reduceIte, named]
    -- (raft-final phase 2) unstamped: no transfer witness needed
    isplitr
    · imodintro
      iintro %h
      exact (h.2 rfl).elim
    -- (2026-12-01, T2 phase 4b) F3: neither an append nor a snapshot
    isplitr
    · iapply msgF3s_of_ne _ _ (by first | msg_ne | simp [MsgApp] | decide) (by first | msg_ne | simp [MsgSnap] | decide)
    isplitl [Hm]
    · isplitl [Hm]
      · iapply msgInC_flag true _ (fun _ => rfl) _ _ _ $$ Hm
      repeat (isplitr; · first | itrivial | (ipureintro; simp) | (ipureintro; msg_ne))
      imodintro
      iintro %ty %Hty
      rw [show mtypeOf (W32 13) = none from rfl] at Hty
      cases Hty
    isplitl [Hcr]
    · rw [ite_eq_right (by msg_ne)]; iexact Hcr
    imodintro
    iintro %Hc
    simp [MsgSnap] at Hc
  have hP : (W32 13 : w32) ≠ MsgProp := by simp [MsgProp]
  simp only [hP]
  iintro %err %s' %c' %md' ⟨Hphys, Hghost, %Hwf', %Href, %Hcc, -, -, %Hxwf, %Htm, -, -, %Hslg, Herr⟩
  have Hc := Href.commit_mono
  have e1 := Href.keep (by msg_ne) (by msg_ne) (fun h => absurd h (by msg_ne)); subst e1
  have e2 := Hcc (by msg_ne); subst c'
  wp_auto
  -- (raft-final phase 2) the forward may record `(lead, term)` in `xw` (`"%Hxwframe"`): `NetFrame` at
  -- the ghost state before the step, which the step changes only in `xw`
  obtain ⟨⟨Ha, Hsn, Hu, Hpv, Hsd, Hsg, Hpre, -, Hfl', Hap'⟩, Hgx, -⟩ := Hxwf (.inl rfl)
  simp only at Ha Hsn Hu Hpv Hsd Hsg Hpre Hfl' Hap'
  icases ownRaftPhysC_sn cf rnv.raft' id s' $$ Hphys with ⟨%Hsn1, Hphys⟩
  have Hsneq : s'.gh.sn = s.gh.sn := by rw [Hgx]
  have Htceq : s'.gh.tc = s.gh.tc := by rw [Hgx]
  obtain ⟨Ht1, -, Ht3, Hip4, -, Hpcs⟩ := Htm (by msg_ne)
  have Ht3 := Ht3 (by msg_ne) (by msg_ne) (by msg_ne)
  have H0 : uint.Z (zero_val MessageM).Term' = 0 := rfl
  simp only [H0] at Ht3
  have Htrm' : rs.term = s'.term := by
    rw [Htrm]
    have h0 : 0 ≤ uint.Z s.term := by word
    have h2 : uint.Z s'.term ≤ uint.Z s.term := by
      omega
    word
  ihave #Hstr' := ackInv_keep (rs' := rs) γ rfl Hstok Ht1 Hpv Hsn (logStoreRec_stored Hsd) (Hip4 (by msg_ne)) $$ Hstrecs
  icases Herr with (%Herr | ⟨%Hc', -⟩)
  · iapply HΦ
    simp only [named]
    
    ihave #Hhist' := restoredSnapHistory_keep γ id Hsd $$ Hhist
    ihave Hledger' := restoreLedger_keep γ id rs.sn (s := s) (s' := s')
      (by first | exact Href.voteLe.1 | exact Hcv.1.voteLe.1 | exact Hvr.1 | omega)
      (logStoreRec_ksn Hsd) (by first | exact Href.commit_mono | exact Hcv.commit | exact Hc) (by first | exact Href.snapQueue | exact Hcv.queue | exact Hcv.1.snapQueue) $$ Hledger
    ihave #Hsloc' := snapLocOk_keep γ id (.inl Hsn) $$ Hsloc
    -- (2026-12-04, session bp5) a boot-pending node stays one (`ownRawNode_bootPendR`)
    icases ownRawNode_bootPendR γ rs gc fp ds cf rnv.raft' id s'
        (fun hd hb => BootPendR.pre_step ((Hcftie hd).2.2 hb) rfl Hpcs.2.2 Hc) $$ Hphys Hghost
      with ⟨%Hbp', Hphys, Hghost⟩
    iapply ownRawNode_intro γ rn id rs s' cf fp rnv sv hprev steps (Hcftie := RNTie.mono Hcftie rfl rfl rfl rfl fun hd hb _ => Hbp' hd hb) Hwf' Hin
      Hasync (by rw [Ha]; exact Hdlen) (by rw [Hu]; exact Hunp) (by rw [Hsn]; exact Hsnap)
      (stepsOk_mono_le s s' _ Ht1 ⟨Hpv, (logStoreRec_stored Hsd)⟩ Hc Ha (Int.le_of_eq (congrArg _ Htceq.symm)) Hstok) Htrm'
      (by rw [Hsg]; exact ⟨Hstor.1, by rw [Hsn1.2, Hsneq, ← Hns0.2]; exact Hstor.2⟩)
      (Hpvoff.step_gxw rfl rfl Hpre Hgx (by rw [← Htrm', Htrm]; exact Hpvoff.2.2.1) Hpcs
          (by msg_ne))
      (by rw [Hgx]; exact Hrs_out) (by rw [Hgx]; exact Hrs_unst) (Int.le_trans Hrs_clb Hc)
        (RNFl.keep Hrnfl Hfl' Hap' Ha) (by
          have H := Hloan.step_gxw (b := false) rs.term Hgx
            (fun _ => ⟨.inl Hsn, Hfl', logStoreRec_stored Hsd, Hu, Ha, Hc⟩) ⟨Hsn, Hc⟩
          simp only [Bool.or_false] at H
          exact H)
      (Hsdt.ofRec Hsn Hsd) Hrole
        (Hphs.keep rfl rfl rfl (HsLe.of_step Href.voteLe Hc) Hsn (.inl (Hip4 (by msg_ne))))
        (by rw [Hgx]; exact Hgtr) (by rw [Hgx]; exact Hglq) $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hpend Hdeliv Hstr' Hloanc Hsloc' Hhist' Hledger' [Hdur] Hdd
    · -- (durability stage II (i)) the step keeps `durTie`'s fields
      iapply durTie_congr γ (rs := rs) (s := s) (by rfl) (by rfl) Hsn Hpv (logStoreRec_stored Hsd) Ht1 (Hip4 (by msg_ne)) (Hslg.2 (by msg_ne) (by msg_ne)) $$ Hdur
    
  · exfalso; revert Hc'; msg_ne

end proof

end EtcdGrove
end Perennial

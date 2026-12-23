/-
Ported from dsverify-lab examples/hraft/proof/HrVerify/Proof/github_com/hashicorp/raft/Raft__installSnapshot.lean (241f27e).
-/
/-
The proof of `raft.(*Raft).installSnapshot` (stage 3, snap's riskiest step): the pending install
through the sink's `Close` (`snapProof.install_commit`), the FSM goroutine's restore (`fsmRestoreP`),
`setLastApplied` (`snapProof.install_applied_au`), the keep/discard step and the compaction.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.OmegaOnly
public import Hraft.Spec.github_com.hashicorp.raft.Raft__installSnapshot
public import Hraft.Proof.github_com.hashicorp.raft.core.SnapFire
public import Hraft.Spec.github_com.hashicorp.raft.raftState__getCurrentTerm
public import Hraft.Spec.github_com.hashicorp.raft.raftState__getLastApplied
public import Hraft.Spec.github_com.hashicorp.raft.raftState__setLastApplied
public import Hraft.Spec.github_com.hashicorp.raft.raftState__setLastSnapshot
public import Hraft.Spec.github_com.hashicorp.raft.raftState__getLastLog
public import Hraft.Spec.github_com.hashicorp.raft.raftState__setLastLog
public import Hraft.Spec.github_com.hashicorp.raft.Raft__setState
public import Hraft.Spec.github_com.hashicorp.raft.Raft__setCurrentTerm
public import Hraft.Spec.github_com.hashicorp.raft.Raft__setLeader
public import Hraft.Spec.github_com.hashicorp.raft.Raft__setLastContact
public import Hraft.Spec.github_com.hashicorp.raft.Raft__setLatestConfiguration
public import Hraft.Spec.github_com.hashicorp.raft.Raft__setCommittedConfiguration
public import Hraft.Spec.github_com.hashicorp.raft.Raft__compactLogs
public import Hraft.Spec.github_com.hashicorp.raft.DecodeConfiguration
public import Hraft.Spec.github_com.hashicorp.raft.Raft__processConfigurationLogEntry
public import Hraft.Spec.github_com.hashicorp.raft.RPC__Respond
public import Hraft.Spec.github_com.hashicorp.raft.getSnapshotVersion
public import Hraft.Spec.github_com.hashicorp.raft.newCountingReader
public import Hraft.Spec.github_com.hashicorp.raft.countingReader__Read
public import Hraft.Spec.github_com.hashicorp.raft.startSnapshotRestoreMonitor
public import Hraft.Spec.github_com.hashicorp.raft.snapshotRestoreMonitor__StopAndWait
public import Hraft.Proof.github_com.hashicorp.raft.InstallBase
public import Hraft.Proof.github_com.hashicorp.raft.FutBase
public import Hraft.Spec.github_com.hashicorp.raft.deferError__respond
public import Hraft.Spec.github_com.hashicorp.raft.deferError__Error
public import Hraft.Proof.github_com.hashicorp.raft.handlers.Base
public import Hraft.Proof.github_com.hashicorp.raft.DurHelpers
public import Spec.io.Copy
public import Hraft.Proof.github_com.hashicorp.raft.FmtErrorf

@[expose] public section

-- Build speed: the unused-variables linter cost 1.3s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.Assumptions]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

open github_com.hashicorp.raft proto gprot

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem github_com.hashicorp.raft.Raft.installSnapshot.wp_proof
    (wp_getCurrentTerm : github_com.hashicorp.raft.raftState.getCurrentTerm.spec (GF := GF) (hG := hG))
    (wp_getLastApplied : github_com.hashicorp.raft.raftState.getLastApplied.spec (GF := GF) (hG := hG))
    (wp_setLastApplied : github_com.hashicorp.raft.raftState.setLastApplied.spec (GF := GF) (hG := hG))
    (wp_setLastSnapshot : github_com.hashicorp.raft.raftState.setLastSnapshot.spec (GF := GF) (hG := hG))
    (wp_getLastLog : github_com.hashicorp.raft.raftState.getLastLog.spec (GF := GF) (hG := hG))
    (wp_setLastLog : github_com.hashicorp.raft.raftState.setLastLog.spec (GF := GF) (hG := hG))
    (wp_setState : github_com.hashicorp.raft.Raft.setState.spec (GF := GF) (hG := hG))
    (wp_setCurrentTerm : github_com.hashicorp.raft.Raft.setCurrentTerm.spec (GF := GF) (hG := hG))
    (wp_setLeader : github_com.hashicorp.raft.Raft.setLeader.spec (GF := GF) (hG := hG))
    (wp_setLastContact : github_com.hashicorp.raft.Raft.setLastContact.spec (GF := GF) (hG := hG))
    (wp_setLatestConfiguration :
      github_com.hashicorp.raft.Raft.setLatestConfiguration.spec (GF := GF) (hG := hG))
    (wp_setCommittedConfiguration :
      github_com.hashicorp.raft.Raft.setCommittedConfiguration.spec (GF := GF) (hG := hG))
    (wp_compactLogs : github_com.hashicorp.raft.Raft.compactLogs.spec (GF := GF) (hG := hG))
    (wp_DecodeConfiguration : github_com.hashicorp.raft.DecodeConfiguration.spec (GF := GF) (hG := hG))
    (wp_processConfigurationLogEntry :
      github_com.hashicorp.raft.Raft.processConfigurationLogEntry.spec (GF := GF) (hG := hG))
    (wp_Respond : github_com.hashicorp.raft.RPC.Respond.spec (GF := GF) (hG := hG))
    (wp_getSnapshotVersion : github_com.hashicorp.raft.getSnapshotVersion.spec (GF := GF) (hG := hG))
    (wp_newCountingReader : github_com.hashicorp.raft.newCountingReader.spec (GF := GF) (hG := hG))
    (wp_cr_Read : github_com.hashicorp.raft.countingReader.Read.spec (GF := GF) (hG := hG))
    (wp_startMonitor :
      github_com.hashicorp.raft.startSnapshotRestoreMonitor.spec (GF := GF) (hG := hG))
    (wp_StopAndWait :
      github_com.hashicorp.raft.snapshotRestoreMonitor.StopAndWait.spec (GF := GF) (hG := hG))
    (wp_Error : github_com.hashicorp.raft.deferError.Error.spec (GF := GF) (hG := hG))
    (wp_Copy : io.Copy.spec (GF := GF) (hG := hG))
    (wp_Copy_Discard : io.Copy_Discard.spec (GF := GF) (hG := hG)) :
    github_com.hashicorp.raft.Raft.installSnapshot.spec (GF := GF) (hG := hG) :=
  fun r γ rc i rpc req s st tid btn opv => by
  wp_start as ⟨#Hr, Hm, HrpcP, %Hcmd, Htok⟩
  iunfold mainOwnAtV at Hm
  iunfold mainOwnAtG at Hm
  icases Hm with ⟨%a, %sst, %cfg, %ccfg, %cidx, %li, %lch, %γl, %bs, %c, Hs, Hpw, ⟨%g, HS, %Hg⟩, %Hvm, Hll,
    Hst, Hstl, Htn, Hvreg, Happ, %Ha, Hprod, Hpnd, Hcomp, %Hca, Hcfgs, #Hcfg, #Hccfg, %Hcf, #Hcmt, #Hlch,
    #Hlchan, Hlown, %Hcap⟩
  -- (#68 H2b, helper hr: O5) the election tokens, relative to the entry's
  ihave Htn := mslotJ_keep rc.hk i st btn opv $$ Htn
  unfold isRpcP
  icases HrpcP with ⟨%p, %rq, %snd, %T, %x, %stx, %b, %rd, %γc, %Hrv, Hp, Hreq, Hstream, Hann, Hbag, Hch⟩
  iunfold raftAnn at Hann
  iunfold reqAnn at Hann
  icases Hann with ⟨#HannT, Hannq, Hannf⟩
  ihave Hannf : (rc.hk.net.flight i (.is snd T x stx) ∗ rc.hk.net.chan i (.is snd T x stx) γc) $$ [Hannf Hch]
  · iframe Hannf Hch
  ihave %Hlaw := isRaft_respLaw r γ rc i $$ Hr
  obtain ⟨Hrv1, Hrv2⟩ := Hrv
  have Hpr : p = req := by
    rw [Hrv1, interface_mkOk_inj] at Hcmd
    exact go.IntoValInj.intoVal_inj (V := Loc) Hcmd.2
  subst Hpr
  unfold isReq
  icases Hreq with ⟨%Hnums, Hhdr, #Hlead, -, ⟨%ss, #HcfgB, #Hscfg⟩, #HlT, #Hae⟩
  unfold hdrOk
  icases Hhdr with ⟨%Hpv3, #Hid, #Haddr⟩
  obtain ⟨HTe, Hxe, Hste, Hver, Hsize, Hsnd, Hx1⟩ := Hnums
  unfold snapStream
  icases Hstream with ⟨%R, %eof, #HRd, HR, #Heof, %HnWT, HsP, %Hb63⟩
  ihave ⟨%fx, -, #HisFSM, -⟩ := isRaft_fsm r γ rc i $$ Hr
  ihave #HsP := isFSM_snapP_persistent _ γ _ i _ _ _ _ x b $$ [$HisFSM $HsP]
  ihave ⟨#HI, #Hvi⟩ := isRaft_proto r γ rc i $$ Hr
  ihave #Htc := isRaft_termCell r γ rc i $$ Hr
  ihave #HstC := isRaft_stateCell r γ rc i $$ Hr
  ihave #Hdur := isRaft_durInv r γ rc i $$ Hr
  ihave #Hpeek := logPeek_dur γ rc i $$ Hdur
  imod snapProof.stateCell_val r rc i st $$ [$HstC $Hst] with ⟨Hst, %Hstv⟩
  ipersist Hp
  iStructNamed Hp
  wp_apply wp_with_defer as %defer Hdefer
  wp_apply wp_getCurrentTerm.1 r γ rc i s $$ [$HI $Htc $Hdur $Hs] as Hs
  irename «$r0» => Hrsp
  generalize «$r0_ptr» = rsp at *
  iapply wp_ncfupd _ _ rfl
  iintro Hnc
  ihave H1 := srvV_termLb γ rc i (E := ⊤) (fun _ _ => CoPset.mem_full) s $$ [$Hdur $Hs]
  imod H1 $$ Hnc with ⟨Hnc, Hs, #Htlb0⟩
  ihave H2 := srvOwn_facts_R γ rc i (fun _ _ => CoPset.mem_full) s $$ [$HI $Hdur $Hs]
  imod H2 $$ Hnc with ⟨Hnc, Hs, -, %Hsf⟩
  iframe Hnc
  imodintro
  have Hst62 : s.term < 2 ^ 62 := Hsf.2.2.2.2.2.1
  ipersist r
  ipersist req
  ipersist resp
  -- the version check: version 1
  rw [Hver]
  wp_auto
  ihave #Heof0 := snapProof.eof_ne_nil eof $$ [$Heof]
  · iPkgInit
  icases Heof0 with %Heofnn
  ihave %Heofpt := snapProof.eof_ptrTyped eof $$ [$Heof]
  · iPkgInit
  ihave #HRs := snapProof.streamReader_of_ok rd R eof Heofnn Heofpt $$ HRd
  ihave ⟨%dw, #Hdw⟩ : (∃ w : GoInterface, globalAddr io.Discard ↦□ w) $$ []
  · ihave Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
    · iPkgInit
    ihave Hi := io.isInit_access $$ Hio
    icases Hi with ⟨⟨%w, #Hw⟩, -⟩
    iexists w; iexact Hw
  -- an older term
  wp_apply wp_getCurrentTerm.1 r γ rc i s $$ [$HI $Htc $Hdur $Hs] as Hs
  wp_if_destruct
  · rw [Hrv2]
    wp_apply wp_Copy_Discard dw rd.ty rd.v R b eof HnWT Hb63 $$ [$Hdw $Heof $HR $HRs] as %n0 %e0 ⟨%k0, %Hk0, HR⟩
    iapply wp_ncfupd _ _ rfl
    iintro Hnc
    icases Hannf with ⟨Hannf, Hch⟩
    ihave Hdn := respFire_pw γ rc i (.is snd T x stx) true (SState.term s) s γc Hlaw rfl $$ [Hs Hannf Hch Hpw Hst]
    · iframe; iframe Hdur HI
    imod Hdn $$ Hnc with ⟨Hnc, Hs, Hdone, Hpw, Hst, Hw⟩
    iframe Hnc
    imodintro
    ihave Hdone : rc.hk.net.done i (.is snd T x stx) γc true (uint.nat (W64 (s.term : Int))) $$ [Hdone]
    · rw [show uint.nat (W64 (s.term : Int)) = s.term by simp only [uint.nat]; word]; iexact Hdone
    iapply wp_fupd
    wp_apply wp_Respond rpc_ptr rpc γc _ _ _ $$ [rpc Hbag Hrsp Hdone] as ⟨rpc, Hsent⟩
    · iframe rpc Hbag
      unfold rpcRespAnyP
      iright
      iexists rsp
      isplitr
      · ipureintro; exact ⟨rfl, rfl⟩
      unfold isRespQ
      iexists _
      iframe Hrsp
      isplitr [Hdone]
      · iapply snapProof.isResp_intro γ _ rfl
        iapply termOk_of_termLb γ i _ s.term (by word) $$ [$Hvi $Htlb0]
      · iexact Hdone
    imod (respSent_pw rc _ _ _ _) $$ [Hpw Hst Hw Hsent] with ⟨Hpw, Hst⟩
    · iframe Hpw Hst Hw Hsent
    imodintro
    wp_auto
    iapply HΦ
    ihave Hmo := mainOwnAtG_intro' r γ rc i s st a sst g cfg ccfg cidx li lch γl bs c Hvm Hg Ha Hca Hcf Hcap (mslotJ rc.hk i st btn opv st)
        $$ [Hs Hpw HS Hll Hst Hstl Happ Hprod Hcfgs Hlown Hvreg Hpnd Hcomp Htn]
    · iframe; iframe #
    icases mainOwnAtG_J r γ rc i s st st btn opv $$ Hmo with ⟨%b', %o', Hmo, %Hrel⟩
    iexists s, st, b', o'
    iframe Htok Hmo
    isplitr; · ipureintro; exact Hrel
    ileft; ipureintro; right; exact ⟨rfl, rfl, rfl⟩
  -- a newer term: become a follower in it
  have HT : s.term ≤ T := by
    rw [← HTe]; have : uint.Z (W64 (s.term : Int)) = s.term := by word
    simp only [uint.nat]; word
  ihave #HcmtT := cmtIdx_mono γ s.term T s.log s.log _ HT rfl $$ Hcmt
  ihave %Hnl : ⌜T = s.term → st ≠ stLeader⌝ $$ [Hstl]
  · by_cases hT : T = s.term
    · icases Hstl with (%Hnl | ⟨#Hli, -⟩)
      · ipureintro; intro _; exact Hnl
      · rw [← hT]
        ihave %Heq := leaderIs_agree γ T snd i $$ [$HlT $Hli]
        exact absurd Heq Hsnd
    · ipureintro; intro h; exact absurd h hT
  ihave #HokT := termOk_of_aeValid γ T x stx [] x $$ Hae
  wp_join iprop(∃ (st1 : w32) (sst1 : StableAbs) (rv : InstallSnapshotResponse),
      srvV rc { s with term := T } ∗ ghostVar rc.dur.pw 1 (none : Option Pend) ∗
      ghostVar rc.dur.role (1 : Qp).half st1 ∗ mslotJ rc.hk i st btn opv st1 ∗
      ⌜(st1 = stFollower ∨ (st1 = st ∧ T = s.term)) ∧ st1 ≠ stLeader⌝ ∗
      stVS rc sst1 g ∗ ⌜voteMatches sst1 { s with term := T }⌝ ∗ rsp ↦ rv ∗
      ⌜rv.RPCHeader' = zeroValDef ∧ rv.Success' = false ∧ uint.nat rv.Term' = T⌝ ∗ termOk γ (uint.nat rv.Term') ∗
      termLb γ i T ∗ rtok tid) at next with [Hs Hpw Hst Htn HS Hrsp Htok]
    as ⟨%st1, %sst1, %rv, Hs, Hpw, Hst, Htn, %Hst1, HS, %Hvm1, Hrsp, %Hrv, #Hrvt, #HtlbT, Htok⟩
  · wp_apply wp_getCurrentTerm.1 r γ rc i s $$ [$HI $Htc $Hdur $Hs] as Hs
    wp_if_destruct
    · -- a newer term
      rw [show (Follower : val) = #stFollower from rfl]
      wp_apply wp_setState r γ rc i _ stFollower s $$ [$Hr $Hst $Htok Htn] as ⟨Hst, -, Htok, Htn⟩
      · isplitr; · unfold ldrArg; ileft; ipureintro; left; rfl
        isplitr; · iapply snapProof.obsArg_state γ i s stFollower (Or.inl rfl)
        iapply mslotJ_tnIn $$ Htn
      ihave Htn := mslotJ_down rc.hk i st btn opv $$ Htn
      wp_apply wp_setCurrentTerm r γ rc i s sst g rq.Term' (.set T) $$ [$Hr $Hs $Hpw $HS $Hst]
        as ⟨Hs, Hpw, Hst, #HtlbT, HS, -⟩
      · isplitl []
        · simp only [tpRes]; iexact HokT
        isplitl []
        · unfold pendAnn; iright; iexists snd; iexact HannT
        isplitl []
        · unfold winElect; itrivial
        · ipureintro; left; exact ⟨by rw [HTe], by rw [HTe]; exact HT, fun _ => rfl, by decide⟩
      wp_join_done
      iexists stFollower, _, { RPCHeader' := zeroValDef, Term' := rq.Term', Success' := false }
      rw [HTe]
      iframe
      iframe HtlbT
      isplitr
      · ipureintro; exact ⟨Or.inl rfl, by decide⟩
      isplitr
      · ipureintro; exact snapProof.voteMatches_term sst s rq.Term' T HT Hvm
      isplitr
      · ipureintro; exact ⟨rfl, rfl, by first | exact HTe | rfl⟩
      iapply termOk_of_termLb γ i T T (Nat.le_refl _) $$ [$Hvi $HtlbT]
    · have HTs : T = s.term := by
        rw [← HTe]; have : uint.Z (W64 (s.term : Int)) = s.term := by word
        simp only [uint.nat]; word
      wp_join_done
      iexists st, sst, _
      have hs : { s with term := T } = s := by rw [HTs]
      rw [hs]
      iframe
      rw [HTs]
      iframe Htlb0
      isplitr
      · ipureintro; exact ⟨Or.inr ⟨rfl, rfl⟩, Hnl HTs⟩
      isplitr
      · ipureintro; exact Hvm
      isplitr
      · ipureintro; refine ⟨rfl, rfl, ?_⟩; simp only [uint.nat]; word
      iapply termOk_of_termLb γ i _ s.term (by word) $$ [$Hvi $Htlb0]
  -- save the leader
  iStructNamed RPCHeader
  ihave ⟨%xtr, %rpcCh, #Htr, #Hrpcf, #Htrans⟩ := isRaft_transport r γ rc i $$ Hr
  unfold isTransport
  icases Htrans with ⟨-, -, -, -, #Hdec, -⟩
  wp_auto
  wp_join with [Htok]
  · wp_apply Hdec $$ Haddr
    iintro Haddr'
    wp_auto
    wp_apply wp_bytes_to_string $$ Hid as Hid'
    wp_apply wp_setLeader r γ rc i _ _ $$ [$Hr $Htok] as Htok
    wp_join_done
  · wp_apply Hdec $$ Hlead
    iintro Hlead'
    wp_auto
    wp_apply wp_bytes_to_string $$ Hid as Hid'
    wp_apply wp_setLeader r γ rc i _ _ $$ [$Hr $Htok] as Htok
    wp_join_done
  -- the rollback guard: the FSM is at or past the snapshot
  ihave #HappC := isRaft_appliedCell r γ rc i $$ Hr
  wp_apply wp_getLastApplied r rc a $$ [$HappC $Happ] as %la ⟨%Hla, Happ⟩
  wp_if_destruct
  · wp_apply wp_setLastContact r γ rc i $$ [$Hr]
    rw [Hrv2]
    wp_apply wp_Copy_Discard dw rd.ty rd.v R b eof HnWT Hb63 $$ [$Hdw $Heof $HR $HRs] as %n0 %e0 ⟨%k0, %Hk0, HR⟩
    iapply wp_ncfupd _ _ rfl
    iintro Hnc
    icases Hannf with ⟨Hannf, Hch⟩
    ihave Hdn := respFire_pw γ rc i (.is snd T x stx) true (SState.term { s with term := T }) { s with term := T } γc Hlaw rfl $$ [Hs Hannf Hch Hpw Hst]
    · iframe; iframe Hdur HI
    imod Hdn $$ Hnc with ⟨Hnc, Hs, Hdone, Hpw, Hst, Hw⟩
    iframe Hnc
    imodintro
    ihave Hdone : rc.hk.net.done i (.is snd T x stx) γc true (uint.nat rv.Term') $$ [Hdone]
    · rw [Hrv.2.2]; iexact Hdone
    iapply wp_fupd
    wp_apply wp_Respond rpc_ptr rpc γc _ _ _ $$ [rpc Hbag Hrsp Hdone] as ⟨rpc, Hsent⟩
    · iframe rpc Hbag
      unfold rpcRespAnyP
      iright
      iexists rsp
      isplitr
      · ipureintro; exact ⟨rfl, rfl⟩
      unfold isRespQ
      iexists _
      iframe Hrsp
      isplitr [Hdone]
      · iapply snapProof.isResp_intro γ { rv with Success' := true } Hrv.1 $$ Hrvt
      · iexact Hdone
    imod (respSent_pw rc _ _ _ _) $$ [Hpw Hst Hw Hsent] with ⟨Hpw, Hst⟩
    · iframe Hpw Hst Hw Hsent
    imodintro
    wp_auto
    iapply HΦ
    ihave Hmo := mainOwnAtG_intro' r γ rc i { s with term := T } st1 a sst1 g cfg ccfg cidx li lch γl bs c
        Hvm1 Hg Ha Hca Hcf Hcap (mslotJ rc.hk i st btn opv st1)
        $$ [Hs Hpw HS Hll Hst Happ Hprod Hcfgs Hlown Hvreg Hpnd Hcomp Htn]
    · iframe; iframe #
      ileft; ipureintro; exact Hst1.2
    icases mainOwnAtG_J r γ rc i { s with term := T } st1 st btn opv $$ Hmo with ⟨%b', %o', Hmo, %Hrel⟩
    iexists { s with term := T }, st1, b', o'
    iframe Htok Hmo
    isplitr; · ipureintro; exact Hrel
    ileft; ipureintro
    rcases Hst1.1 with h | ⟨h1, h2⟩
    · left; exact h
    · right; exact ⟨h1, h2, rfl⟩
  have Hxa : a < x := by
    rw [← Hxe]; subst Hla
    simp only [uint.nat]
    word
  -- the install's case, decided now (the code finds it after the restore): keep, durable, or discard
  iapply wp_ncfupd _ _ rfl
  iintro Hnc
  ihave Hp0 := snapProof.install_prep γ rc i { s with term := T } x stx snd Hsnd Hx1
    $$ [$HI $Hdur $Hs $Hae $HlT]
  imod Hp0 $$ Hnc with ⟨Hnc, %d, %dp, Hs, Hdpr, %Hdp⟩
  ihave H3 := srvV_durLb γ rc i { { s with term := T } with dur := d } $$ [$HI $Hdur $Hs]
  imod H3 $$ Hnc with ⟨Hnc, Hs, #Hdl1⟩
  iframe Hnc
  imodintro
  -- the configuration (version 1)
  wp_apply wp_DecodeConfiguration _ ss DFrac.discard $$ [$HcfgB] as %rcfg ⟨-, Hrcfg⟩
  imod ownSlice_persist $$ Hrcfg with #Hrcfg
  ihave %Hss : ⌜srvsOk γ ss⌝ $$ []
  · unfold snapCfg; icases Hscfg with ⟨%h, -, -⟩; ipureintro; exact h.2.2
  ihave #HcfgR : cfgVal γ rcfg ss $$ []
  · unfold cfgVal; iframe #; ipureintro; exact Hss
  ihave #Himm := isRaft_imm r γ rc i $$ Hr
  unfold raftImm
  icases Himm with ⟨#Hpv, -⟩
  wp_auto
  wp_apply wp_getSnapshotVersion
  -- the sink, with the install's commit
  ihave ⟨%ssx, %eof', #Hssf, #HSS, -⟩ := isRaft_snapshotStore r γ rc i $$ Hr
  imod aeValid_install_CIdx γ ⊤ (by simp) T x stx Hx1 $$ [$HI $Hae] with ⟨%ex, #HCx, %Hex⟩
  ihave #Hfol : snapFollow γ i x stx $$ []
  · unfold snapFollow
    iexists T, snd
    iframe #
    ipureintro; exact ⟨Hsnd, Hx1⟩
  unfold isSnapStore
  icases HSS with ⟨#HCreate, -, -⟩
  wp_auto
  icases Hdpr with #Hdpr
  wp_bind
  iapply HCreate
  isplit
  rotate_left
  · -- (#68 H2 R8) the store refuses to create the sink: respond with the error (formatted), the
    -- stream drained
    iintro %sk %cerr #Herr %Hnf
    obtain ⟨e, rfl, hF, hE⟩ := Hnf
    wp_auto
    wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType go.any))))
      (Val (LiteralValueV _)))
    iapply wp_slice_literal (V := GoInterface) (t := go.any) [GoInterface.ok e]
    wp_auto
    isplitl []; · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    wp_auto
    wp_apply (fmt.wp_Errorf_snapCreateErr _ e hF hE) $$ [$Hasl $Herr] as %ex2 -
    try wp_auto
    rw [Hrv2]
    wp_apply wp_Copy_Discard dw rd.ty rd.v R b eof HnWT Hb63 $$ [$Hdw $Heof $HR $HRs] as %n0 %e0 ⟨%k0, %Hk0, HR⟩
    wp_apply wp_Respond rpc_ptr rpc γc _ _ _ $$ [rpc Hbag Hannf] as ⟨rpc, -⟩
    · iframe rpc Hbag
      unfold rpcRespAnyP
      ileft; iframe Hannf; ipureintro; simp
    iapply HΦ
    ihave Hmo := mainOwnAtG_intro' r γ rc i { { s with term := T } with dur := d } st1 a sst1 g cfg ccfg cidx li lch γl bs c
        Hvm1 (by have := Hdp.1; simp only at this ⊢; omega)
        ⟨by have := Hdp.1; simp only at this ⊢; omega, Ha.2⟩ Hca Hcf Hcap (mslotJ rc.hk i st btn opv st1)
        $$ [Hs Hpw HS Hll Hst Happ Hprod Hcfgs Hlown Hvreg Hpnd Hcomp Htn]
    · iframe; iframe #
      ileft; ipureintro; exact Hst1.2
    icases mainOwnAtG_J r γ rc i { { s with term := T } with dur := d } st1 st btn opv $$ Hmo with ⟨%b', %o', Hmo, %Hrel⟩
    iexists { { s with term := T } with dur := d }, st1, b', o'
    iframe Htok Hmo
    isplitr; · ipureintro; exact Hrel
    ileft; ipureintro
    rcases Hst1.1 with h | ⟨h1, h2⟩
    · left; exact h
    · right; exact ⟨h1, h2, rfl⟩
  iintro %k %sid Hcont
  imod Hcont $$ %(fun bs => iprop(⌜bs = b⌝ ∗ srvVPq rc { { s with term := T } with dur := d } none none ∗
      monoNatAuthOwn rc.dur.comp (1 : Qp).half.half c ∗ dpRes γ i { { s with term := T } with dur := d } dp))
    %(fun _ => iprop(srvVP rc { { s with term := T } with dur := d } none dp ∗
      ghostVar rc.dur.pend (1 : Qp).half (some (x, stx, sid)) ∗
      monoNatAuthOwn rc.dur.comp (1 : Qp).half c ∗ latLb rc x ∗
      ghostVar rc.dur.pw (1 : Qp).half (none : Option Pend))) [] with
    ⟨%own, #Hsink, Hown⟩
  · iintro %bs %Hbl Hwin ⟨%Hbs, Hq, Hcq, #Hdpr'⟩
    subst bs
    iapply snapInst_commit γ rc i { { s with term := T } with dur := d } x stx c sid (W64 1) rq.LastLogIndex' rq.LastLogTerm'
      rq.ConfigurationIndex' rcfg b dp Hbl Hxe Hste (by omega)
      (by rcases Hdp.2 with h | ⟨h1, h2⟩
          · exact Or.inl h
          · exact Or.inr ⟨snd, h1, Hsnd, h2⟩)
    iframe # ∗
  wp_auto
  -- copy the stream into the sink through a counting reader, with a transfer monitor
  rw [Hrv2]
  wp_apply wp_newCountingReader as %cr #Hcr
  wp_apply wp_startMonitor as %mon #Hmon
  have HnWTc : go.typeSetContains (go.GoType.PointerType countingReader.ty) io.WriterTo.ty = false := by
    go_type_set
  have HnLRc : go.GoType.PointerType countingReader.ty ≠ go.GoType.PointerType io.LimitedReader.ty := by
    unfold countingReader.ty io.LimitedReader.ty; simp
  ihave #HRc := snapProof.streamReader_counting wp_cr_Read cr rd R eof Heofnn Heofpt $$ [$Hpkg $Hcr $HRd]
  ihave #HWs := snapProof.streamWriter_sink k sid own _ _ $$ Hsink
  ihave #Hsink' := Hsink
  unfold isSink
  icases Hsink' with ⟨%HnRF, -, #HClose, #HClose2, #HCancel, #HID⟩
  rw [show GoInterface.ok k = interface.mkOk k.ty k.v from rfl] at *
  wp_apply (wp_Copy k.ty (go.GoType.PointerType countingReader.ty) k.v #cr R
    (fun ws => own (some ws)) b [] eof HnWTc HnLRc HnRF Hb63) $$ [$Heof $HR $Hown $HRc $HWs]
    as %nw %cerr ⟨%kr, %kw, %Hk, HR, Hown⟩
  wp_apply wp_StopAndWait mon $$ [$Hmon]
  obtain ⟨Hkwr, Hkrb, Hnw, Hcok⟩ := Hk
  cases cerr with
  | ok ce =>
    -- the copy failed: cancel the sink, respond with the error
    try wp_auto
    wp_apply HCancel $$ %(some ([] ++ b.take kw)) Hown as Hown
    rw [Hrv2]
    wp_apply wp_Copy_Discard dw rd.ty rd.v R (b.drop kr) eof HnWT (by simp; omega)
      $$ [$Hdw $Heof $HR $HRs] as %n0 %e0 ⟨%k0, %Hk0, HR⟩
    wp_apply wp_Respond rpc_ptr rpc γc _ _ _ $$ [rpc Hbag Hannf] as ⟨rpc, -⟩
    · iframe rpc Hbag
      unfold rpcRespAnyP
      ileft; iframe Hannf; ipureintro; simp
    iapply HΦ
    ihave Hmo := mainOwnAtG_intro' r γ rc i { { s with term := T } with dur := d } st1 a sst1 g cfg ccfg cidx li lch γl bs c
        Hvm1 (by have := Hdp.1; simp only at this ⊢; omega)
        ⟨by have := Hdp.1; simp only at this ⊢; omega, Ha.2⟩ Hca Hcf Hcap (mslotJ rc.hk i st btn opv st1)
        $$ [Hs Hpw HS Hll Hst Happ Hprod Hcfgs Hlown Hvreg Hpnd Hcomp Htn]
    · iframe; iframe #
      ileft; ipureintro; exact Hst1.2
    icases mainOwnAtG_J r γ rc i { { s with term := T } with dur := d } st1 st btn opv $$ Hmo with ⟨%b', %o', Hmo, %Hrel⟩
    iexists { { s with term := T } with dur := d }, st1, b', o'
    iframe Htok Hmo
    isplitr; · ipureintro; exact Hrel
    ileft; ipureintro
    rcases Hst1.1 with h | ⟨h1, h2⟩
    · left; exact h
    · right; exact ⟨h1, h2, rfl⟩
  | nil =>
  obtain ⟨Hkr, Hkw⟩ := Hcok rfl
  subst Hkr Hkw
  have HnwS : nw = rq.Size' := by
    have h1 : sint.Z nw = b.length := Hnw
    have h2 : uint.nat rq.Size' = b.length := Hsize
    apply word.unsigned_inj
    have : (b.length : Int) < 2 ^ 63 := by omega
    word
  wp_auto
  rw [decide_eq_true HnwS]
  wp_auto
  -- close the sink: the install's commit (the pending record)
  simp only [List.nil_append, List.take_length]
  ihave #Hfol' : snapFollow γ i (uint.nat (sinkMeta (W64 1) rq.LastLogIndex' rq.LastLogTerm' rq.ConfigurationIndex' rcfg sid b).Index') (uint.nat (sinkMeta (W64 1) rq.LastLogIndex' rq.LastLogTerm' rq.ConfigurationIndex' rcfg sid b).Term') $$ []
  · simp only [sinkMeta]; rw [Hxe, Hste]; iexact Hfol
  ihave ⟨Hwin, ⟨Hq, Hcq⟩, Hpw2⟩ := snapInst_lend γ rc i (sinkMeta (W64 1) rq.LastLogIndex' rq.LastLogTerm' rq.ConfigurationIndex' rcfg sid b) { { s with term := T } with dur := d } a c dp
    (by simp only [sinkMeta]; rw [Hxe, Hste]; exact ⟨Hxa, Hca, Hdp.2.imp id (fun h => ⟨snd, h.1, Hsnd, h.2⟩)⟩)
    $$ [Hs Hcomp Hpw Happ Hpnd]
  · iframe; iframe #
  wp_apply HClose $$ %b Hown [Hwin HsP Hq Hcq] as Hown ⟨Hs, Hpnd, Hcomp, #Hlatx, Hpw1⟩
  · isplitl [Hwin HsP]
    · unfold snapWin
      iintro %Hb
      isplitl [HsP]
      · unfold latestOk
        simp only [sinkMeta]
        rw [Hxe, Hste]
        isplitr
        · iexists ex; iframe HCx; ipureintro; exact ⟨Hex, Hx1⟩
        iframe HsP
        isplitr
        · iexists ss; iframe HcfgR Hscfg
        ipureintro
        refine ⟨trivial, ?_, Hb, trivial⟩
        have : (b.length : Int) < 2 ^ 63 := by omega
        simp only [uint.nat]; word
      iright
      iexact Hwin
    isplitl []; · ipureintro; rfl
    iframe Hq Hcq
    iexact Hdpr
  ihave Hpw := (ghostVar_split_half rc.dur.pw 1 (none : Option Pend)).2 $$ [Hpw1 Hpw2]
  · iframe
  wp_apply HID
  -- the restore future
  ihave #Hsd := isRaft_shutdownCh r γ rc i $$ Hr
  unfold deadField deadChan
  icases Hsd with ⟨%sch, #Hsch, %γs, #Hsbag⟩
  irename «$r0» => Hfut
  generalize «$r0_ptr» = f at *
  iStructNamed Hfut
  try simp only [zeroValDef] at *
  iStructNamed deferError
  ipersist ID
  wp_auto
  wp_apply (lc := 3) _root_.Perennial.github_com.hashicorp.raft.deferError.init.wp_proofQ (f.[restoreFuture, go!"deferError"]) (restoreQ rc x stx sid) null $$ [$errCh]
    as ⟨%ech, %γe, %Hne, HerrCh, #Hspsc, HeP, HeC⟩
  ipersist HerrCh
  ipersist ShutdownCh
  ihave #Hchans := isRaft_fsmCh r γ rc i $$ Hr
  icases Hchans with ⟨%fch, #Hfch, #Hfsp⟩
  imod snapProof.fsmProd_restore_send γ rc i a x
      (interface.mkOk (go.GoType.PointerType restoreFuture.ty) #f) Hxa
    $$ [Hprod Hpnd HeP responded] with ⟨%sent, Hp, HP, Hk⟩
  · iframe Hprod
    iintro %k0 %Hk0
    unfold fsmRestoreP
    iexists f, sid, stx
    iframe Hpnd ID
    isplitr
    · ipureintro; exact ⟨rfl, by omega⟩
    isplitr
    · iexists ex; iframe HCx; ipureintro; exact Hex
    unfold deferResp
    iexists ech
    iframe HerrCh
    iright
    iexists γe
    iframe
    iframe #
    ipureintro; exact Hne
  wp_auto
  wp_apply_core chan.wp_select_blocking
  iapply BigAndL.bigAndL_cons.2
  isplit
  · dsimp only [chan.blockingClausePre]
    iexists GoInterface, inferInstance, inferInstance, inferInstance, inferInstance, fch,
      rc.names.fsmCh.chanName, interface.mkOk (go.GoType.PointerType restoreFuture.ty) #f
    isplitr
    · ipureintro
      exact ⟨rfl, rfl⟩
    ihave #Hfchan : isChan fch rc.names.fsmCh.chanName GoInterface $$ [Hfsp]
    · unfold isSpsc; icases Hfsp with ⟨$, -⟩
    iframe Hfchan
    iapply spsc_send_au $$ Hfsp [$Hlc1 $Hlc2 $Hlc3] [$Hp $HP]
    inext
    iintro Hp
    ihave Hprod := Hk $$ Hp
    wp_auto
    -- the restore's answer: nil, with the pending record's half back
    wp_apply wp_Error.2.2.2.2.2 (f.[restoreFuture, go!"deferError"]) (restoreQ rc x stx sid) $$ [HeC err] as %rerr Hrq
    · unfold deferWait
      iexists ech, γe
      iframe HerrCh Hspsc HeC err
      isplitr
      · ipureintro; exact Hne
      iexists sch; iframe ShutdownCh; iright; unfold deadChan; iexists γs; iexact Hsbag
    unfold restoreQ
    icases Hrq with ⟨%Hrerr, Hpnd⟩
    subst Hrerr
    wp_auto
    -- setLastApplied(x): the pending record ends
    wp_bind
    iapply (wp_setLastApplied r rc rq.LastLogIndex') $$ [$Hpkg $HappC]
    rw [Hxe]
    iapply (snapProof.install_applied_au γ rc i { { s with term := T } with dur := d } dp x stx sid _)
    iframe HI Hdur Hs Hpnd
    iintro Hs Hpnd Hcase
    wp_auto
    ihave ⟨Hcase, #HlbX⟩ : ((⌜dp = none⌝ ∗ monoNatAuthOwn rc.dur.applied (1 : Qp).half x ∨ ⌜dp ≠ none⌝) ∗
        applLb rc x) $$ [Hcase]
    · icases Hcase with (⟨%h, Happ⟩ | ⟨%h, #Hl⟩)
      · ihave #Hl := snapProof.applLb_get rc _ x $$ Happ
        iframe Hl; ileft; iframe; ipureintro; exact h
      · iframe Hl; iright; ipureintro; exact h
    wp_apply wp_setLastSnapshot r γ rc i rq.LastLogIndex' rq.LastLogTerm' $$ [$Hr]
    · iright; iexists ex
      rw [Hxe, Hste]
      iframe HCx HlbX
      isplitr
      · ipureintro; exact Hex
      iright; iexact Hfol
    ihave #Hconf := isRaft_conf r γ rc i $$ Hr
    unfold raftConf
    icases Hconf with ⟨%cc0, -, -, #HlcI⟩
    wp_apply wp_setLatestConfiguration false r γ ccfg cfg cidx li rcfg rq.ConfigurationIndex' ss
      DFrac.discard null $$ [$Hcfgs $Hrcfg] as ⟨Hcfgs, -, -⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      iframe HlcI; ipureintro; exact Or.inr Hss
    wp_apply wp_setCommittedConfiguration r ccfg rcfg cidx rq.ConfigurationIndex' rcfg rq.ConfigurationIndex'
      $$ [$Hcfgs] as Hcfgs
    -- not a MonotonicLogStore: keep or discard
    ihave ⟨%lsx, #Hlsf, #Hls, %HnM⟩ := isRaft_logStore r γ rc i $$ Hr
    wp_auto
    simp only [HnM]
    wp_auto
    unfold isLogStoreH
    icases Hls with ⟨-, -, #HGetLog, -, -, #HDel, -⟩
    wp_bind
    iapply HGetLog $$ %rq.LastLogIndex' %last_ptr %_ %tid %_ last Htok
    rw [Hxe]
    iapply (snapProof.logCell_getLog γ rc i { { s with term := T } with dur := d } dp c x (by omega) _)
    iframe Hdur Hs Hcomp
    iintro %LA %Hm Hs Hcomp %gerr Hpost Htok
    have HPM := snapProof.getLog_prevMatch s.log LA.m x stx Hx1 Hm.1 Hm.2
    unfold getLogPost
    -- keep (the log holds the snapshot's last entry) or discard
    wp_join iprop(∃ (s' : SState) (cfg' ccfg' : Configuration) (cidx' li' : w64),
        srvV rc s' ∗ ghostVar rc.dur.pw 1 (none : Option Pend) ∗ stVS rc sst1 g ∗
        ghostVar rc.names.lastLog (1 : Qp).half (s'.log.length, lastTerm s'.log) ∗
        ghostVar rc.dur.pend (1 : Qp).half (none : Option (Nat × Nat × GoString)) ∗ rtok tid ∗
        (∃ lv : Log, last_ptr ↦ lv) ∗
        monoNatAuthOwn rc.dur.applied (1 : Qp).half x ∗ monoNatAuthOwn rc.dur.comp (1 : Qp).half x ∗
        r.[Raft, go!"configurations"] ↦ configurations.mk ccfg' cidx' cfg' li' ∗
        cfgAtIs γ s'.log (uint.nat li') cfg' ∗ cfgAtIs γ s'.log (uint.nat cidx') ccfg' ∗
        cmtIdx γ s'.term s'.log (uint.nat cidx') ∗
        ⌜uint.nat li' = lastCfgIdx s'.log ∧ (cidx' = li' ∨
          (uint.nat cidx' = lastCfgIdx (s'.log.take (uint.nat li' - 1)) ∧ x < uint.nat li'))⌝ ∗
        ⌜s'.term = T ∧ s'.cidx = s.cidx ∧ x ≤ s'.dur.1 ∧ uint.nat g ≤ s'.dur.1 ∧ s'.vterm = s.vterm ∧
          s'.vcand = s.vcand⌝)
      at next with [Hs Hpw HS Hll Hpnd Htok Hpost Hcomp Hcfgs Hcase]
      as ⟨%s', %cfg', %ccfg', %cidx', %li', Hs, Hpw, HS, Hll, Hpnd, Htok, -, Happ, Hcomp, Hcfgs, #Hli',
        #Hci', #Hcm', %Hcf', %Hs'⟩
    · cases hl : LA.m.lookup x with
      | none =>
        icases Hpost with ⟨%Hge, -, %lv, last⟩
        have HNPM : ¬ prevMatch s.log x stx := HPM.2 (Or.inl hl)
        obtain ⟨gx, rfl⟩ : ∃ gx, gerr = GoInterface.ok gx := by
          cases gerr with
          | nil => exact absurd rfl Hge
          | ok gx => exact ⟨gx, rfl⟩
        wp_auto
        -- discard: the log replaced by the committed prefix through `x` (the discard pending since the commit)
        have hdps : dp = some ⟨x, stx, snd⟩ := by
          rcases Hdp.2 with ⟨-, h, -⟩ | ⟨h, -⟩
          · exact absurd h HNPM
          · exact h
        subst hdps
        icases Hcase with (⟨%h, -⟩ | -)
        · exact absurd h (by simp)
        wp_apply (wp_getLastLog.1 r γ rc i _ _) $$ [$Hr $Hll] as %li0 %lt0 ⟨%Hlilt, Hll⟩
        have Hli62 : uint.nat li0 < 2 ^ 62 := by rw [Hlilt.1]; exact Hsf.2.2.2.2.2.2.1
        -- (#68 H2b, helper hc: N1) a snapshot exists (`latLb x`, `1 ≤ x`), so the hook `noSnap` is off
        ihave #Hsnn := isRaft_snapNone r γ rc i $$ Hr
        iapply wp_ncfupd _ _ rfl
        iintro Hnc
        imod (latLb_noSnap γ rc i x Hx1) $$ [$Hdur $Hsnn $Hlatx] Hnc with ⟨Hnc, %hns⟩
        iframe Hnc
        imodintro
        ihave Hwin := deleteRange_discard_win γ rc i { { s with term := T } with dur := d } ⟨x, stx, snd⟩ sst1 g
          (uint.nat li0) c ⟨Hsnd, Hx1, HNPM⟩ (by have := Hlilt.1; simp only at this ⊢; omega) hns
          iprop(ghostVar rc.dur.pw 1 (none : Option Pend) ∗ ∃ s'' : SState, srvV rc s'' ∗ stVS rc sst1 g ∗
            ghostVar rc.dur.pend (1 : Qp).half (none : Option (Nat × Nat × GoString)) ∗
            monoNatAuthOwn rc.dur.comp (1 : Qp).half x ∗ durLb γ i x ∗
            ⌜s''.log.length = x ∧ lastTerm s''.log = stx ∧ s''.dur.1 = x ∧ s''.term = T ∧
              s''.vterm = s.vterm ∧ s''.vcand = s.vcand ∧ s''.cidx = s.cidx⌝ ∗
            (∃ a' : Nat, monoNatAuthOwn rc.dur.applied (1 : Qp).half a' ∗ ⌜a' ≤ x⌝))
          $$ HI Hdur Hpw Hs HS [] Hpnd Hcomp Hlatx HlbX
        · simp only [pendHyps]; iframe Hae HlT
        ihave Hwin2 := Hwin $$ []
        · iintro Hpw %s'' Hs HS Hpnd Hcomp #Hdlx %Hf - Happ
          imodintro
          iframe Hpw
          iexists s''
          iframe Hs HS Hpnd Hcomp Hdlx Happ
          ipureintro; exact Hf
        imod Hwin2 with ⟨HW, HAU⟩
        ihave Hmn : (⌜uint.nat li0 < 2 ^ 64 - 1⌝ : IProp GF) $$ []
        · ipureintro; omega
        ihave HW' : logWin γ rc i (LogOp.del true (uint.nat (W64 1)) (uint.nat li0)) $$ [HW]
        · rw [show uint.nat (W64 1) = 1 from rfl]; iexact HW
        wp_apply_core HDel $$ Hmn Htok Hpeek HW'
        rw [show uint.nat (W64 1) = 1 from rfl]
        iintro HW Hnc
        imod HAU $$ HW Hnc with ⟨Hnc, HAU⟩
        iframe Hnc
        imodintro
        inext
        icases HAU with ⟨%A, Hown, Hcl⟩
        iexists A
        iframe Hown
        iintro %hi' ⟨Hown, Har⟩
        imod Hcl $$ %hi' [Hown Har] with ⟨Hcli, Hpw, %s'', Hs, HS, Hpnd, Hcomp, #Hdlx, %Hf, %a', Happ, %Ha'⟩
        · iframe
        imodintro
        iframe Hcli
        iintro Htok
        wp_auto
        obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7⟩ := Hf
        iapply wp_ncfupd _ _ rfl
        iintro Hnc
        ihave H8 := durLb_le_R γ rc i (fun _ _ => CoPset.mem_full) s'' d.1 $$ [$HI $Hdur $Hs $Hdl1]
        imod H8 $$ Hnc with ⟨Hnc, Hs, %Hdd⟩
        ihave H9 := snapProof.install_cfgs_R γ rc i s'' x (uint.nat rq.ConfigurationIndex') ss rcfg (by omega)
          $$ [$HI $Hdur $Hs $Hscfg $Hrcfg]
        imod H9 $$ Hnc with ⟨Hnc, Hs, #Hcci, #Hcmci, %Hci⟩
        iframe Hnc
        imodintro
        ihave %Hxa' := snapProof.applLb_le rc _ a' x $$ Happ HlbX
        obtain rfl : x = a' := by omega
        wp_apply wp_setLastLog r γ rc i _ x rq.LastLogIndex' rq.LastLogTerm' $$ [$Hr $Hll $Happ] as ⟨Hll, Happ⟩
        · ipureintro; omega
        wp_join_done
        iexists s'', rcfg, rcfg, rq.ConfigurationIndex', rq.ConfigurationIndex'
        rw [Hxe, Hste]
        have htk : s''.log.take x = s''.log := List.take_of_length_le (by omega)
        rw [htk] at Hci
        rw [hL1, hL2]
        iframe Hs Hpw HS Hll Hpnd Htok Happ Hcomp Hcfgs Hcci Hcmci
        isplitl
        · iexists _; iexact last
        ipureintro
        refine ⟨⟨Hci.1.symm, Or.inl rfl⟩, hL4, hL7, by omega, ?_, hL5, hL6⟩
        have h1 := Hdp.1; have h2 := Hdd; (try simp only at h1 h2); omega
      | some e =>
        icases Hpost with ⟨%Hge, %lv, last, #Hlogis⟩
        subst Hge
        unfold logIs
        icases Hlogis with ⟨%Hlv, -, -⟩
        wp_auto
        by_cases hte : e.term = stx
        · -- keep: the log holds the snapshot's last entry (durable since the commit)
          have Heqt : lv.Term' = rq.LastLogTerm' := by
            have h : uint.nat lv.Term' = uint.nat rq.LastLogTerm' := by rw [Hlv.2.1, hte, Hste]
            word
          rw [decide_eq_true Heqt]
          wp_auto
          have hpm := HPM.1 e hl hte
          obtain ⟨hdpn, -, Hxd⟩ : dp = none ∧ prevMatch s.log x stx ∧ x ≤ d.1 := by
            rcases Hdp.2 with h | ⟨-, h⟩
            · exact h
            · exact absurd hpm h
          subst hdpn
          ihave Hs := snapProof.srvVP_none rc _ $$ Hs
          icases Hcase with (⟨-, Happ⟩ | %h)
          rotate_left
          · exact absurd rfl h
          iapply wp_ncfupd _ _ rfl
          iintro Hnc
          ihave H4 := srvOwn_facts_R γ rc i (fun _ _ => CoPset.mem_full)
            { { s with term := T } with dur := d } $$ [$HI $Hdur $Hs]
          imod H4 $$ Hnc with ⟨Hnc, Hs, -, %Hsf2⟩
          ihave H5 := snapProof.install_cfgs_R γ rc i { { s with term := T } with dur := d } x
            (uint.nat rq.ConfigurationIndex') ss rcfg Hxd $$ [$HI $Hdur $Hs $Hscfg $Hrcfg]
          imod H5 $$ Hnc with ⟨Hnc, Hs, #Hcci, #Hcmci, %Hci⟩
          ihave H6 := compRaise γ rc i { { s with term := T } with dur := d } c x $$ [$Hdur $Hs $Hcomp]
          imod H6 $$ Hnc with ⟨Hnc, Hs, Hcomp, #HcLb⟩
          iframe Hnc
          imodintro
          rw [show c.max x = x from Nat.max_eq_right (by omega)]
          ihave #HdLx := durLb_mono γ i d.1 x Hxd $$ Hdl1
          have Hx62 : x < 2 ^ 62 := by
            have h1 := Hsf2.2.1; have h2 := Hsf2.2.2.2.2.2.2.1; simp only at h1 h2; omega
          ihave %Hcv := isRaft_cv r γ rc i $$ Hr
          wp_apply (wp_getLastLog.1 r γ rc i _ _) $$ [$Hr $Hll] as %lli %llt ⟨%Hlilt, Hll⟩
          ipersist lastLogIdx
          -- the scan of the kept entries `(x, |log|]` (fix `cc3148d`): their configurations
          have hx1 : rq.LastLogIndex' + W64 1 = W64 ((x + 1 : Nat) : Int) := by
            apply word.unsigned_inj; rw [← Hxe] at Hx62 ⊢; word
          ihave HIk : (∃ (k : Nat) (cfg' ccfg' : Configuration) (cidx' li' : w64),
              "index" ∷ index_ptr ↦ W64 k ∗
              "Hcfgs" ∷ r.[Raft, go!"configurations"] ↦ configurations.mk ccfg' cidx' cfg' li' ∗
              "Hs" ∷ srvV rc { { s with term := T } with dur := d } ∗
              "Hcomp" ∷ monoNatAuthOwn rc.dur.comp (1 : Qp).half x ∗ "Htok" ∷ rtok tid ∗
              "#Hli'" ∷ cfgAtIs γ s.log (uint.nat li') cfg' ∗
              "#Hci'" ∷ cfgAtIs γ s.log (uint.nat cidx') ccfg' ∗
              "#Hcm'" ∷ cmtIdx γ T s.log (uint.nat cidx') ∗
              "%Hk" ∷ ⌜x + 1 ≤ k ∧ k ≤ s.log.length + 1 ∧
                uint.nat li' = lastCfgIdx (s.log.take (k - 1)) ∧
                (cidx' = li' ∨ (uint.nat cidx' = lastCfgIdx (s.log.take (uint.nat li' - 1)) ∧
                  x < uint.nat li'))⌝ : IProp GF) $$ [index Hcfgs Hs Hcomp Htok]
          · iexists x + 1, rcfg, rcfg, rq.ConfigurationIndex', rq.ConfigurationIndex'
            rw [hx1]
            iframe index Hcfgs Hs Hcomp Htok Hcci Hcmci
            ipureintro
            dsimp only at Hci
            refine ⟨Nat.le_refl _, by omega, ?_, Or.inl rfl⟩
            rw [Nat.add_sub_cancel]; exact Hci.1.symm
          wp_for HIk
          split
          · rename_i Hc
            have hkn : k ≤ s.log.length := by
              have h1 : uint.nat lli = s.log.length := Hlilt.1
              simp only [decide_eq_true_eq] at Hc
              have hl62 : s.log.length < 2 ^ 62 := Hsf.2.2.2.2.2.2.1
              have h2 : k < 2 ^ 63 := by omega
              rw [← h1]; word
            obtain ⟨ek, hek⟩ := proto.ent_isSome s.log k (by omega) hkn
            wp_auto
            wp_bind
            iapply HGetLog $$ %(W64 k) %entry_ptr %_ %tid %_ entry Htok
            rw [show uint.nat (W64 (k : Int)) = k by word]
            iapply (snapProof.logCell_getLog γ rc i { { s with term := T } with dur := d } none x k
              (by omega) _)
            ihave Hs := snapProof.srvV_srvVP rc _ $$ Hs
            iframe Hdur Hs Hcomp
            iintro %LA %Hm Hs Hcomp %gerr Hpost Htok
            ihave Hs := snapProof.srvVP_none rc _ $$ Hs
            have hLA : LA.m.lookup k = some ek := by rw [Hm.2 hkn]; exact hek
            rw [show LA.m !! k = some ek from hLA]
            icases Hpost with ⟨%Hge, %lvk, Hent, #Hlogk⟩
            subst Hge
            icases Hlogk with ⟨%Hlvk, #Hdatk, -⟩
            wp_auto
            have hkind := Hsf.2.2.2.2.2.2.2.2 k ek hek
            have hty : uint.nat lvk.Type' = ek.kind := Hlvk.2.2
            have hT23 : lvk.Type' ≠ W8 2 ∧ lvk.Type' ≠ W8 3 := by
              constructor <;> intro h <;> rw [h] at hty <;>
                simp only [kCommand, kNoop, kBarrier, kConfig] at hkind <;> (clear_props_except [hty, hkind]; word)
            have hidx : uint.nat lvk.Index' = k := Hlvk.1
            have htk := snapProof.take_ent s.log k ek hek
            by_cases hck : ek.kind = kConfig
            · -- a configuration entry: it becomes the latest, the previous latest the committed one
              have hv := Hsf.2.2.2.2.2.2.2.1 k ek hek hck
              rw [Hcv] at hv
              obtain ⟨ssk, hdk, hssk⟩ := cfgDec_valid γ.srvs ek.data hv.1
              iapply wp_ncfupd _ _ rfl
              iintro Hnc
              ihave H7 := cfgPrevCommitted_R γ rc i (fun _ _ => CoPset.mem_full)
                { { s with term := T } with dur := d } k ek hek hck $$ [$HI $Hdur $Hs]
              imod H7 $$ Hnc with ⟨Hnc, Hs, #Hpcm⟩
              iframe Hnc
              imodintro
              wp_apply wp_processConfigurationLogEntry false r γ entry_ptr lvk (DFrac.own 1) ccfg' cfg'
                cidx' li' null $$ [$Hent $Hcfgs] as ⟨Hent, Hpc⟩
              · isplitr
                · ipureintro; exact hT23
                iright
                isplitr
                · iexists ssk; rw [← hdk]; iframe Hdatk; ipureintro; exact hssk
                simp only [Bool.false_eq_true, ↓reduceIte]; iexact HlcI
              icases Hpc with (⟨%Hn5, -⟩ | ⟨%cn, %ssn, %Hc5, Hcfgs, #Hdatn, Hcn, -⟩)
              · exfalso; apply Hn5
                have h5 : uint.nat lvk.Type' = 5 := by rw [hty, hck]; rfl
                word
              ihave %Hdeq := ownSlice_agree _ _ _ _ _ $$ Hdatk Hdatn
              wp_for_post_core
              imod ownSlice_persist $$ Hcn with #Hcn
              try wp_auto
              iframe
              iexists k + 1, cn, cfg', li', lvk.Index'
              have hctr : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by word
              rw [hctr]
              iframe index Hcfgs Hs Hcomp Htok Hli'
              isplitr
              · unfold cfgAtIs; iright; iexists ssn, ek; unfold cfgVal; iframe Hcn
                isplitr
                · ipureintro; exact Hc5.2
                ipureintro; rw [hidx]; exact ⟨by omega, hek, hck, Hdeq⟩
              isplitr
              · rw [Hk.2.2.1]; iexact Hpcm
              ipureintro
              refine ⟨by omega, by omega, ?_, Or.inr ⟨?_, by omega⟩⟩
              · rw [hidx, Nat.add_sub_cancel, htk, proto.lastCfgIdx_append_cfg _ _ hck]
                simp only [List.length_take]; omega
              · rw [hidx]; exact Hk.2.2.1
            · -- any other entry changes nothing
              wp_apply wp_processConfigurationLogEntry false r γ entry_ptr lvk (DFrac.own 1) ccfg' cfg'
                cidx' li' null $$ [$Hent $Hcfgs] as ⟨Hent, Hpc⟩
              · isplitr
                · ipureintro; exact hT23
                ileft; ipureintro; intro h; apply hck; rw [← hty, h]; rfl
              icases Hpc with (⟨%Hn5, Hcfgs⟩ | ⟨%cn, %ssn, %Hc5, -⟩)
              rotate_left
              · exfalso; apply hck; rw [← hty, Hc5.1]; rfl
              wp_for_post
              iframe
              iexists k + 1, cfg', ccfg', cidx', li'
              have hctr : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by word
              rw [hctr]
              iframe index Hcfgs Hs Hcomp Htok Hli' Hci' Hcm'
              ipureintro
              refine ⟨by omega, by omega, ?_, Hk.2.2.2⟩
              rw [Nat.add_sub_cancel, htk, proto.lastCfgIdx_append_noCfg _ _ (by simpa using hck)]
              exact Hk.2.2.1
          rename_i Hc
          have hkn : k = s.log.length + 1 := by
            have h1 : uint.nat lli = s.log.length := Hlilt.1
            simp only [decide_eq_true_eq] at Hc
            have hl62 : s.log.length < 2 ^ 62 := Hsf.2.2.2.2.2.2.1
            have h2 : k < 2 ^ 63 := by omega
            rw [← h1]; word
          wp_auto
          wp_apply wp_compactLogs r γ rc i rq.LastLogIndex' tid $$ [$Hr $Htok] as %cerr ⟨%Hce, Htok⟩
          · rw [Hxe]; iframe HcLb Hlatx HdLx; ipureintro; exact ⟨Hx1, Hx62⟩
          subst Hce
          wp_auto
          wp_join_done
          iexists { { s with term := T } with dur := d }, cfg', ccfg', cidx', li'
          iframe Hs Hpw HS Hll Hpnd Htok Happ Hcomp Hcfgs Hli' Hci' Hcm'
          isplitl
          · iexists _; iexact last
          ipureintro
          have htn : s.log.take (k - 1) = s.log := by
            rw [hkn, Nat.add_sub_cancel]; exact List.take_length
          refine ⟨⟨?_, Hk.2.2.2⟩, rfl, rfl, Hxd, ?_, rfl, rfl⟩
          · rw [Hk.2.2.1, htn]
          · have := Hdp.1; simp only at this ⊢; omega
        · have HNPM : ¬ prevMatch s.log x stx := HPM.2 (Or.inr ⟨e, hl, hte⟩)
          have Hneqt : lv.Term' ≠ rq.LastLogTerm' := by
            intro h; apply hte; rw [← Hlv.2.1, ← Hste, h]
          rw [decide_eq_false Hneqt]
          wp_auto
          -- discard: the log replaced by the committed prefix through `x` (the discard pending since the commit)
          have hdps : dp = some ⟨x, stx, snd⟩ := by
            rcases Hdp.2 with ⟨-, h, -⟩ | ⟨h, -⟩
            · exact absurd h HNPM
            · exact h
          subst hdps
          icases Hcase with (⟨%h, -⟩ | -)
          · exact absurd h (by simp)
          wp_apply (wp_getLastLog.1 r γ rc i _ _) $$ [$Hr $Hll] as %li0 %lt0 ⟨%Hlilt, Hll⟩
          have Hli62 : uint.nat li0 < 2 ^ 62 := by rw [Hlilt.1]; exact Hsf.2.2.2.2.2.2.1
          -- (#68 H2b, helper hc: N1) a snapshot exists (`latLb x`, `1 ≤ x`), so the hook `noSnap` is off
          ihave #Hsnn := isRaft_snapNone r γ rc i $$ Hr
          iapply wp_ncfupd _ _ rfl
          iintro Hnc
          imod (latLb_noSnap γ rc i x Hx1) $$ [$Hdur $Hsnn $Hlatx] Hnc with ⟨Hnc, %hns⟩
          iframe Hnc
          imodintro
          ihave Hwin := deleteRange_discard_win γ rc i { { s with term := T } with dur := d } ⟨x, stx, snd⟩ sst1 g
            (uint.nat li0) c ⟨Hsnd, Hx1, HNPM⟩ (by have := Hlilt.1; simp only at this ⊢; omega) hns
            iprop(ghostVar rc.dur.pw 1 (none : Option Pend) ∗ ∃ s'' : SState, srvV rc s'' ∗ stVS rc sst1 g ∗
              ghostVar rc.dur.pend (1 : Qp).half (none : Option (Nat × Nat × GoString)) ∗
              monoNatAuthOwn rc.dur.comp (1 : Qp).half x ∗ durLb γ i x ∗
              ⌜s''.log.length = x ∧ lastTerm s''.log = stx ∧ s''.dur.1 = x ∧ s''.term = T ∧
                s''.vterm = s.vterm ∧ s''.vcand = s.vcand ∧ s''.cidx = s.cidx⌝ ∗
              (∃ a' : Nat, monoNatAuthOwn rc.dur.applied (1 : Qp).half a' ∗ ⌜a' ≤ x⌝))
            $$ HI Hdur Hpw Hs HS [] Hpnd Hcomp Hlatx HlbX
          · simp only [pendHyps]; iframe Hae HlT
          ihave Hwin2 := Hwin $$ []
          · iintro Hpw %s'' Hs HS Hpnd Hcomp #Hdlx %Hf - Happ
            imodintro
            iframe Hpw
            iexists s''
            iframe Hs HS Hpnd Hcomp Hdlx Happ
            ipureintro; exact Hf
          imod Hwin2 with ⟨HW, HAU⟩
          ihave Hmn : (⌜uint.nat li0 < 2 ^ 64 - 1⌝ : IProp GF) $$ []
          · ipureintro; omega
          ihave HW' : logWin γ rc i (LogOp.del true (uint.nat (W64 1)) (uint.nat li0)) $$ [HW]
          · rw [show uint.nat (W64 1) = 1 from rfl]; iexact HW
          wp_apply_core HDel $$ Hmn Htok Hpeek HW'
          rw [show uint.nat (W64 1) = 1 from rfl]
          iintro HW Hnc
          imod HAU $$ HW Hnc with ⟨Hnc, HAU⟩
          iframe Hnc
          imodintro
          inext
          icases HAU with ⟨%A, Hown, Hcl⟩
          iexists A
          iframe Hown
          iintro %hi' ⟨Hown, Har⟩
          imod Hcl $$ %hi' [Hown Har] with ⟨Hcli, Hpw, %s'', Hs, HS, Hpnd, Hcomp, #Hdlx, %Hf, %a', Happ, %Ha'⟩
          · iframe
          imodintro
          iframe Hcli
          iintro Htok
          wp_auto
          obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7⟩ := Hf
          iapply wp_ncfupd _ _ rfl
          iintro Hnc
          ihave H8 := durLb_le_R γ rc i (fun _ _ => CoPset.mem_full) s'' d.1 $$ [$HI $Hdur $Hs $Hdl1]
          imod H8 $$ Hnc with ⟨Hnc, Hs, %Hdd⟩
          ihave H9 := snapProof.install_cfgs_R γ rc i s'' x (uint.nat rq.ConfigurationIndex') ss rcfg (by omega)
            $$ [$HI $Hdur $Hs $Hscfg $Hrcfg]
          imod H9 $$ Hnc with ⟨Hnc, Hs, #Hcci, #Hcmci, %Hci⟩
          iframe Hnc
          imodintro
          ihave %Hxa' := snapProof.applLb_le rc _ a' x $$ Happ HlbX
          obtain rfl : x = a' := by omega
          wp_apply wp_setLastLog r γ rc i _ x rq.LastLogIndex' rq.LastLogTerm' $$ [$Hr $Hll $Happ] as ⟨Hll, Happ⟩
          · ipureintro; omega
          wp_join_done
          iexists s'', rcfg, rcfg, rq.ConfigurationIndex', rq.ConfigurationIndex'
          rw [Hxe, Hste]
          have htk : s''.log.take x = s''.log := List.take_of_length_le (by omega)
          rw [htk] at Hci
          rw [hL1, hL2]
          iframe Hs Hpw HS Hll Hpnd Htok Happ Hcomp Hcfgs Hcci Hcmci
          isplitl
          · iexists _; iexact last
          ipureintro
          refine ⟨⟨Hci.1.symm, Or.inl rfl⟩, hL4, hL7, by omega, ?_, hL5, hL6⟩
          have h1 := Hdp.1; have h2 := Hdd; (try simp only at h1 h2); omega
    obtain ⟨Hs'T, Hs'c, Hs'd, Hs'g, Hs'vt, Hs'vc⟩ := Hs'
    wp_apply wp_setLastContact r γ rc i $$ [$Hr]
    rw [Hrv2]
    wp_apply wp_Copy_Discard dw rd.ty rd.v R (b.drop b.length) eof HnWT (by simp)
      $$ [$Hdw $Heof $HR $HRs] as %n0 %e0 ⟨%k0, %Hk0, HR⟩
    iapply wp_ncfupd _ _ rfl
    iintro Hnc
    icases Hannf with ⟨Hannf, Hch⟩
    ihave Hdn := respFire_pw γ rc i (.is snd T x stx) true (SState.term s') s' γc Hlaw rfl $$ [Hs Hannf Hch Hpw Hst]
    · iframe; iframe Hdur HI
    imod Hdn $$ Hnc with ⟨Hnc, Hs, Hdone, Hpw, Hst, Hw⟩
    iframe Hnc
    imodintro
    ihave Hdone : rc.hk.net.done i (.is snd T x stx) γc true (uint.nat rv.Term') $$ [Hdone]
    · rw [Hrv.2.2, ← Hs'T]; iexact Hdone
    iapply wp_fupd
    wp_apply wp_Respond rpc_ptr rpc γc _ _ _ $$ [rpc Hbag Hrsp Hdone] as ⟨rpc, Hsent⟩
    · iframe rpc Hbag
      unfold rpcRespAnyP
      iright
      iexists rsp
      isplitr
      · ipureintro; exact ⟨rfl, rfl⟩
      unfold isRespQ
      iexists _
      iframe Hrsp
      isplitr [Hdone]
      · iapply snapProof.isResp_intro γ { rv with Success' := true } Hrv.1 $$ Hrvt
      · iexact Hdone
    imod (respSent_pw rc _ _ _ _) $$ [Hpw Hst Hw Hsent] with ⟨Hpw, Hst⟩
    · iframe Hpw Hst Hw Hsent
    imodintro
    wp_auto
    iapply HΦ
    have Hvm' : voteMatches sst1 s' := by
      unfold voteMatches at Hvm1 ⊢
      simp only at Hvm1; rw [Hs'vt, Hs'vc, Hs'T]; exact Hvm1
    ihave Hmo := mainOwnAtG_intro' r γ rc i s' st1 x sst1 g cfg' ccfg' cidx' li' lch γl bs x
      Hvm' Hs'g ⟨Hs'd, by omega⟩ (Nat.le_refl _) Hcf' Hcap (mslotJ rc.hk i st btn opv st1)
      $$ [Hs Hpw HS Hll Hst Happ Hprod Hcfgs Hlown Hvreg Hpnd Hcomp Htn]
    · iframe; iframe #
      ileft; ipureintro; exact Hst1.2
    icases mainOwnAtG_J r γ rc i s' st1 st btn opv $$ Hmo with ⟨%b', %o', Hmo, %Hrel⟩
    iexists s', st1, b', o'
    iframe Htok Hmo
    isplitr; · ipureintro; exact Hrel
    rcases Hst1.1 with h | ⟨h1, h2⟩
    · ileft; ipureintro; left; exact h
    · rcases Hstv with h3 | h3 | h3
      · ileft; ipureintro; left; rw [h1, h3]
      · iright
        isplitr
        · ipureintro; exact ⟨h1, h3, by rw [Hs'T, h2]⟩
        iexists snd
        rw [← h2]
        iframe HlT
        ipureintro; exact Hsnd
      · exact absurd (h1.trans h3) Hst1.2
  iapply BigAndL.bigAndL_cons.2
  isplit
  · dsimp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, sch, γs
    isplitr
    · ipureintro; rfl
    ihave #Hsc0 := is_bag_is_chan _ _ _ $$ Hsbag
    iframe Hsc0
    iapply bag_recv_au $$ [$Hlc1 $Hlc2] Hsbag
    inext
    iintro %v HF
    iexfalso; iexact HF
  · iapply BigAndL.bigAndL_nil.2
    itrivial

end proof

end Perennial

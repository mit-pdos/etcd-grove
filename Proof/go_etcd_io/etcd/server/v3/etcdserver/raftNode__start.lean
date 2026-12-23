/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/raftNode__start.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReplayWorkerTerms

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.raftNode__start
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRaftLoop
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RaftLoopFreeze
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.raftNode__tick
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.raftNode__processMessages
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.updateCommittedIndex
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.raftNode__onStop
public import Spec.go_etcd_io.raft.v3.IsEmptySnap
public import Spec.go_etcd_io.raft.v3.IsEmptyHardState
public import Spec.go_etcd_io.raft.v3.raftpb.HardState__GetCommit
public import Spec.go_etcd_io.raft.v3.raftpb.HardState__GetTerm
public import Spec.go_etcd_io.raft.v3.raftpb.Entry__GetType
public import Spec.google_golang_org.protobuf.proto.CloneSnapshot
public import Spec.go_etcd_io.raft.v3.MemoryStorage__ApplySnapshot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapCert
public import Spec.go_etcd_io.raft.v3.MemoryStorage__Append
public import Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__GetIndex
public import Spec.go_uber_org.zap.Uint64
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Fatal
public import Spec.go_uber_org.zap.Duration
public import Spec.go_uber_org.zap.Logger__Warn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NodeBridge
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashSteps

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove


open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

-- (2026-10-22) the unused-variables linter walks the proof's info tree: 8s of this module's CPU
set_option linter.unusedVariables false in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem raftNode.start.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (wp_tick : raftNode.tick.spec (GF := GF) (hG := hG))
    (wp_processMessages : raftNode.processMessages.spec (GF := GF) (hG := hG))
    (wp_updateCommittedIndex : updateCommittedIndex.spec (GF := GF) (hG := hG))
    (wp_onStop : raftNode.onStop.spec (GF := GF) (hG := hG))
    (wp_IsEmptySnap : IsEmptySnap.spec (GF := GF) (hG := hG))
    (wp_IsEmptyHardState : IsEmptyHardState.spec (GF := GF) (hG := hG))
    (wp_GetCommit : raftpb.HardState.GetCommit.spec (GF := GF) (hG := hG))
    (wp_GetTerm : raftpb.HardState.GetTerm.spec (GF := GF) (hG := hG))
    (wp_GetType : raftpb.Entry.GetType.spec (GF := GF) (hG := hG))
    (wp_CloneS : proto.CloneSnapshot.spec (GF := GF) (hG := hG))
    (wp_Error : zap.Error.spec (GF := GF) (hG := hG))
    (wp_Fatal : zap.Logger.Fatal.spec (GF := GF) (hG := hG))
    (wp_Duration : zap.Duration.spec (GF := GF) (hG := hG))
    (wp_Warn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    -- (2026-10-31, #3) a snapshot `Ready`'s `ApplySnapshot`, `Append`, and its log line
    (wp_ApplySnapshot : MemoryStorage.ApplySnapshot.spec (GF := GF) (hG := hG))
    (wp_MSAppend : MemoryStorage.Append.spec (GF := GF) (hG := hG))
    (wp_SMGetIndex : raftpb.SnapshotMetadata.GetIndex.spec (GF := GF) (hG := hG))
    (wp_Uint64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (wp_Info : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (wp_EntryIndex : raftpb.Entry.GetIndex.spec (GF := GF) (hG := hG))
    (wp_EntryTerm : raftpb.Entry.GetTerm.spec (GF := GF) (hG := hG))
    (wp_after : replayTerms.after.spec (GF := GF) (hG := hG))
    -- (I-N; member-start lead 13) the applied members' ids at a committed log past the boot log are the voters
    (hMemIds : srvMemIds_cfg.law (GF := GF)) :
    raftNode.start.spec (GF := GF) (hG := hG) := by
  have wp_IsEmptySnapG := wp_IsEmptySnap
  have wp_IsEmptySnap := wp_IsEmptySnap_nil wp_IsEmptySnap
  have wp_IsEmptyHardState := wp_hardStateAt_IsEmptyHardState wp_IsEmptyHardState
  have wp_GetCommit := wp_hardStateAt_GetCommit wp_GetCommit
  have wp_GetTerm := wp_hardStateAt_GetTerm wp_GetTerm
  have wp_GetType := wp_entryAt_GetType wp_GetType
  intro E γ r rh L R
  letI := srvStor (GF := GF) γ.node
  wp_start as ⟨#Hr, #Hrh, HR, Htok, Hdone, HS, Hwt, #Hmsinv, #Hslb0⟩
  iunfold rnWalTokLK at Hwt
  icases Hwt with ⟨Hwt, #Hbc, Hwl⟩
  ihave #Hr' := Hr
  iunfold isRaftNode at Hr'
  iNamed Hr'
  ihave #Henv0 := Henv
  iunfold rnEnvOk at Henv0
  icases Henv0 with ⟨-, %HEn, -, #HriL, -⟩
  ihave %hbootL := srvRaftLogInv_bootLen_pos E.γr.raft $$ HriL
  rw [HEn.1] at hbootL
  have HEai : uint.Z E.γr.raft.ai0 = γ.pre.length := HEn.2.2
  wp_auto
  iunfold isRNTicker at Htki
  icases Htki with ⟨%tc, #Htc, #Htcb, #HtkStop⟩
  iunfold isRaftNodeIfc at Hni
  icases Hni with ⟨%ni, %Hnieq, -, #HReady, #HAdv, #HAdvS, #HTick, #HStop, #HRI, -, #Hisn⟩
  subst Hnieq
  iunfold isRNTransport at Htri
  icases Htri with ⟨%ti, %Htieq, #HSend, #HTrStop⟩
  subst Htieq
  ihave %Hsok := isWalStorage_ok st $$ Hsti
  obtain ⟨si, Hsieq⟩ := Hsok
  subst Hsieq
  -- (wal-link L3) the loop's reader token of the storage's lock, out of its WAL share
  icases Hwl with ⟨%stl, %cidl, #Hstl, #Hmeta0, Hpurge0, Hrd⟩
  icombine Hst Hstl gives %Hstleq
  have Hstleq' : stl = GoInterface.ok si := by first | exact Hstleq.symm | exact Hstleq.2.symm
  subst Hstleq'
  ihave Hwl : iprop(∃ (st : GoInterface) (cid : w64), rnStorageAddr r ↦□ st ∗
      walMetaIs γ.wal.h γ.id cid ∗ walPurgeRight γ.wal.h) $$ [Hpurge0]
  · iexists _, cidl; iframe Hstl Hmeta0 Hpurge0
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hrpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 $$ []
  · iPkgInit
  ihave #Hpbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  iunfold rnStopBag at Hstci
  icases Hstci with ⟨%γst, #Hstb⟩
  ihave #Hrh0 := isReadyHandler_hide rh R E.γr γ.id $$ Hrh
  iunfold isReadyHandler at Hrh
  icases Hrh with ⟨%gl, %ul, %uls, %uci, %mid, %hme, #Hgl, #Hul, #Huls, #Huci, #Hglt, #Hult, #Hulst, #Hucit⟩
  have hm : mid = γ.id := hme _ rfl
  subst mid
  iunfold isRNTimeoutDetector at Htdi
  icases Htdi with ⟨%Htdnn, #HtdReset, #HtdObserve⟩
  ihave Hsi : (srvInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  iunfold srvInit at Hsi
  icases Hsi with ⟨⟨⟨%ghl, #Hghl, #Hghls⟩, ⟨%gil, #Hgil, #Hgils⟩, ⟨%gpc, #Hgpc, #Hgpcs⟩,
    ⟨%clc, #Hclc, #Hclcs⟩, -⟩, -⟩
  iunfold gaugeSetSpec at Hghls Hgils Hgpcs
  iunfold go_etcd_io.etcd.server.v3.storage.mvcc.counterSpec at Hclcs
  icases Hclcs with ⟨#HlcInc, -⟩
  try wp_auto
  ipersist internalTimeout
  wp_apply wp_fork $$ [Htok Hdone r rh HR HS Hwt Hwl Hrd]
  · -- the goroutine
    wp_apply wp_with_defer as %defer defer
    iunfold rnWorkerStartTok at Hdone
    icases Hdone with ⟨Hdone, %initial, Hreplay, #Hseed⟩
    try wp_auto
    -- (D22a) `raftTerm`, the latest non-empty `HardState`'s term, carried to the batches; (D22 S-b)
    -- `0` or a term raft handed out the witness of (`rnRtOk`); (D22l) `0` or the term of raft's
    -- `prevHardSt` `p`, the driver's (`rnLoopTokP`)
    -- (S1) the restart data (persistent; restart S3 item 7: `isRaftNode`'s `Hrok`), for the stop's
    -- bound at each exit (`rnRestartOk_a0_le`)
    iunfold rnLoopTok at Htok
    icases Htok with ⟨%hbase, %p0, Htok, %hp0⟩
    ihave #Hinitial := rnReplayState.advance γ initial _ _ hbase $$ Hseed
    ihave HI : iprop(∃ (L' : List EntryModel) (b : Bool) (rt : w64) (p : HardStateM) (view : GoSlice),
        "#Hhistory" ∷ rnReplayState γ view (rnLogOf γ L').length ∗
        "terms" ∷ terms_ptr ↦ view ∗ "islead" ∷ islead_ptr ↦ b ∗ "raftTerm" ∷ raftTerm_ptr ↦ rt ∗
        -- (keepfix (c) step 1) `0` only while `prevHardSt` is the restored one, of term `t0`
        "%Hrt" ∷ ⌜rt = p.Term' ∨ (uint.Z rt = 0 ∧ p.Term' = γ.t0)⌝ ∗
        "Htok" ∷ rnLoopTokP γ L' p b ∗ "HR" ∷ R ∗ "HS" ∷ E.S ∗
        -- (2026-10-31) the loop's half of the WAL's open token; (2026-11-03, R2b-1 stage 6) the
        -- stop's claim, the metadata and the purge's right, for `onStop`'s `Close`
        "Hwt" ∷ rnWalTok γ r (1 : Qp).half ∗
        "Hwl" ∷ (∃ (st : GoInterface) (cid : w64), rnStorageAddr r ↦□ st ∗
          walMetaIs γ.wal.h γ.id cid ∗ walPurgeRight γ.wal.h) ∗
        -- (wal-link L3) the loop's reader token of the storage's lock (its `Save`s, `SaveSnap`, `Sync`)
        "Hrd" ∷ walStorRd (GoInterface.ok si) γ.wal.h)
        $$ [terms islead raftTerm Htok HR HS Hwt Hwl Hrd]
    · iexists L, false, _, p0, initial
      iframe Hinitial
      iframe
      ipureintro; right; exact ⟨rfl, hp0⟩
    wp_for HI
    rw [method_unfold (t := go.GoType.PointerType raftNode.ty) (m := go!"Ready")]
    wp_auto_lc 4
    rw [method_unfold (t := go.GoType.PointerType raftNodeConfig.ty) (m := go!"Ready")]
    wp_auto
    wp_apply HReady as %rc #Hrc
    wp_apply_core chan.wp_select_blocking_nil
    -- `<-r.ticker.C`: a tick
    iapply BigAndL.bigAndL_cons.2
    isplit
    · icases Htcb with (%Htcn | ⟨%γt, #Htb⟩)
      · iright
        iapply chan.nilClausePre_recv time.Time _ _ Htcn
      ileft
      simp only [chan.blockingClausePre]
      iexists time.Time, inferInstance, inferInstance, inferInstance, inferInstance, tc, γt
      isplitr
      · ipureintro; rfl
      isplitr
      · iapply is_bag_is_chan $$ Htb
      iapply bag_recv_au γt tc _ _ $$ [$Hlc1 $Hlc2] Htb
      inext
      iintro %t -
      wp_auto
      wp_apply wp_tick E γ r $$ [$Hpkg $Hr]
      wp_for_post
      iframe
      iexists L', b, rt, p, view
      iframe Hhistory
      iframe
      ipureintro; exact Hrt
    -- `rd := <-r.Ready()`
    iapply BigAndL.bigAndL_cons.2
    isplit
    · ileft
      simp only [chan.blockingClausePre]
      iunfold rnLoopTokP at Htok
      icases Htok with ⟨%sent, %cums, %S, %ro, Hdrv, %Hld, Hwv, Hrun, Hprod, Hauth, %Hcums, %Hix, #Hfzt,
        %Hc0, #HcL0⟩
      iunfold rnDrv at Hdrv
      icases Hdrv with ⟨Hdrv, Hcfg⟩
      icases isReadyChan_recvAu γ.nl rc γ.node.cl srvClusterN γ.id (rnDrvSt γ L' p S ro) _ rfl
        $$ Hrc Hisn Hdrv with ⟨%γc, #Hch, Hau⟩
      iexists Ready, inferInstance, inferInstance, inferInstance, inferInstance, rc, γc
      isplitr
      · ipureintro; rfl
      isplitr
      · iexact Hch
      iapply Hau $$ [$Hlc1 $Hlc2]
      inext
      iintro %rd Hgot
      -- (2026-10-27) the log's indices, at the start's index (`rnEnvOk`'s)
      have HLi : srvIdxOkW E.γr.raft.ai0 L' := by
        obtain ⟨ai, hai, hidx⟩ := Hix
        have h2 : uint.Z ai = uint.Z E.γr.raft.ai0 := by rw [hai, HEai]
        have hae : ai = E.γr.raft.ai0 := by word
        rw [← hae]; exact hidx
      -- (S1) the restart point's backend log at or below the hard state's commit, for `onStop`
      ihave %Ha0p := rnRestartOk_a0_le γ _ Hc0 $$ Hrok
      imod rn_ready_recv E γ L' p S ro rd HLi Hc0 $$ Henv Hrsb Hrok Hcfg Hgot
        with (⟨%ce, %es, %p', %S', %r', %qms, Hdata, Hbusy, #Hdlb, #Hhsc, %HidxN, %Hcm⟩ | Hsnap)
      rotate_left
      · -- (2026-10-31, #3) **The `Ready`-snapshot branch** (raft.go:256-342): the snapshot cloned
        -- twice (`raftSnap`, the apply thread's), the batch on `applyc` (`rnApSnap`), `SaveSnap`,
        -- `Save`, `Sync`, notifyc's first send, `MemoryStorage.ApplySnapshot` (`readySnap`'s range,
        -- its `nodeAppliedLb` for `J.B` and `nodeCommitLb` for `J.DL` (2026-11-02, the lean merge;
        -- until then `snapGiven` and `rn_storDL`), `snapshotValid` for `J.SV`), the entries'
        -- `Append`, notifyc's second send, `Advance`'s snapshot clause over `snapReceipt`, and
        -- `raftAdvancedC` closed with the frozen dummy entry
        letI : MemStorReg GF := ⟨γ.reg⟩
        icases Hsnap with ⟨%es, %A', %p', %l, %S', %r', %qms, Hdata, Hbusy, #Hhsc, %HidxN, %Hcm⟩
        iunfold rnBusySP at Hbusy
        icases Hbusy with ⟨Hpend, Hbcv, %Hbs⟩
        obtain ⟨HbA, HbPre, HbD, HbPos, Hb61, Hbwa, Hbc0⟩ := Hbs
        icases rnReadySnap_entered E γ _ _ _ _ _ _ _ _ _ _ _ _ $$ Henv Hdata with ⟨Hdata, #Hentered⟩
        icases rnReadySnap_bootLen E γ _ _ _ _ _ _ _ $$ Henv Hdata with ⟨Hdata, %Hbb⟩
        iunfold rnReadySnap at Hdata
        icases Hdata with ⟨%ceL, %esL, %msL, %hs, ⟨%S1, %r1, HrSn⟩, %HwSteps, #Hdc, #Hce, #Hcea, %HA', #HC, #HsvV, #Hinstalled, #Hes, #Hesa, #Hesz,
          #Hmsl, %HmsL, Hraw, ⟨%ss, #Hss, %Hr'⟩, #Hhs, #HhsC, %Hp', ⟨%rsL, #Hrs, #Hrsok⟩⟩
        subst HmsL
        obtain ⟨-, HLA, Hfit, Hlast, Horder⟩ := HA'
        icases readySnap_other_leader γ.node.cl srvClusterN γ.id rd _ [] _ l $$ HrSn with ⟨%Hother, HrSn⟩
        ihave %Hreceiver := enteredByCluster_mem γ.node.cl γ.id $$ Hentered
        have Hremote : ∀ id, γ.node.cl.leaderIds ≠ GMap.listToSet [id] := by
          intro id he
          obtain ⟨sender, hm, hne⟩ := Hother
          rw [he, GMap.elem_of_list_to_set, List.mem_singleton] at hm
          rw [he, GMap.elem_of_list_to_set, List.mem_singleton] at Hreceiver
          exact hne (hm.trans Hreceiver.symm)
        iunfold readySnap at HrSn
        icases HrSn with ⟨%Hl, Hsn, #HcL, #Hcert, ⟨%k, %old, %Hk, Hlog, Hend⟩, #Hgiven, #HcLbS,
          ⟨#HsnLoc, #HrestoreSrc, -⟩, -, %Hrns⟩
        obtain ⟨-, Hptr, -, -, -, -, -, -, -, Hli⟩ := Hl
        -- the snapshot's log `A'`, `pre ++ A'` the snapshot's index long
        have hlenA : (γ.pre ++ A').length = uint.nat l.snap.Metadata'.Index' := by
          have h := congrArg List.length HbA
          simp only [srvLE, strip, List.length_map] at h
          rw [← HbD]; exact h
        wp_auto
        -- the `SoftState`: the leader, the gauges, the ready handler
        -- (2026-11-03, R2b-3) `islead` true only at the role after the `Ready` leader
        ihave %Hssc : ⌜ss = none ↔ rd.SoftState' = null⌝ $$ []
        · cases ss with
          | none => iunfold softStateIs at Hss; icases Hss with %H; ipureintro; simp [H]
          | some x =>
            iunfold softStateIs at Hss; icases Hss with ⟨%H, -⟩; ipureintro; simp [H]
        wp_join iprop(∃ b' : Bool, islead_ptr ↦ b' ∗ rd_ptr ↦ rd ∗ rh_ptr ↦ rh ∗ r_ptr ↦ r ∗
            ⌜b' = true → r' = StateLeader⌝)
          at next with [islead rd rh r] as ⟨%b', islead, rd, rh, r, %Hb'⟩
        · wp_if_destruct
          · -- nil
            isplitr
            · itrivial
            iexists _; iframe islead rd rh r
            ipureintro
            have hs0 : ss = none := Hssc.2 (by first | exact Hif | simpa using Hif)
            subst hs0
            simp only [roleAfter, Option.map_none, Option.getD_none] at Hr'
            rw [Hr']; exact Hld
          · obtain ⟨⟨lead, rs⟩, hss⟩ : ∃ x, ss = some x :=
              Option.ne_none_iff_exists'.1 (fun h => Hif (Hssc.1 h))
            subst hss
            iunfold softStateIs at Hss
            icases Hss with ⟨-, #Hlead, #Hrs⟩
            try simp only [None']
            wp_auto
            -- `newLeader`
            wp_join (Q := fun v => iprop(∃ nl : Bool, ⌜v = #nl⌝ ∗ rh_ptr ↦ rh ∗ rd_ptr ↦ rd))
              with [rh rd]
            · iexists false
              iframe
              ipureintro; rfl
            · wp_apply Hglt as %gv -
              iexists _
              iframe
              ipureintro; rfl
            iintro ⟨%nl, %Hv, rh, rd⟩
            subst Hv
            wp_auto
            -- `leaderChanges.Inc()`
            wp_join with [rh rd]
            · wp_apply HlcInc
              wp_join_done
            -- `hasLeader.Set(0 or 1)`
            wp_join with [rh rd]
            · wp_apply Hghls
              wp_join_done
            · wp_apply Hghls
              wp_join_done
            wp_apply Hult
            · unfold leadSeen
              iintro !> %_
              rw [HEn.1]; iexact Hentered
            -- `isLeader.Set(1 or 0)`
            wp_join with [rh rd]
            · wp_apply Hgils
              wp_join_done
            · wp_apply Hgils
              wp_join_done
            wp_apply Hulst
            wp_apply HtdReset
            isplitr
            · itrivial
            iexists _
            iframe islead rd rh r
            ipureintro
            intro hb
            simp only [roleAfter, Option.map_some, Option.getD_some] at Hr'
            rw [Hr']
            first | (simp at hb; exact hb) | simpa [StateLeader] using hb
        irename Hlc3 => HlcA
        irename Hlc4 => HlcB
        -- the read states: the last one to `readStateC` (or a timeout, or `<-r.stopped`: return)
        ihave %Hrsl := ownSlice_len _ _ _ $$ Hrs
        ihave #Hrsci' := Hrsci
        iunfold isRNReadStateC at Hrsci'
        iunfold isReadStateC at Hrsci'
        icases Hrsci' with ⟨%γrs, #Hrsb⟩
        wp_join (Q := fun v => iprop((⌜v = executeVal⌝ ∗ rd_ptr ↦ rd ∗ r_ptr ↦ r) ∨
            (⌜v = returnVal #()⌝ ∗ E.ST ∗ nodeRunning γ.nl γ.node.cl srvClusterN (1 : Qp).half ∗
              storage.walOpen γ.wal.h (1 : Qp).half ∗ (token γ.wal.app ∗ rnStopTok E.keep γ.wal.stop))))
          with [rd r]
        · -- no read states
          ileft
          iframe
          try (ipureintro; rfl)
        · -- `len(rd.ReadStates) != 0`: send the last one (or time out, or return on `r.stopped`)
          have hlen : 0 < rsL.length := by
            have h1 := Hrsl.1
            have hne : rd.ReadStates'.len ≠ W64 0 := by
              intro h; apply Hif; rw [h]
            have h3 : sint.Z rd.ReadStates'.len ≠ 0 := by
              intro h; apply hne; word
            have h2 := Hrsl.2
            have h4 : sint.nat rd.ReadStates'.len = (sint.Z rd.ReadStates'.len).toNat := rfl
            omega
          obtain ⟨rs, Hrs_lookup⟩ : ∃ rs, rsL[rsL.length - 1]? = some rs :=
            ⟨_, List.getElem?_eq_getElem (by omega)⟩
          have hpos : 0 < sint.Z rd.ReadStates'.len := by
            have h4 : sint.nat rd.ReadStates'.len = (sint.Z rd.ReadStates'.len).toNat := rfl
            have h2 := Hrsl.2
            have h1 := Hrsl.1
            omega
          have hz : sint.Z (rd.ReadStates'.len - W64 1) = sint.Z rd.ReadStates'.len - 1 := by word
          rw [if_pos ⟨by omega, by omega⟩]
          wp_apply wp_load_slice_index rd.ReadStates' (sint.Z (rd.ReadStates'.len - W64 1)) rsL
            DFrac.discard rs (by omega) $$ [] as -
          · iframe Hrs
            ipureintro
            rw [← Hrs_lookup]
            congr 1
            have h4 : sint.nat rd.ReadStates'.len = (sint.Z rd.ReadStates'.len).toNat := rfl
            have h1 := Hrsl.1
            omega
          wp_apply (lc := 2) (time.After.spec_pkgInit time.wp_After _) as %ach %γa #Ha
          ihave #Hrsk := (BigSepL.bigSepL_lookup (Φ := fun _ rs => srvReadStateOk (GF := GF) E.γr.raft E.RQ rs)
            Hrs_lookup) $$ Hrsok
          wp_apply_core chan.wp_select_blocking
          -- `r.readStateC <- rs`
          iapply BigAndL.bigAndL_cons.2
          isplit
          · simp only [chan.blockingClausePre]
            iexists ReadState, inferInstance, inferInstance, inferInstance, inferInstance, rsc, γrs, rs
            isplitr
            · ipureintro; exact ⟨rfl, rfl⟩
            isplitr
            · iapply is_bag_is_chan $$ Hrsb
            iapply bag_send_au γrs rsc _ rs _ $$ [$Hlc1 $Hlc2] Hrsb Hrsk
            inext
            try wp_auto
            ileft
            iframe
            try (ipureintro; rfl)
          -- `<-time.After(internalTimeout)`: a warning
          iapply BigAndL.bigAndL_cons.2
          isplit
          · simp only [chan.blockingClausePre]
            iexists time.Time, inferInstance, inferInstance, inferInstance, inferInstance, ach, γa
            isplitr
            · ipureintro; rfl
            isplitr
            · iapply is_bag_is_chan $$ Ha
            iapply bag_recv_au γa ach _ _ $$ [$Hlc1 $Hlc2] Ha
            inext
            iintro %t -
            wp_auto
            wp_apply wp_Duration _ _ $$ [$Hzap] as %f1 -
            wp_apply wp_slice_literal
            isplitr
            · ipureintro; rfl
            iintro %fsl -
            wp_auto
            wp_apply wp_Warn lg _ _ $$ [$Hzap]
            · iexact Hlgnn
            try wp_auto
            ileft
            iframe
            try (ipureintro; rfl)
          -- `<-r.stopped`: return
          iapply BigAndL.bigAndL_cons.2
          isplit
          · simp only [chan.blockingClausePre]
            iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, stc, γst
            isplitr
            · ipureintro; rfl
            isplitr
            · iapply is_bag_is_chan $$ Hstb
            iapply bag_recv_au γst stc _ _ $$ [$Hlc1 $Hlc2] Hstb
            inext
            iintro %u ⟨HST, Hrun2, Hwo2, Hwap⟩
            try wp_auto
            iright
            iframe HST Hrun2 Hwo2 Hwap
            ipureintro; rfl
          iapply BigAndL.bigAndL_nil.2
          itrivial
        iintro (⟨%Hv, rd, r⟩ | ⟨%Hv, HST, Hrun2, Hwo2, Hwap⟩)
        rotate_left
        · -- returned (`<-r.stopped`): the deferred `onStop`, with the running token's two halves
          subst Hv
          wp_auto
          wp_for_post
          ihave Hrun := rnRun_join γ.nl γ.node.cl srvClusterN $$ [$Hrun $Hrun2]
          ihave Hwt := rnWalTok_join γ r _ $$ [$Hst $Hwt $Hwo2]
          wp_apply wp_onStop E γ r $$ [$Hpkg $Hr $Hdone $HST $Hrun $Hwt Hwl Hwap Hwv Hpend Hprod Hauth]
          · icases Hwap with ⟨Hwap, Hws⟩
            iframe Hws Hwap Hwl
            ihave #Hidx := cum_idx_last γ.cum cums L' sent.length Hcums.1 Hcums.2 $$ Hauth
            iexists S, p, L', sent
            iframe Hwv Hprod Hidx HcL0
            ipureintro; exact Ha0p
          itrivial
        subst Hv
        wp_auto_lc 3
        -- (D22a) `if !raft.IsEmptyHardState(rd.HardState) { raftTerm = rd.HardState.GetTerm() }`
        wp_apply wp_IsEmptyHardState rd.HardState' hs $$ [$Hrpkg $Hhs] as %ehs0 %Hehs0
        -- (D22l) the term recorded is `0` or `prevHardSt`'s after the `Ready` (`p'`)
        wp_join iprop(∃ rt' : w64, raftTerm_ptr ↦ rt' ∗ rd_ptr ↦ rd ∗
            ⌜rt' = p'.Term' ∨ (uint.Z rt' = 0 ∧ p'.Term' = γ.t0)⌝) at next
          with [raftTerm rd] as ⟨%rt', raftTerm, rd, %Hrt'⟩
        · cases ehs0
          · -- a non-empty hard state: `prevHardSt`'s now, its term recorded
            have Hne : hs ≠ HardStateModel.empty := fun h => absurd (Hehs0.2 h) (by decide)
            wp_auto
            wp_apply wp_GetTerm rd.HardState' hs $$ [$Hpbpkg $Hhs]
            (try wp_auto)
            isplitr
            · itrivial
            iexists _
            iframe
            ipureintro; left
            rw [Hp', phsNext_toM_ne p hs Hne]; rfl
          · (try wp_auto)
            isplitr
            · itrivial
            iexists _
            iframe
            ipureintro
            rw [Hp', phsNext_toM_empty p hs (Hehs0.1 rfl)]; exact Hrt
        -- the batch's raft term, with the witness bounding the batch (`nodeDriver_hardStateCommitted`,
        -- on the busy driver at `p'`)
        ihave #Hrtok := rnRtOk_of_hsC γ rt' A' p' Hrt' $$ Hhsc []
        · ileft; ipureintro; have := uint_nat_eq p'.Commit'; omega
        -- `notifyc` (2026-10-31, #3: two sends, after `Sync` and after the messages, the
        -- two-receive notify, `NotifyC2.lean`), `raftAdvancedC`
        wp_apply chan.wp_make2 (V := Unit) $$ [] as %nc %γnc0 ⟨#Hncch, %Hncap, Hncown⟩
        · ipureintro; decide
        -- (sweep repairs 1, W2) the first send's payload: the WAL's records at or above the
        -- snapshot's index, from its `SaveSnap` (`rnApSnap`'s)
        imod start_notify2 (rnSnapSent1 γ.wal γ.walK.γc l.snap.Metadata'.Index') iprop(True) nc γnc0
          (by rw [Hncap]; rfl) $$ Hncch Hncown with
          ⟨%γnc, %Hγnc, #Hncb, Hnsnd, Hnrcv⟩
        wp_apply chan.wp_make2 (V := Unit) $$ [] as %ac %γac ⟨#Hacch, -, Hacown⟩
        · ipureintro; decide
        -- its close carries the node's applied index at the snapshot's and the frozen dummy entry
        imod alloc_stop_chan (E := ⊤) iprop(nodeAppliedLb γ.node.cl γ.key (γ.pre ++ A').length ∗
            nodeCommitLb γ.node.cl γ.key (γ.pre ++ A').length ∗
            srvFrozenAt γ.γs (γ.pre ++ A').length ∗ srvFrozenBelow γ.γs (γ.pre ++ A').length ∗
            rnWalHanded γ (γ.pre ++ A').length) γac ac
          $$ Hacch Hacown with Hacp
        icases ownStopChan_pending_unknown _ _ _ $$ Hacp with ⟨Hacp, #HacU⟩
        -- `proto.Clone(rd.Snapshot)`, twice (`raftSnap`, the apply thread's): both frozen
        ihave #Hppkg : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
        · iPkgInit
        rw [← Hptr]
        wp_apply wp_CloneS.2.2.2.1 l.ptr _ l.snap $$ [$Hppkg $Hsn] as %c1 ⟨Hsn, Hc1⟩
        imod ownSnapS_persist _ _ _ $$ Hc1 with #Hc1
        ihave #Hc1M := ownSnapS_M _ _ _ $$ Hc1
        have hidx0 : decide (l.snap.Metadata'.Index' = W64 0) = false := by
          apply decide_eq_false; intro h; rw [h] at HbPos; simp at HbPos
        wp_apply wp_IsEmptySnapG c1 DFrac.discard (some l.snap) $$ [$Hrpkg] as %empty ⟨%Hempty, -⟩
        · simp only [snapOpt]; iexact Hc1M
        simp only [Option.elim, hidx0] at Hempty
        subst Hempty
        (try wp_auto)
        have ha : γ.a0.length ≤ (rnLogOf γ A').length := by
          simp only [rnLogOf, List.length_map, hlenA]
          rcases Hbwa with ha | ha
          · simp [ha]
          · exact Nat.le_of_lt ha
        ihave #Hempty := rnReplayState.empty γ _ ha
        rw [method_unfold (t := go.GoType.PointerType replayTerms.ty) (m := go!"appendEntries")]
        (try wp_auto)
        wp_apply rnReplayState.appendEntries γ slice.nil rd.Entries' _ esL es Horder
          (fun _ _ h => False.elim (Nat.not_lt_of_ge ha h)) wp_EntryIndex wp_EntryTerm
          $$ [$Hpkg $Hempty $Hes $Hesa] as %next #Hnext
        ihave %hce0 : ⌜ceL.length = 0⌝ $$ []
        · iunfold entriesAt at Hcea; icases Hcea with ⟨%h, -⟩; ipureintro; exact h
        ihave %hlen := ownSlice_len rd.CommittedEntries' _ ceL $$ Hce
        have hc0 : ¬ sint.Z (W64 0) < sint.Z rd.CommittedEntries'.len := by word
        (try wp_auto)
        (try simp only [hc0, decide_false, ↓reduceIte])
        (try wp_auto)
        rw [← Hptr]
        wp_apply wp_CloneS.2.2.2.1 l.ptr _ l.snap $$ [$Hppkg $Hsn] as %c2 ⟨Hsn, Hc2⟩
        imod ownSnapS_persist _ _ _ $$ Hc2 with #Hc2
        ihave #Hc2M := ownSnapS_M _ _ _ $$ Hc2
        irename notifyc => Hncl
        irename raftAdvancedC => Hacl
        irename raftTerm => Hrtl
        ipersist ap
        ihave #Hapf := ap
        iStructNamed Hapf
        -- the snapshot's log `A'` committed with its indices (`E.C A'`, `rnEnvOk`)
        ihave #Henv' := Henv
        iunfold rnEnvOk at Henv'
        icases Henv' with ⟨-, -, -, -, -, -, #HCback, -⟩
        ihave #HCl := HCback $$ %A' HC
        icases HCl with ⟨#HLb, %HidxOk⟩
        wp_bind (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.updateCommittedIndex))
          (Val #ap_ptr)) (Val #rh))
        iapply (wp_updateCommittedIndex ap_ptr rh rd.CommittedEntries' ceL A' [] R E.γr c2 l.snap)
          $$ [HR]
        · rw [List.append_nil]
          iframe HR; iframe #
          isplitr
          · ipureintro; exact HidxOk
          ipureintro
          right
          refine ⟨rfl, ?_⟩
          simp only [List.length_append] at hlenA
          word
        inext
        iintro ⟨HR, -, Hcal⟩
        icases Hcal with (%Hnull | #Hcal)
        · iexfalso
          ihave #Hc2M' := Hc2M
          iunfold ownSnapM at Hc2M'
          icases Hc2M' with ⟨%ds, %pm, %uf, %Hnn, #HD, #Hd, #HM, #Hm, #Hpb⟩
          exact absurd Hnull Hnn
        wp_auto
        -- `cum` extended with `A'`, then `applyc <- ap` (or `<-r.stopped`)
        imod cum_push γ.cum cums L' A' sent.length Hcums.1 Hcums.2 $$ Hauth with ⟨Hauth, #Hcn, #Hcn1⟩
        wp_apply_core chan.wp_select_blocking_nil
        iapply BigAndL.bigAndL_cons.2
        isplit
        · ileft
          simp only [chan.blockingClausePre]
          iexists toApply, inferInstance, inferInstance, inferInstance, inferInstance, apc,
            γ.ap.chanName, _
          isplitr
          · ipureintro; exact ⟨rfl, rfl⟩
          ihave #Hsp := Hapci
          iunfold isRNApplyc at Hsp
          ihave #Hapci' := Hsp
          iunfold isSspsc at Hapci'
          icases Hapci' with ⟨#Hapch, -⟩
          isplitr
          · iexact Hapch
          iapply sspsc_send_au γ.ap apc (rnApP E γ) _ sent _ _ $$ Hsp [$Hlc1 $Hlc2 $Hlc3]
            [$Hprod Hnrcv]
          · iunfold rnApP
            iright
            iunfold rnApSnap
            iexists L', A', l.snap
            simp only [Int.toNat_natCast]
            iframe Hcn Hcn1 HC Hc2M Hcert HsnLoc Hcal
            isplitr
            · ipureintro
              exact ⟨HLA, hlenA, Hb61, Hbb, Hbwa.imp_right (fun h => by rw [hlenA]; exact h),
                (by rw [hlenA]; exact Hbc0), Hrns, Hremote⟩
            isplitr
            · ihave %HceL : iprop(⌜ceL.length = ([] : List EntryModel).length⌝) $$ []
              · iunfold entriesAt at Hcea; icases Hcea with ⟨%H, -⟩; ipureintro; exact H
              have h0 : ceL = [] := List.eq_nil_of_length_eq_zero (by simpa using HceL)
              subst h0
              iexact Hce
            isplitl [Hnrcv]
            · iexists γnc
              iframe Hncb Hnrcv
            isplitr
            · iunfold rnAdvChan
              iexists γac
              iexact HacU
            iexact Hrtok
          inext
          iintro Hprod
          wp_auto
          -- `if islead { r.transport.Send(r.processMessages(rd.Messages)) }`
          -- (D21 stage M1) the messages' bundles go to the transport here, or stay for a follower's
          wp_join iprop(rh_ptr ↦ rh ∗ rd_ptr ↦ rd ∗ r_ptr ↦ r ∗ islead_ptr ↦ b' ∗ E.S ∗
              (⌜b' = true⌝ ∨ rnRawMsgs γ qms r'))
            with [rh rd r islead HS Hraw] as ⟨rh, rd, r, islead, HS, Hraw⟩
          -- the cases that reach the join with nothing sent close by framing (`ileft` once the
          -- bundles went to the transport)
          all_goals first | (iframe; done) | (iframe; ileft; itrivial) | skip
          · imod rnRawMsgs_leader E γ qms r' (Hb' (by first | assumption | simpa using Hif)) $$ Henv Hraw
              with Hmsok
            wp_apply wp_processMessages E γ r _ (qms.map QMsg.loc) $$ [$Hpkg $Hr $Hmsl $Hmsok]
              as %out ⟨%outL, Hout, Houtok⟩
            -- (`wp_apply HSend` here trips over an unknown free variable inside the join's case)
            wp_bind (App (Val #(methods ti.ty go!"Send" ti.v)) (Val #out))
            iapply HSend $$ [Hout Houtok HS]
            · iframe
            inext
            iintro HS
            (try wp_auto)
            wp_join_done
            all_goals first | (iframe; done) | (iframe; ileft; itrivial) | skip
          -- `if !raft.IsEmptySnap(raftSnap)`: not empty (its index past `0`)
          wp_apply wp_IsEmptySnapG c1 DFrac.discard (some l.snap) $$ [$Hrpkg] as %b0 ⟨%Hb0, -⟩
          · simp only [snapOpt]; iexact Hc1M
          simp only [Option.elim, hidx0] at Hb0
          subst Hb0
          wp_auto_lc 2
          -- `r.storage.SaveSnap(raftSnap)` (its metadata's pointers set: `ownSnapS`), `lg.Fatal` on an
          -- error
          ihave ⟨%pm1, %uf1, #HM1, #Hm1⟩ := srv_ownSnapS_metaC _ _ $$ Hc1
          ihave Hwo := rnWalTok_open γ r (1 : Qp).half $$ Hwt
          iunfold rnWalView at Hwv
          -- (R2d, Q14 (a)) the received snapshot's WAL record valid: its data `nil`
          -- (`srv_snapshotValid_record`, the server's registry)
          icases rnEnvOk_logInv E γ $$ Henv with ⟨%HEnR, #HRL⟩
          imod srv_snapshotValid_record E.γr.raft γ.node.cl (by rw [HEnR]) l.snap $$ [$HRL $HsvV]
            with #HsvW
          obtain ⟨HwSnap, HwSave, HSeq, HScl⟩ := HwSteps
          -- (R2b-1 stage 4; P5) the received snapshot's `SaveSnap` (`rnDurK_saveSnap.law`)
          -- (R3-35, S1) its `.snap.db` saved in the member's directory: the node API's `nodeSnapLocal` at the
          -- cluster's directories, the members' (`srvClusterOk`)
          ihave #Hss : □ (∀ γd, ⌜γ.node.snapLoc γ.id = some γd⌝ -∗ snapSaved γd l.snap.Metadata'.Index') $$ []
          · ihave #Hcok := HRL
            iunfold srvRaftLogInv at Hcok
            icases Hcok with ⟨-, #Hcok, -⟩
            iunfold srvClusterOk at Hcok
            icases Hcok with ⟨-, -, -, -, -, -, -, %Hsl'⟩
            imodintro
            iintro %γd %Hd
            iunfold snapSaved
            have hsl : γ.node.cl.snapLoc γ.id = some γd := by
              have h := Hsl'.1
              first | (rw [HEnR] at h; rw [h]; exact Hd) | (rw [← HEnR] at h; rw [h]; exact Hd)
            iapply (nodeSnapLocal_elem γ.node.cl γ.id γd hsl)
            iexact HsnLoc
          -- I-S. The file is saved. Let the live store record it before
          -- the WAL update. Its persistent receipt belongs to this generation.
          iapply wp_ncfupd _ _ rfl
          iintro HncS
          imod Hsd $$ %l.snap.Metadata'.Index' Hss Hlc1 HncS with ⟨HncS, #Hsdi⟩
          imod rnDurK_received γ.node γ.id γ.walK γ.wal.h _ $$ Hdur Hwv HncS Hlc2 Hentered with ⟨HncS, Hwv, %Hvpos⟩
          imodintro
          iframe HncS
          ihave HAU := rnDurK_saveSnap_law_holds γ.node γ.id γ.walK γ.wal.h _ l.snap.Metadata' true HwSnap
            (by have h := Hb61; have := uint_nat_eq l.snap.Metadata'.Index'; omega) Hvpos $$ Hdur Hwv HsvW Hsdi Hss Hbc
          ihave HAU := rnDurK_au_hist γ.node γ.id γ.walK γ.wal.h _ _ $$ Hdur HAU
          -- (wal-link L3, F2) the received snapshot's metadata canonical: its conf state the voters'
          -- (`srv_snapshotValid_F2`: not the zero one, its record below layer 1's bound)
          imod srv_snapshotValid_F2 E.γr.raft γ.node.cl (by rw [HEnR]) l.snap
            (by rw [HEnR]; word) $$ [$HRL $HsvV]
            with ⟨%HF2z, %HF2e⟩
          have HF2i : uint.nat l.snap.Metadata'.Index' < 2 ^ 64 - 1 := by
            have h := Hb61
            have := uint_nat_eq l.snap.Metadata'.Index'
            omega
          ihave #HSaveSnap := walSaveSnapCH_spec _ γ.wal.h γ.ss si rfl (1 : Qp).half _ _ _ _ true uf1 _ true HF2z
            HF2i (HF2e true) $$ Hsti
          wp_apply HSaveSnap $$ [$Hwo $Hrd $HM1 $Hm1 $HAU] as %err ⟨%Herr, Hwo, Hrd, -, %Hs0, ⟨-, Hwv, #HsLbS⟩, #HsyS, #Hwrec⟩
          subst Herr
          -- (W02 the mark) the snapshot's record: a synced prefix that writes
          ihave #HnzS : walSyncedNzK γ.walK.γs γ.wal.h $$ []
          · iunfold walSyncedNzK
            iexists Hs0 ++ [WalOpG.snap l.snap.Metadata' true]
            iframe HsLbS
            isplitr
            · iExactEq HsyS; simp
            · ipureintro; exact walNz_snoc_ne rfl
          ihave Hwt : rnWalTok γ r (1 : Qp).half $$ [Hwo]
          · iunfold rnWalTok; iexists _; iframe Hst Hwo
          wp_auto
          -- `r.storage.Save(rd.HardState, rd.Entries)`, `lg.Fatal` on an error
          ihave Hwo := rnWalTok_open γ r (1 : Qp).half $$ Hwt
          -- (wal-link L3) the entries as `Save` takes them: the records the view describes are in `Save`'s case
          imod rnDurK_viewOk γ.node γ.id γ.walK γ.wal.h _ $$ Hdur Hwv with ⟨Hwv, %HvOk⟩
          obtain ⟨σv, HσvOk⟩ := HvOk
          have HsOk := (HwSave.2.2 σv HσvOk).1
          ihave #Hesw := rnEntsSized_walSave _ es _ HsOk
            (fun e0 h0 => by
              have := Hfit e0.toM (by simp [h0])
              simpa [EntryModel.toM] using this) $$ Hesz
          -- (P5) the batch's *enter* record (`rnPendRec`), saved for the crash-aware invariant
          iunfold rnPendEnter at Hpend
          imod saved_prop_alloc (GF := GF) (rnPendRec γ.node γ.id γ.walK.x S S' γ.nl
              ⟨memStorIface γ.ms, srvLE γ.srv L', p, none, γ.key, S, ro⟩ (rnBusyStS γ A' es p' l S' r') qms
              (1 : Qp).half) DFrac.discard DFrac.valid_discard with ⟨%γb, #Hsp⟩
          ihave Hrec : rnPendRec γ.node γ.id γ.walK.x S S' γ.nl
              ⟨memStorIface γ.ms, srvLE γ.srv L', p, none, γ.key, S, ro⟩ (rnBusyStS γ A' es p' l S' r') qms
              (1 : Qp).half $$ [Hpend Hrun]
          · iunfold rnPendRec
            iframe Harm Hpend Hrun
            ipureintro; exact ⟨rfl, rfl⟩
          ihave #HcLS : isCommittedLogLb γ.node.cl (srvLE γ.srv A') $$ []
          · rw [HbA]; iexact HcL
          -- I-W. Bind both commit bounds to the physical hard state passed to Save.
          have HsaveCommit : uint.nat p.Commit' ≤ uint.nat (phsNext p hs.toM).Commit' ∧
              γ.node.cl.bootLen ≤ uint.nat (phsNext p hs.toM).Commit' := by
            rw [← Hp']; exact Hcm
          ihave HAU := rnDurK_save_law_holds γ.node γ.id γ.walK γ.wal.h _ _ _ _ γb γ.nl _ _ qms (1 : Qp).half
              HwSave HσvOk.2.2.2.2.1 (walSaveOk_idx HsOk Hfit) HScl HsaveCommit.1 HsaveCommit.2
              $$ Hdur Hwv HcLS Hdc Hsp Hrec [] Hbc
          · -- (#92 D22) the received snapshot's record synced by its `SaveSnap` (wal.go:1588)
            iintro %m0 %_
            iexact HnzS
          -- (v6 §2.2 step 2) over the history, through the owner's access law (`rnDurK_au_hist`)
          ihave HAU := rnDurK_au_hist γ.node γ.id γ.walK γ.wal.h _ _ $$ Hdur HAU
          -- (R2b-1 stage 4) the `Save` as the WAL contract's atomic update (`walSaveRn_spec`)
          ihave #HSave := walSaveRn_spec _ γ.wal.h γ.ss si rfl (1 : Qp).half _ _ _ _ _ _ $$ Hsti
          wp_apply HSave $$ [$Hwo $Hrd $HhsC $Hes $Hesw $HAU] as %err Hres
          icases Hres with (⟨%Herr, Hwo, Hrd, %Hs, ⟨#HhLbP, Hwv, -, #HhLb, %Hsv⟩, #HlenS, -⟩ |
            ⟨%Herr, -, -⟩)
          rotate_left
          · -- (fork fix 0009) a refused oversized batch: `lg.Fatal`
            rcases err with ei | _
            · wp_auto
              wp_apply wp_Error $$ [$Hzap] as %f -
              wp_apply wp_slice_literal
              try (isplitr; (ipureintro; rfl))
              try iintro %_ ⟨_, -⟩
              try wp_auto
              wp_bind (App (App (Val _) (Val _)) (Val _))
              iapply wp_Fatal lg $$ [$Hzap]
              · iexact Hlgnn
              inext
              iintro %v Hf
              iexfalso
              iexact Hf
            · exact absurd rfl Herr
          subst Herr
          ihave Hwt : rnWalTok γ r (1 : Qp).half $$ [Hwo]
          · iunfold rnWalTok; iexists _; iframe Hst Hwo
          wp_auto
          -- `if !raft.IsEmptyHardState(rd.HardState) { proposalsCommitted.Set(..) }`
          wp_apply wp_IsEmptyHardState rd.HardState' hs $$ [$Hrpkg $Hhs] as %ehs -
          wp_join at next with [rh rd r islead]
          · cases ehs
            · wp_auto
              wp_apply wp_GetCommit rd.HardState' hs $$ [$Hpbpkg $Hhs]
              wp_apply Hgpcs
              wp_join_done
            · wp_auto
              wp_join_done
          -- `if !raft.IsEmptySnap(raftSnap)`: `Sync`, notifyc's first send, `ApplySnapshot`
          wp_apply wp_IsEmptySnapG c1 DFrac.discard (some l.snap) $$ [$Hrpkg] as %b1 ⟨%Hb1, -⟩
          · simp only [snapOpt]; iexact Hc1M
          simp only [Option.elim, hidx0] at Hb1
          subst Hb1
          wp_auto
          -- `r.storage.Sync()`, `lg.Fatal` on an error
          ihave Hwo := rnWalTok_open γ r (1 : Qp).half $$ Hwt
          -- (P5) `Sync` makes the `Save`'s record durable (its length bound): the batch enters after it
          ihave #HSync := walSync_spec _ γ.wal.h γ.ss si rfl (1 : Qp).half (Hs.length + 1) $$ Hsti
          wp_apply HSync $$ [$Hwo $Hrd $HlenS] as %err ⟨Hwo, Hrd, #Hsynced⟩
          ihave Hwt : rnWalTok γ r (1 : Qp).half $$ [Hwo]
          · iunfold rnWalTok; iexists _; iframe Hst Hwo
          -- (D14, ledger 2026-12-12) the batch's hard state synced: the WAL's commit lower bound at the snapshot's
          -- index (its `Save`'s prefix read, whose commit covers the snapshot just applied: `WalSaveStep`'s `ViewOk`)
          obtain ⟨⟨σs, hσs⟩, hlastHs⟩ := Hsv
          have hge : uint.nat l.snap.Metadata'.Index' ≤ σs.commit := by
            have hV := (HwSave.2.2 σv HσvOk).2.2
            have hb : ¬ uint.nat l.snap.Metadata'.Index' < σv.b := by
              have h1 := HσvOk.1.2.2.2.2.2.1
              have h2 := HσvOk.2.2.2.2.2 l.snap.Metadata' rfl
              omega
            have hsn := hV.1.2.2.2.2.2.2.2.1 (SnapshotM.mk [] l.snap.Metadata')
              (by simp [walSave, recsOf, walSaveSnap, hb])
            have h3 := hsn.2
            have hhs : σs.hs = phsNext σv.hs hs.toM := by
              rw [walReadCut_hs (k := 0) (by rw [walReadCut_zero]; exact hσs), walLastHS_snoc_saveP, hlastHs,
                HσvOk.2.1]
            simp only [StorContents.commit, walSave, recsOf, walSaveSnap, hb, if_false] at h3 ⊢
            rw [hhs]; exact h3
          ihave #HcLb0 := Perennial.EtcdGrove.etcd_dist.Skel.walCommitLb_of_lb γ.wal.h
              (Hs ++ [WalOpG.save hs.toM (es.map EntryModel.toM)]) σs (by simp) hσs $$ [HhLbP Hsynced]
          · iframe HhLbP
            iExactEq Hsynced
            simp
          ihave #HcLb := Perennial.EtcdGrove.etcd_dist.Skel.walCommitLb_le γ.wal.h hge $$ HcLb0
          rcases err with ei | _
          · wp_auto
            wp_apply wp_Error $$ [$Hzap] as %f -
            wp_apply wp_slice_literal
            try (isplitr; (ipureintro; rfl))
            try iintro %_ ⟨_, -⟩
            try wp_auto
            -- (focused: `wp_apply` overflows the stack on the long continuation)
            wp_bind (App (App (Val _) (Val _)) (Val _))
            iapply wp_Fatal lg $$ [$Hzap]
            · iexact Hlgnn
            inext
            iintro %v Hf
            iexfalso
            iexact Hf
          wp_auto_lc 3
          -- (2026-11-03, R2b-3) *enter*, after the `Save`; (P5) after the `Sync`, the batch's record synced
          -- (`rnDurK_enter.law`: a snapshot batch need not be commit-only)
          iapply (wp_ncfupd _ _ (by rfl))
          unfold ncfupd
          iintro Hnc
          imod rnDurK_enter_law_holds γ.node γ.id γ.walK γ.wal.h _ _ γb Hs.length γ.nl _ _ qms (1 : Qp).half
              $$ Hdur Hnc Hlc1 Hlc2 Hwv Hsp [Hsynced] with ⟨Hnc, Hwv, Hbdrv, #Hsent, Hrun, #HhSy, #Hwlb⟩
          · ileft; iframe Hsynced HnzS
          -- (I-W; G5, ledger d772f26b3d) the keep's commit bound raised to the synced prefix's commit
          -- (`rnDurK_commitLb.law`), at least the snapshot's index
          imod rnDurK_commitLb_law_holds γ.node γ.id γ.walK γ.wal.h _ (Hs ++ [WalOpG.save hs.toM (es.map EntryModel.toM)])
              σs hσs $$ Hdur Hnc Hlc3 Hwv HhLb [Hsynced] with ⟨Hnc, Hwv, #HkLb0⟩
          · iExactEq Hsynced; simp
          ihave #HkLb := rnCommitLb_le γ.walK.γc hge $$ HkLb0
          ihave Hwv : rnWalView γ _ $$ [Hwv]
          · iunfold rnWalView; iexact Hwv
          imodintro
          iframe Hnc
          -- `notifyc <- struct{}{}`: the first send
          ihave #Hdur2 := Hdur
          iunfold rnDurInvK at Hdur2
          icases Hdur2 with ⟨%Hwloc, -⟩
          wp_apply wp_notify2_send1 γnc nc _ _ $$ [$Hncb $Hnsnd] as Hnsnd
          · iunfold rnSnapSent1
            ihave #Hnz : walHandedNz (GF := GF) γ.wal $$ []
            · iunfold walHandedNz
              iexists (srvLE γ.srv A')
              iframe Hwlb
              ipureintro
              intro he
              have he' := congrArg List.length he
              simp only [srvLE, RNNames.srv, List.length_map, List.length_nil] at he'
              have := uint_nat_eq l.snap.Metadata'.Index'
              omega
            iframe HcLb HkLb Hnz
            iexists Hs0.length, l.snap.Metadata'; iframe Hwrec; ipureintro; rfl
          (try wp_auto)
          -- `r.raftStorage.ApplySnapshot(raftSnap)`: at node `id`'s justifications
          ihave #Hinit := isInitialized_access $$ Hrpkg
          iunfold isInitialized at Hinit
          iNamed Hinit
          icases ErrSnapOOD with ⟨%eood, #Heood⟩
          iunfold srvAttachedMem at Hmsinv
          icases Hmsinv with ⟨%pin, #Hpinloc, -, #Hmsinv⟩
          ihave #HmsP : memStorInvP ms γ.γs (memStorJT γ.node.cl γ.key (srvStoredOrigin γ.node.cl E.γr.cursor pin γ.snap0)) $$ []
          · rw [Hmsγ]; iunfold memStorInvT at Hmsinv; iexact Hmsinv
          ihave #HmsP' := HmsP
          iunfold memStorInvP at HmsP'
          icases HmsP' with ⟨#Hlock, -, -⟩
          ihave Hlog : storLog (memStorIface γ.ms) k (DFrac.own 1) old $$ [Hlog]
          · iExactEq Hlog; rfl
          ihave Hend : storEnd (memStorIface γ.ms) (k + old.length) $$ [Hend]
          · iExactEq Hend; rfl
          ihave Hlog := memStorLog_to γ.ms γ.γs _ _ _ $$ Hreg Hlog
          ihave Hend := memStorEnd_to γ.ms γ.γs _ $$ Hreg Hend
          ihave #HBJ : (memStorJT γ.node.cl γ.key (srvStoredOrigin γ.node.cl E.γr.cursor pin γ.snap0)).B (uint.nat l.snap.Metadata'.Index') $$ []
          · simp only [memStorJT]
            iapply memStorJ_B_off γ.node.cl γ.key _ Hrns
            iExactEq Hgiven; rfl
          ihave #HsvJ : (memStorJT γ.node.cl γ.key (srvStoredOrigin γ.node.cl E.γr.cursor pin γ.snap0)).SV l.snap $$ []
          · simp only [memStorJT]
            iframe HsvV
            iunfold srvStoredOrigin
            iright; iright; iexists γ.nl; iframe Hpinloc Hinstalled
          ihave #HDLJ : (memStorJT γ.node.cl γ.key (srvStoredOrigin γ.node.cl E.γr.cursor pin γ.snap0)).DL (uint.nat l.snap.Metadata'.Index') $$ []
          · unfold memStorJT memStorJ; iExactEq HcLbS; rfl
          -- (2026-11-02, the lean merge) attached (mode `none`, durability stage I-5)
          wp_apply wp_ApplySnapshot.1 ms γ.γs (memStorJT γ.node.cl γ.key (srvStoredOrigin γ.node.cl E.γr.cursor pin γ.snap0)) none k old c1 DFrac.discard
              l.snap eood Hk (by word) $$ [$Hrpkg $Hlog $Hend $Hslb0 $Heood]
            as ⟨-, #HcpS, #Hdum, HendS, -⟩
          · rw [memStorAt_none]
            iframe HmsP HBJ HsvJ HDLJ
            unfold snapArg; iright; iexact Hc1
          (try wp_auto)
          -- `r.lg.Info(.., zap.Uint64("snapshot-index", raftSnap.Metadata.GetIndex()))`
          ihave #Hm1o : smOpt pm1 DFrac.discard l.snap.Metadata' $$ []
          · iunfold smOpt; iright
            have hh := metaRoC_smPts (GF := GF) pm1 (srvSnapMetaC l.snap.Metadata' true uf1)
              (by simp [srvSnapMetaC])
            rw [srvSnapMetaC_model] at hh
            iapply hh; iexact Hm1
          wp_apply wp_SMGetIndex pm1 DFrac.discard l.snap.Metadata' $$ [$Hpbpkg $Hm1o] as -
          wp_apply wp_Uint64 _ _ $$ [$Hzap] as %f1 -
          wp_apply wp_slice_literal
          isplitr
          · ipureintro; rfl
          iintro %fsl -
          wp_auto
          wp_apply wp_Info lg _ _ $$ [$Hzap]
          · iexact Hlgnn
          (try wp_auto)
          -- `r.raftStorage.Append(rd.Entries)`, after the snapshot's index
          ihave ⟨Hrange, Hkeep⟩ := srv_snapAppend_pre γ.γs (uint.nat l.snap.Metadata'.Index' + 1)
            (es.map EntryModel.toM) $$ HendS
          have h1 : ∀ (j : Nat) (e : EntryM), (es.map EntryModel.toM)[j]? = some e →
              uint.nat e.Index' = (uint.nat l.snap.Metadata'.Index' + 1) + j := by
            intro j e hj
            have := Hli j e hj
            simp only [snapId] at this
            word
          have h2 : uint.nat l.snap.Metadata'.Index' + 1 + (es.map EntryModel.toM).length ≤ 2 ^ 61 := by
            cases hes : es.map EntryModel.toM with
            | nil => simp only [List.length_nil, Nat.add_zero]; word
            | cons e0 rest =>
              have Hf := Hfit e0 (by rw [hes]; rfl)
              have He0 := h1 0 e0 (by rw [hes]; rfl)
              rw [hes] at Hf
              simp only [List.length_cons] at Hf ⊢
              word
          ihave #Hpts : entsPtsZ γ.γs.sz rd.Entries' DFrac.discard (es.map EntryModel.toM) $$ []
          · iapply entsPtsZ_true
            iapply rnEntsSized_entsROz rd.Entries' esL es $$ [$Hes $Hesz]
          wp_apply wp_MSAppend ms γ.γs (uint.nat l.snap.Metadata'.Index' + 1) []
              (es.map EntryModel.toM) rd.Entries' DFrac.discard h1 h2
            $$ [$Hrpkg $Hlock $Hrange $Hpts] as ⟨-, Hb⟩
          ihave ⟨Hb, HendB⟩ := srv_snapAppend_post γ.γs _ _ $$ [Hb Hkeep]
          · iframe Hb Hkeep
          -- `Advance`'s receipt (`snapReceipt`), the frozen state and `storDL` at the snapshot's index
          ihave HsnM := ownSnapS_M _ _ _ $$ Hsn
          ihave Hrcpt := rn_snapReceipt γ.ms γ.γs l (es.map EntryModel.toM) $$ Hreg HsnM HcpS Hdum
            Hb HendB
          ihave #HftA : srvFrozenTerms γ.γs (γ.pre.length + 1) A' $$ []
          · iapply srvFrozenTerms_snap γ.γs (γ.pre.length + 1) A' l.snap
              (by simp only [List.length_append] at hlenA; omega) Hlast
            iframe HcpS Hdum
          -- (I-N; member-start lead 13) the applied members' ids at the snapshot's log are the voters: the
          -- snapshot is past the boot log (`rnReadySnap_bootLen`)
          have hbs : γ.node.boot.length ≤ uint.nat l.snap.Metadata'.Index' := by word
          icases rnEnvOk_logInv E γ $$ Henv with ⟨-, #HRLi⟩
          ihave ⟨#HCl', -⟩ := HCback $$ %A' HC
          imod hMemIds E.γr.raft γ.k0 A' ⊤ (by simp) (by
              rw [HEn.1, HEn.2.1, hlenA]; exact Nat.le_trans hbs (Nat.le_max_right _ _))
            $$ [HRLi HCl'] with %Hids
          · iframe HRLi HCl'
          rw [HEn.1, HEn.2.1] at Hids
          ihave Hbusy : rnBusyS γ L' A' es p' l S' r' $$ [Hbdrv Hbcv]
          · iunfold rnBusyS; iframe Hbdrv Hbcv; ipureintro; exact ⟨HbA, HbPre, HbD, HbPos, Hb61, Hbwa, Hbc0, Hids⟩
          -- the confChange scan (`confChanged` only decides an extra `notifyc` send)
          ihave %Hcelen := ownSlice_len _ _ _ $$ Hce
          ihave #Hcea' := Hcea
          iunfold entriesAt at Hcea'
          icases Hcea' with ⟨%Hcl, #Hcef⟩
          -- (D43 M3) its result: whether the batch has a `ConfChange` entry (`ccIn`)
          wp_join iprop(∃ cc : Bool, confChanged_ptr ↦ cc ∗ ⌜cc = ccIn ([] : List EntryModel)⌝) at next
              with [i confChanged ent]
            as ⟨%cc, confChanged, %Hcc⟩
          · ihave IH : iprop(∃ (n : w64) (e : Loc),
                "i" ∷ i_ptr ↦ n ∗ "confChanged" ∷ confChanged_ptr ↦ false ∗ "ent" ∷ ent_ptr ↦ e ∗
                "%Hn" ∷ ⌜0 ≤ sint.Z n⌝ ∗
                "%Hnc" ∷ ⌜∀ (k : Nat) (m : EntryModel), k < sint.nat n → ([] : List EntryModel)[k]? = some m →
                  m.typ ≠ W32 1⌝) $$ [i confChanged ent]
            · iexists W64 0, _
              iframe
              ipureintro
              refine ⟨by decide, fun k m hk _ => absurd hk (by simp [sint.nat])⟩
            wp_for IH
            wp_if_destruct
            · have Hif : sint.Z n < sint.Z rd.CommittedEntries'.len := by
                first | exact Hif | simpa using Hif | (simp at Hif; exact Hif)
              rw [ite_eq_left ⟨Hn, Hif⟩]
              have hlt : sint.nat n < ceL.length := by word
              obtain ⟨e, He⟩ : ∃ e, ceL[sint.nat n]? = some e := ⟨_, List.getElem?_eq_getElem hlt⟩
              obtain ⟨m, Hm⟩ : ∃ m, ([] : List EntryModel)[sint.nat n]? = some m :=
                ⟨_, List.getElem?_eq_getElem (by rw [← Hcl]; exact hlt)⟩
              wp_apply wp_load_slice_index rd.CommittedEntries' (sint.Z n) ceL DFrac.discard e Hn $$ [] as -
              · iframe Hce
                ipureintro; exact He
              ihave #He' := Hcef $$ %(sint.nat n) %e %m %He %Hm
              wp_apply wp_GetType e m $$ [$Hpbpkg $He']
              wp_if_destruct
              · -- a conf change: `confChanged = true; break`
                wp_for_post
                isplitr
                · itrivial
                iexists true
                iframe
                ipureintro
                symm
                unfold ccIn
                refine List.any_eq_true.2 ⟨m, List.mem_of_getElem? Hm, ?_⟩
                simp only [decide_eq_true_eq]
                first | exact Hif | (simp at Hif; exact Hif) | word
              · wp_for_post
                iframe
                iexists _, e
                iframe
                ipureintro
                refine ⟨by word, fun k m' hk hm' => ?_⟩
                have hn1 : sint.nat (n + W64 1) = sint.nat n + 1 := by
                  show (sint.Z (n + W64 1)).toNat = (sint.Z n).toNat + 1
                  have : sint.Z (n + W64 1) = sint.Z n + 1 := by word
                  rw [this]; omega
                rw [hn1] at hk
                rcases Nat.lt_or_ge k (sint.nat n) with hk' | hk'
                · exact Hnc k m' hk' hm'
                · have hkn : k = sint.nat n := by omega
                  subst hkn
                  rw [Hm] at hm'
                  cases hm'
                  intro hty
                  apply Hif
                  first | exact hty | (simp; exact hty) | (rw [hty]; rfl) | word
            · isplitr
              · itrivial
              iexists false
              iframe
              ipureintro
              symm
              unfold ccIn
              refine List.any_eq_false.2 fun m hm => ?_
              obtain ⟨k, hk⟩ := List.getElem?_of_mem hm
              have hkl : k < ([] : List EntryModel).length := (List.getElem?_eq_some_iff.1 hk).1
              have hge : ([] : List EntryModel).length ≤ sint.nat n := by
                have : ¬ (sint.Z n < sint.Z rd.CommittedEntries'.len) := by
                  first | exact Hif | (intro h; exact Hif ⟨Hn, h⟩) | word
                rw [← Hcl]; word
              simpa using Hnc k m (by omega) hk
          -- `if !islead { .. } else { .. }`: notifyc's second send (no conf change: a snapshot
          -- `Ready` has no committed entries)
          cases b'
          · -- a follower: `msgs := r.processMessages(rd.Messages)`, `notifyc <- `,
            -- `r.transport.Send(msgs)`
            wp_auto
            icases Hraw with (%Hlead | Hraw)
            · cases Hlead
            imod rnRawMsgs_sent E γ qms r' $$ Henv Hraw Hsent with Hmsok
            wp_apply wp_processMessages E γ r _ (qms.map QMsg.loc) $$ [$Hpkg $Hr $Hmsl $Hmsok] as %out
              ⟨%outL, Hout, Houtok⟩
            wp_apply wp_notify2_send2 γnc nc _ _ $$ [$Hncb $Hnsnd] as Hnsnd
            cases cc
            · wp_auto
              wp_bind (App (Val #(methods ti.ty go!"Send" ti.v)) (Val #out))
              iapply HSend $$ [Hout Houtok HS]
              · iframe
              inext
              iintro HS
              (try wp_auto)
              rw [method_unfold (t := go.GoType.PointerType raftNode.ty) (m := go!"Advance")]
              wp_auto
              rw [method_unfold (t := go.GoType.PointerType raftNodeConfig.ty) (m := go!"Advance")]
              wp_auto
              -- `r.Advance()`: the snapshot clause, the driver at `A'`
              ihave HAdvS' := HAdvS $$ %L' %A' %es %p' %l
              wp_apply HAdvS' $$ [$Hbusy $Hrcpt $Hcert $Hrun] as ⟨Hdrv, Hrun, #Hfl⟩
              ihave ⟨Hdrv, #HcA⟩ := rn_storDL γ A' p' _ _ $$ Hdrv
              -- `close(raftAdvancedC)`, with the applied index and the frozen dummy entry
              -- (R2b-1 stage 5) the snapshot's log handed at the `Save`
              ihave #Hwh : rnWalHanded γ (γ.pre ++ A').length $$ []
              · iapply rnWalHanded_intro γ A' $$ Hwlb [] HhSy; rw [HbA]; iexact HcL
              wp_apply wp_stop_chan_close ac γac _ $$ [$Hacp] as -
              · -- (persistent: `nodeCommitLb` from `rn_storDL`, the frozen dummy from
                -- `ApplySnapshot`'s)
                imodintro
                iframe Hfl Hwh
                isplitr
                · iexact HcA
                rw [hlenA]; iapply srv_snap_frozen γ.γs _ l.snap; iframe HcpS Hdum
              (try wp_auto)
              wp_for_post
              iframe
              iexists A', false, rt', p', next
              iframe Hnext
              iframe
              isplitr
              · ipureintro; exact Hrt'
              iunfold rnLoopTokP
              iexists _, cums ++ [A'], _, _
              iframe
              isplitr
              · ipureintro; first | exact Hb' | exact Hb' rfl | (intro h; cases h)
              isplitr
              · ipureintro
                simp only [List.length_append, List.length_singleton, List.getLast?_append, List.getLast?_singleton]
                constructor
                · omega
                · rfl
              isplitr
              · ipureintro; exact ⟨E.γr.raft.ai0, HEai, HidxN⟩
              isplitr
              · iexact HftA
              -- (S1) the loop's fact at the new hard state, and the snapshot's log committed
              isplitr
              · ipureintro; omega
              rw [HbA]; iexact HcL
            · exfalso; simp [ccIn] at Hcc
          · -- the leader: `notifyc <- struct{}{}`
            wp_auto
            wp_apply wp_notify2_send2 γnc nc _ _ $$ [$Hncb $Hnsnd] as Hnsnd
            cases cc
            · wp_auto
              rw [method_unfold (t := go.GoType.PointerType raftNode.ty) (m := go!"Advance")]
              wp_auto
              rw [method_unfold (t := go.GoType.PointerType raftNodeConfig.ty) (m := go!"Advance")]
              wp_auto
              -- `r.Advance()`: the snapshot clause, the driver at `A'`
              ihave HAdvS' := HAdvS $$ %L' %A' %es %p' %l
              wp_apply HAdvS' $$ [$Hbusy $Hrcpt $Hcert $Hrun] as ⟨Hdrv, Hrun, #Hfl⟩
              ihave ⟨Hdrv, #HcA⟩ := rn_storDL γ A' p' _ _ $$ Hdrv
              -- `close(raftAdvancedC)`, with the applied index and the frozen dummy entry
              -- (R2b-1 stage 5) the snapshot's log handed at the `Save`
              ihave #Hwh : rnWalHanded γ (γ.pre ++ A').length $$ []
              · iapply rnWalHanded_intro γ A' $$ Hwlb [] HhSy; rw [HbA]; iexact HcL
              wp_apply wp_stop_chan_close ac γac _ $$ [$Hacp] as -
              · -- (persistent: `nodeCommitLb` from `rn_storDL`, the frozen dummy from
                -- `ApplySnapshot`'s)
                imodintro
                iframe Hfl Hwh
                isplitr
                · iexact HcA
                rw [hlenA]; iapply srv_snap_frozen γ.γs _ l.snap; iframe HcpS Hdum
              (try wp_auto)
              wp_for_post
              iframe
              iexists A', true, rt', p', next
              iframe Hnext
              iframe
              isplitr
              · ipureintro; exact Hrt'
              iunfold rnLoopTokP
              iexists _, cums ++ [A'], _, _
              iframe
              isplitr
              · ipureintro; first | exact Hb' | exact Hb' rfl | (intro h; cases h)
              isplitr
              · ipureintro
                simp only [List.length_append, List.length_singleton, List.getLast?_append, List.getLast?_singleton]
                constructor
                · omega
                · rfl
              isplitr
              · ipureintro; exact ⟨E.γr.raft.ai0, HEai, HidxN⟩
              isplitr
              · iexact HftA
              -- (S1) the loop's fact at the new hard state, and the snapshot's log committed
              isplitr
              · ipureintro; omega
              rw [HbA]; iexact HcL
            · exfalso; simp [ccIn] at Hcc
        iapply BigAndL.bigAndL_cons.2
        isplit
        · ileft
          simp only [chan.blockingClausePre]
          iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, stc, γst
          isplitr
          · ipureintro; rfl
          isplitr
          · iapply is_bag_is_chan $$ Hstb
          iapply bag_recv_au γst stc _ _ $$ [$HlcA $HlcB] Hstb
          inext
          iintro %u ⟨HST, Hrun2, Hwo2, Hwap⟩
          wp_auto
          wp_for_post
          ihave Hrun := rnRun_join γ.nl γ.node.cl srvClusterN $$ [$Hrun $Hrun2]
          ihave Hwt := rnWalTok_join γ r _ $$ [$Hst $Hwt $Hwo2]
          wp_apply wp_onStop E γ r $$ [$Hpkg $Hr $Hdone $HST $Hrun $Hwt Hwl Hwap Hwv Hpend Hprod]
          · icases Hwap with ⟨Hwap, Hws⟩
            iframe Hws Hwap Hwl
            iexists S, p, L', sent
            iframe Hwv Hprod Hcn HcL0
            ipureintro; exact Ha0p
          itrivial
        iapply BigAndL.bigAndL_nil.2
        itrivial
      -- (D43 M3) the driver's view after `L'`, apart
      iunfold rnBusyP at Hbusy
      icases Hbusy with ⟨Hpend, Hcv⟩
      iunfold rnReadyData at Hdata
      icases Hdata with ⟨%ceL, %esL, %msL, %hs, #Hce, #Hcea, #HC, #Hes, #Hesa, #Hesz, Happ, #Hms, %HmsL, Hraw,
        ⟨%ss, #Hss, %Hr', #Hself⟩, #Hhs, #HhsC, %Hp', ⟨%rsL, #Hrs, #Hrsok⟩, %Hentries, %Hsnapnil, #Hdc, #Hcfz, %HwStep2⟩
      subst HmsL
      wp_auto
      -- the `SoftState`: the leader, the gauges, the ready handler
      -- (2026-11-03, R2b-3) `islead` true only at the role after the `Ready` leader
      ihave %Hssc : ⌜ss = none ↔ rd.SoftState' = null⌝ $$ []
      · cases ss with
        | none => iunfold softStateIs at Hss; icases Hss with %H; ipureintro; simp [H]
        | some x =>
          iunfold softStateIs at Hss; icases Hss with ⟨%H, -⟩; ipureintro; simp [H]
      wp_join iprop(∃ b' : Bool, islead_ptr ↦ b' ∗ rd_ptr ↦ rd ∗ rh_ptr ↦ rh ∗ r_ptr ↦ r ∗
          ⌜b' = true → r' = StateLeader⌝)
        at next with [islead rd rh r] as ⟨%b', islead, rd, rh, r, %Hb'⟩
      · wp_if_destruct
        · -- nil
          isplitr
          · itrivial
          iexists _; iframe islead rd rh r
          ipureintro
          have hs0 : ss = none := Hssc.2 (by first | exact Hif | simpa using Hif)
          subst hs0
          simp only [roleAfter, Option.map_none, Option.getD_none] at Hr'
          rw [Hr']; exact Hld
        · obtain ⟨⟨lead, rs⟩, hss⟩ : ∃ x, ss = some x :=
            Option.ne_none_iff_exists'.1 (fun h => Hif (Hssc.1 h))
          subst hss
          iunfold softStateIs at Hss
          icases Hss with ⟨-, #Hlead, #Hrs⟩
          try simp only [None']
          wp_auto
          -- `newLeader`
          wp_join (Q := fun v => iprop(∃ nl : Bool, ⌜v = #nl⌝ ∗ rh_ptr ↦ rh ∗ rd_ptr ↦ rd))
            with [rh rd]
          · iexists false
            iframe
            ipureintro; rfl
          · wp_apply Hglt as %gv -
            iexists _
            iframe
            ipureintro; rfl
          iintro ⟨%nl, %Hv, rh, rd⟩
          subst Hv
          wp_auto
          -- `leaderChanges.Inc()`
          wp_join with [rh rd]
          · wp_apply HlcInc
            wp_join_done
          -- `hasLeader.Set(0 or 1)`
          wp_join with [rh rd]
          · wp_apply Hghls
            wp_join_done
          · wp_apply Hghls
            wp_join_done
          wp_apply Hult
          · unfold leadSeen
            iintro !> %hself
            rw [HEn.1]
            iapply Hself
            ipureintro
            exact ⟨hbootL, rs, by rw [hself.1]⟩
          -- `isLeader.Set(1 or 0)`
          wp_join with [rh rd]
          · wp_apply Hgils
            wp_join_done
          · wp_apply Hgils
            wp_join_done
          wp_apply Hulst
          wp_apply HtdReset
          isplitr
          · itrivial
          iexists _
          iframe islead rd rh r
          ipureintro
          intro hb
          simp only [roleAfter, Option.map_some, Option.getD_some] at Hr'
          rw [Hr']
          first | (simp at hb; exact hb) | simpa [StateLeader] using hb
      irename Hlc3 => HlcA
      irename Hlc4 => HlcB
      -- the read states: the last one to `readStateC` (or a timeout, or `<-r.stopped`: return)
      ihave %Hrsl := ownSlice_len _ _ _ $$ Hrs
      ihave #Hrsci' := Hrsci
      iunfold isRNReadStateC at Hrsci'
      iunfold isReadStateC at Hrsci'
      icases Hrsci' with ⟨%γrs, #Hrsb⟩
      wp_join (Q := fun v => iprop((⌜v = executeVal⌝ ∗ rd_ptr ↦ rd ∗ r_ptr ↦ r) ∨
          (⌜v = returnVal #()⌝ ∗ E.ST ∗ nodeRunning γ.nl γ.node.cl srvClusterN (1 : Qp).half ∗
            storage.walOpen γ.wal.h (1 : Qp).half ∗ (token γ.wal.app ∗ rnStopTok E.keep γ.wal.stop))))
        with [rd r]
      · -- no read states
        ileft
        iframe
        try (ipureintro; rfl)
      · -- `len(rd.ReadStates) != 0`: send the last one (or time out, or return on `r.stopped`)
        have hlen : 0 < rsL.length := by
          have h1 := Hrsl.1
          have hne : rd.ReadStates'.len ≠ W64 0 := by
            intro h; apply Hif; rw [h]
          have h3 : sint.Z rd.ReadStates'.len ≠ 0 := by
            intro h; apply hne; word
          have h2 := Hrsl.2
          have h4 : sint.nat rd.ReadStates'.len = (sint.Z rd.ReadStates'.len).toNat := rfl
          omega
        obtain ⟨rs, Hrs_lookup⟩ : ∃ rs, rsL[rsL.length - 1]? = some rs :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        have hpos : 0 < sint.Z rd.ReadStates'.len := by
          have h4 : sint.nat rd.ReadStates'.len = (sint.Z rd.ReadStates'.len).toNat := rfl
          have h2 := Hrsl.2
          have h1 := Hrsl.1
          omega
        have hz : sint.Z (rd.ReadStates'.len - W64 1) = sint.Z rd.ReadStates'.len - 1 := by word
        rw [if_pos ⟨by omega, by omega⟩]
        wp_apply wp_load_slice_index rd.ReadStates' (sint.Z (rd.ReadStates'.len - W64 1)) rsL
          DFrac.discard rs (by omega) $$ [] as -
        · iframe Hrs
          ipureintro
          rw [← Hrs_lookup]
          congr 1
          have h4 : sint.nat rd.ReadStates'.len = (sint.Z rd.ReadStates'.len).toNat := rfl
          have h1 := Hrsl.1
          omega
        wp_apply (lc := 2) (time.After.spec_pkgInit time.wp_After _) as %ach %γa #Ha
        ihave #Hrsk := (BigSepL.bigSepL_lookup (Φ := fun _ rs => srvReadStateOk (GF := GF) E.γr.raft E.RQ rs)
          Hrs_lookup) $$ Hrsok
        wp_apply_core chan.wp_select_blocking
        -- `r.readStateC <- rs`
        iapply BigAndL.bigAndL_cons.2
        isplit
        · simp only [chan.blockingClausePre]
          iexists ReadState, inferInstance, inferInstance, inferInstance, inferInstance, rsc, γrs, rs
          isplitr
          · ipureintro; exact ⟨rfl, rfl⟩
          isplitr
          · iapply is_bag_is_chan $$ Hrsb
          iapply bag_send_au γrs rsc _ rs _ $$ [$Hlc1 $Hlc2] Hrsb Hrsk
          inext
          try wp_auto
          ileft
          iframe
          try (ipureintro; rfl)
        -- `<-time.After(internalTimeout)`: a warning
        iapply BigAndL.bigAndL_cons.2
        isplit
        · simp only [chan.blockingClausePre]
          iexists time.Time, inferInstance, inferInstance, inferInstance, inferInstance, ach, γa
          isplitr
          · ipureintro; rfl
          isplitr
          · iapply is_bag_is_chan $$ Ha
          iapply bag_recv_au γa ach _ _ $$ [$Hlc1 $Hlc2] Ha
          inext
          iintro %t -
          wp_auto
          wp_apply wp_Duration _ _ $$ [$Hzap] as %f1 -
          wp_apply wp_slice_literal
          isplitr
          · ipureintro; rfl
          iintro %fsl -
          wp_auto
          wp_apply wp_Warn lg _ _ $$ [$Hzap]
          · iexact Hlgnn
          try wp_auto
          ileft
          iframe
          try (ipureintro; rfl)
        -- `<-r.stopped`: return
        iapply BigAndL.bigAndL_cons.2
        isplit
        · simp only [chan.blockingClausePre]
          iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, stc, γst
          isplitr
          · ipureintro; rfl
          isplitr
          · iapply is_bag_is_chan $$ Hstb
          iapply bag_recv_au γst stc _ _ $$ [$Hlc1 $Hlc2] Hstb
          inext
          iintro %u ⟨HST, Hrun2, Hwo2, Hwap⟩
          try wp_auto
          iright
          iframe HST Hrun2 Hwo2 Hwap
          ipureintro; rfl
        iapply BigAndL.bigAndL_nil.2
        itrivial
      iintro (⟨%Hv, rd, r⟩ | ⟨%Hv, HST, Hrun2, Hwo2, Hwap⟩)
      rotate_left
      · -- returned (`<-r.stopped`): the deferred `onStop`, with the running token's two halves
        subst Hv
        wp_auto
        wp_for_post
        ihave Hrun := rnRun_join γ.nl γ.node.cl srvClusterN $$ [$Hrun $Hrun2]
        ihave Hwt := rnWalTok_join γ r _ $$ [$Hst $Hwt $Hwo2]
        wp_apply wp_onStop E γ r $$ [$Hpkg $Hr $Hdone $HST $Hrun $Hwt Hwl Hwap Hwv Hpend Hprod Hauth]
        · icases Hwap with ⟨Hwap, Hws⟩
          iframe Hws Hwap Hwl
          ihave #Hidx := cum_idx_last γ.cum cums L' sent.length Hcums.1 Hcums.2 $$ Hauth
          iexists S, p, L', sent
          iframe Hwv Hprod Hidx HcL0
          ipureintro; exact Ha0p
        itrivial
      subst Hv
      wp_auto_lc 3
      -- (D22a) `if !raft.IsEmptyHardState(rd.HardState) { raftTerm = rd.HardState.GetTerm() }`
      wp_apply wp_IsEmptyHardState rd.HardState' hs $$ [$Hrpkg $Hhs] as %ehs0 %Hehs0
      -- (D22l) the term recorded is `0` or `prevHardSt`'s after the `Ready` (`p'`)
      wp_join iprop(∃ rt' : w64, raftTerm_ptr ↦ rt' ∗ rd_ptr ↦ rd ∗
          ⌜rt' = p'.Term' ∨ (uint.Z rt' = 0 ∧ p'.Term' = γ.t0)⌝) at next
        with [raftTerm rd] as ⟨%rt', raftTerm, rd, %Hrt'⟩
      · cases ehs0
        · -- a non-empty hard state: `prevHardSt`'s now, its term recorded
          have Hne : hs ≠ HardStateModel.empty := fun h => absurd (Hehs0.2 h) (by decide)
          wp_auto
          wp_apply wp_GetTerm rd.HardState' hs $$ [$Hpbpkg $Hhs]
          (try wp_auto)
          isplitr
          · itrivial
          iexists _
          iframe
          ipureintro; left
          rw [Hp', phsNext_toM_ne p hs Hne]; rfl
        · (try wp_auto)
          isplitr
          · itrivial
          iexists _
          iframe
          ipureintro
          rw [Hp', phsNext_toM_empty p hs (Hehs0.1 rfl)]; exact Hrt
      -- (D22 S-b, D22l) the batch's raft term, with the witness bounding the batch
      -- (`nodeDriver_hardStateCommitted`, on the busy driver at `p'`)
      ihave #Hrtok := rnRtOk_of_hsC γ rt' (L' ++ ce) p' Hrt' $$ Hhsc []
      · ileft; ipureintro; have := uint_nat_eq p'.Commit'; omega
      -- `notifyc` (D43 M3: the two-send idiom, depositing the view after the batch if it goes
      -- along, `rnApR`), `raftAdvancedC`
      wp_apply chan.wp_make2 (V := Unit) $$ [] as %nc %γnc0 ⟨#Hncch, %Hncap, Hncown⟩
      · ipureintro; decide
      imod start_notify (rnApR γ L' ce) nc γnc0 (by rw [Hncap]; rfl) $$ Hncch Hncown with
        ⟨%γnc, %Hγnc, #Hncb, Hnsnd, Hnrcv⟩
      -- (D43 M3) the view: with the batch if `rnHands` (with the committed log handed out), else
      -- kept
      iunfold rnCfgAt at Hcv
      ihave Hgive : iprop(rnApGive γ L' ce ∗ (if rnHands γ ce then iprop(True) else rnCfgAt γ L'))
        $$ [Hcv]
      · unfold rnApGive
        split
        · iframe Hcv Hdlb
        · iunfold rnCfgAt; iframe Hcv
      icases Hgive with ⟨Hgive, Hkeep⟩
      wp_apply chan.wp_make2 (V := Unit) $$ [] as %ac %γac ⟨#Hacch, -, Hacown⟩
      · ipureintro; decide
      -- (D19i part 1) `raftAdvancedC`: a broadcast channel, closed after `Advance`
      -- its close carries the storage's floor past the batch (`node.Advance`'s)
      imod alloc_stop_chan (E := ⊤) iprop(nodeAppliedLb γ.node.cl γ.key (γ.pre ++ L' ++ ce).length ∗ nodeCommitLb γ.node.cl γ.key (γ.pre ++ L' ++ ce).length ∗
          srvFrozenRange γ.γs ((γ.pre ++ L').length + 1) ((γ.pre ++ L' ++ ce).length + 1) ∗
          srvFrozenTerms γ.γs (γ.pre.length + 1) (L' ++ ce) ∗
          rnWalHanded γ (γ.pre ++ L' ++ ce).length) γac ac
        $$ Hacch Hacown with Hacp
      icases ownStopChan_pending_unknown _ _ _ $$ Hacp with ⟨Hacp, #HacU⟩
      -- `proto.Clone(rd.Snapshot)` of the nil snapshot, twice
      rw [Hsnapnil]
      ihave #Hppkg : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
      · iPkgInit
      wp_apply wp_CloneS.2.1 $$ [$Hppkg]
      wp_apply wp_IsEmptySnap $$ [$Hrpkg]
      (try wp_auto)
      rw [method_unfold (t := go.GoType.PointerType replayTerms.ty) (m := go!"appendEntries")]
      (try wp_auto)
      wp_apply rnReplayState.appendEntries γ view rd.Entries' _ esL es Hentries.1
          (fun e he _ => Nat.lt_of_le_of_lt Ha0p (Hentries.2 e he)) wp_EntryIndex wp_EntryTerm
          $$ [$Hpkg $Hhistory $Hes $Hesa] as %updated #Hupdated
      (try wp_auto)
      ihave #Hces := Hcea
      iunfold entriesAt at Hces
      icases Hces with ⟨%hcel, #Hcent⟩
      ihave %hlen := ownSlice_len rd.CommittedEntries' _ ceL $$ Hce
      wp_join iprop(∃ next : GoSlice, terms_ptr ↦ next ∗ committedEntries_ptr ↦ rd.CommittedEntries' ∗ rnReplayState γ next (rnLogOf γ (L' ++ ce)).length)
        at next with [terms committedEntries] as ⟨%next, terms, committedEntries, #Hnext⟩
      · by_cases hc : 0 < ceL.length
        · have hcmp : sint.Z (W64 0) < sint.Z rd.CommittedEntries'.len := by word
          simp only [hcmp, _root_.decide_true, ↓reduceIte]
          (try wp_auto)
          list_elem ceL (ceL.length - 1) as ent
          obtain ⟨m, hm⟩ : ∃ m, ce[ceL.length - 1]? = some m :=
            ⟨_, List.getElem?_eq_getElem (by omega)⟩
          have hbounds : 0 ≤ sint.Z (rd.CommittedEntries'.len - W64 1) ∧
              sint.Z (rd.CommittedEntries'.len - W64 1) < sint.Z rd.CommittedEntries'.len := by constructor <;> word
          simp only [hbounds, ↓reduceIte]
          (try wp_auto)
          wp_apply wp_load_slice_index rd.CommittedEntries' (sint.Z (rd.CommittedEntries'.len - W64 1))
            ceL DFrac.discard ent (by word) $$ [] as -
          · iframe Hce; ipureintro
            have he : (sint.Z (rd.CommittedEntries'.len - W64 1)).toNat = ceL.length - 1 := by word
            rw [he]; exact Hent_lookup
          ihave #He := Hcent $$ %(ceL.length - 1) %ent %m %Hent_lookup %hm
          wp_apply wp_entryAt_GetIndex wp_EntryIndex ent m $$ [$Hpbpkg $He]
          have hget : (L' ++ ce)[L'.length + (ceL.length - 1)]? = some m := by
            rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hm
          have hi := (HidxN _ m hget).1
          have heq : uint.nat m.index = (rnLogOf γ (L' ++ ce)).length := by
            simp only [rnLogOf, List.length_map, List.length_append]; word
          have hle : (rnLogOf γ L').length ≤ uint.nat m.index := by simp [heq, rnLogOf]
          (try wp_auto)
          rw [method_unfold (t := go.GoType.PointerType replayTerms.ty) (m := go!"after")]
          (try wp_auto)
          wp_apply rnReplayState.after γ updated _ m.index hle wp_after $$ [$Hpkg $Hupdated] as %next #Hm
          (try wp_auto)
          isplitr; · itrivial
          iexists next; iframe terms committedEntries
          rw [← heq]; iexact Hm
        · have hcmp : ¬ sint.Z (W64 0) < sint.Z rd.CommittedEntries'.len := by word
          simp only [hcmp, decide_false, ↓reduceIte]
          (try wp_auto)
          isplitr; · itrivial
          iexists updated; iframe terms committedEntries
          have hempty : ce = [] := List.eq_nil_of_length_eq_zero (by omega)
          rw [hempty, List.append_nil]; iexact Hupdated
      (try wp_auto)
      rw [Hsnapnil]
      wp_apply wp_CloneS.2.1 $$ [$Hppkg]
      irename notifyc => Hncl
      irename raftAdvancedC => Hacl
      irename raftTerm => Hrtl
      ipersist ap
      ihave #Hapf := ap
      iStructNamed Hapf
      -- (`wp_bind` then `iapply`: `wp_apply` fails silently here, framing the generic `R`)
      -- the batch's committed log and indices, from `E.C` (`rnEnvOk`)
      ihave #Henv' := Henv
      iunfold rnEnvOk at Henv'
      icases Henv' with ⟨-, %Hnm, -, -, -, -, #HCback, -⟩
      ihave #HCl := HCback $$ %(L' ++ ce) HC
      icases HCl with ⟨#HLb, %HidxOk⟩
      wp_bind (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.updateCommittedIndex))
        (Val #ap_ptr)) (Val #rh))
      iapply (wp_updateCommittedIndex ap_ptr rh rd.CommittedEntries' ceL L' ce R E.γr null
        (zero_val SnapshotM)) $$ [HR]
      · iframe HR; iframe #
        isplitr
        · ipureintro; exact HidxOk
        ileft; ipureintro; rfl
      inext
      iintro ⟨HR, #Hclast, -⟩
      wp_auto
      -- `cum` extended with the batch, then `applyc <- ap` (or `<-r.stopped`)
      imod cum_extend γ.cum cums L' ce sent.length Hcums.1 Hcums.2 $$ Hauth with ⟨Hauth, #Hcn, #Hcn1⟩
      wp_apply_core chan.wp_select_blocking_nil
      iapply BigAndL.bigAndL_cons.2
      isplit
      · ileft
        simp only [chan.blockingClausePre]
        iexists toApply, inferInstance, inferInstance, inferInstance, inferInstance, apc,
          γ.ap.chanName, _
        isplitr
        · ipureintro; exact ⟨rfl, rfl⟩
        ihave #Hsp := Hapci
        iunfold isRNApplyc at Hsp
        ihave #Hapci' := Hsp
        iunfold isSspsc at Hapci'
        icases Hapci' with ⟨#Hapch, -⟩
        isplitr
        · iexact Hapch
        iapply sspsc_send_au γ.ap apc (rnApP E γ) _ sent _ _ $$ Hsp [$Hlc1 $Hlc2 $Hlc3]
          [$Hprod Hnrcv Hgive]
        · iunfold rnApP
          ileft
          iunfold rnApN
          iexists L', ce, ceL
          simp only [Int.toNat_natCast]
          iframe Hcn Hcn1 Hce Hcea HC
          isplitr
          · ipureintro; trivial
          isplitl [Hnrcv]
          · iexists γnc
            iframe Hncb Hnrcv
          isplitl [Hgive]
          · iexact Hgive
          isplitr
          · iunfold rnAdvChan
            iexists γac
            iexact HacU
          isplitr
          · iexact Hclast
          iframe Hrtok
          iapply rnReplayState.job γ next rt' _ $$ Hnext
        inext
        iintro Hprod
        wp_auto
        -- `if islead { r.transport.Send(r.processMessages(rd.Messages)) }`
        -- (D21 stage M1) the messages' bundles go to the transport here, or stay for a follower's
        wp_join iprop(rh_ptr ↦ rh ∗ rd_ptr ↦ rd ∗ r_ptr ↦ r ∗ islead_ptr ↦ b' ∗ E.S ∗
            (⌜b' = true⌝ ∨ rnRawMsgs γ qms r'))
          with [rh rd r islead HS Hraw] as ⟨rh, rd, r, islead, HS, Hraw⟩
        -- the cases that reach the join with nothing sent close by framing (`ileft` once the
        -- bundles went to the transport)
        all_goals first | (iframe; done) | (iframe; ileft; itrivial) | skip
        · imod rnRawMsgs_leader E γ qms r' (Hb' (by first | assumption | simpa using Hif)) $$ Henv Hraw
            with Hmsok
          wp_apply wp_processMessages E γ r _ (qms.map QMsg.loc) $$ [$Hpkg $Hr $Hms $Hmsok]
            as %out ⟨%outL, Hout, Houtok⟩
          -- (`wp_apply HSend` here trips over an unknown free variable inside the join's case)
          wp_bind (App (Val #(methods ti.ty go!"Send" ti.v)) (Val #out))
          iapply HSend $$ [Hout Houtok HS]
          · iframe
          inext
          iintro HS
          (try wp_auto)
          wp_join_done
          all_goals first | (iframe; done) | (iframe; ileft; itrivial) | skip
        -- `if !raft.IsEmptySnap(raftSnap)`: the snapshot is nil
        wp_apply wp_IsEmptySnap $$ [$Hrpkg]
        -- `r.storage.Save(rd.HardState, rd.Entries)`, `lg.Fatal` on an error
        ihave Hwo := rnWalTok_open γ r (1 : Qp).half $$ Hwt
        iunfold rnWalView at Hwv
        -- (wal-link L3) the entries as `Save` takes them: the records the view describes are in `Save`'s case,
        -- the batch's bound `rnAppendRight`'s; (P5) the crash-aware invariant's view (`rnDurK_viewOk`)
        imod rnDurK_viewOk γ.node γ.id γ.walK γ.wal.h _ $$ Hdur Hwv with ⟨Hwv, %HvOk⟩
        obtain ⟨σv, HσvOk⟩ := HvOk
        obtain ⟨HwStep, HSeq, HScl⟩ := HwStep2
        iunfold rnAppendRight at Happ
        icases Happ with ⟨Happ0, %HappF⟩
        ihave Happ : rnAppendRight γ es $$ [Happ0]
        · iunfold rnAppendRight; iframe Happ0; ipureintro; exact HappF
        ihave #Hesw := rnEntsSized_walSave _ es _ (HwStep.2.2 σv HσvOk).1 HappF.1 $$ Hesz
        -- (P5) the batch's *enter* record (`rnPendRec`: the node's arm, raft's *enter*, the loop's half of
        -- the running token), saved for the crash-aware invariant, which holds it while the batch is pending
        iunfold rnPendEnter at Hpend
        imod saved_prop_alloc (GF := GF) (rnPendRec γ.node γ.id γ.walK.x S S' γ.nl
            ⟨memStorIface γ.ms, srvLE γ.srv L', p, none, γ.key, S, ro⟩ (rnBusyStN γ L' ce es p' S' r') qms
            (1 : Qp).half) DFrac.discard DFrac.valid_discard with ⟨%γb, #Hsp⟩
        ihave Hrec : rnPendRec γ.node γ.id γ.walK.x S S' γ.nl
            ⟨memStorIface γ.ms, srvLE γ.srv L', p, none, γ.key, S, ro⟩ (rnBusyStN γ L' ce es p' S' r') qms
            (1 : Qp).half $$ [Hpend Hrun]
        · iunfold rnPendRec
          iframe Harm Hpend Hrun
          ipureintro; exact ⟨rfl, rfl⟩
        ihave #HcLv' : isCommittedLogLb γ.node.cl (srvLE γ.srv (L' ++ ce)) $$ []
        · iapply deliveredLogLb_committed $$ Hdlb
        -- I-W. Bind both commit bounds to the physical hard state passed to Save.
        have HsaveCommit : uint.nat p.Commit' ≤ uint.nat (phsNext p hs.toM).Commit' ∧
            γ.node.cl.bootLen ≤ uint.nat (phsNext p hs.toM).Commit' := by
          rw [← Hp']; exact Hcm
        ihave HAU := rnDurK_save_law_holds γ.node γ.id γ.walK γ.wal.h _ _ _ _ γb γ.nl _ _ qms (1 : Qp).half
            HwStep HσvOk.2.2.2.2.1 (rnFits_idx HappF.1 HappF.2) HScl HsaveCommit.1 HsaveCommit.2
            $$ Hdur Hwv HcLv' Hdc Hsp Hrec [] Hbc
        · -- (#92 D22) no received snapshot pending
          iintro %m0 %hm0
          simp at hm0
        -- (v6 §2.2 step 2) the durability's update over the share, as the WAL contract's over the history (the
        -- owner's access law, `rnDurK_au_hist`)
        ihave HAU := rnDurK_au_hist γ.node γ.id γ.walK γ.wal.h _ _ $$ Hdur HAU
        -- (R2b-1 stage 4) the `Save` as the WAL contract's atomic update; (P5) over the records with their
        -- history, the sync's lower bound when the batch must sync (`walSaveRn_spec`)
        ihave #HSave := walSaveRn_spec _ γ.wal.h γ.ss si rfl (1 : Qp).half _ _ _ _ _
            (fun Hs => iprop(walHistLb γ.wal.h (Hs ++ [WalOpG.save hs.toM (es.map EntryModel.toM)]) ∗
              (rnWalViewK γ.walK ((⟨S', p', none, srvLE γ.srv (L' ++ ce)⟩ : WalView),
                some ((⟨S, p, none, srvLE γ.srv L'⟩ : WalView), γb, Hs.length)) ∗
              monoListIdxOwn γ.walK.γs Hs.length (WalOpG.save hs.toM (es.map EntryModel.toM)) ∗
              walHistShLbK γ.walK.γs (Hs ++ [WalOpG.save hs.toM (es.map EntryModel.toM)]) ∗
              ⌜(∃ σ', walRead (Hs ++ [WalOpG.save hs.toM (es.map EntryModel.toM)]) = some σ') ∧
                walLastHS Hs = p⌝))) $$ Hsti
        wp_apply HSave $$ [$Hwo $Hrd $HhsC $Hes $Hesw $HAU] as %err Hres
        icases Hres with (⟨%Herr, Hwo, Hrd, %Hs, ⟨-, Hwv, #Hop, #HhLbB, %Hsv⟩, -, Hsync⟩ | ⟨%Herr, -, -⟩)
        rotate_left
        · -- (fork fix 0009) a refused oversized batch: `lg.Fatal`
          rcases err with ei | _
          · wp_auto
            wp_apply wp_Error $$ [$Hzap] as %f -
            wp_apply wp_slice_literal
            try (isplitr; (ipureintro; rfl))
            try iintro %_ ⟨_, -⟩
            try wp_auto
            wp_bind (App (App (Val _) (Val _)) (Val _))
            iapply wp_Fatal lg $$ [$Hzap]
            · iexact Hlgnn
            inext
            iintro %v Hf
            iexfalso
            iexact Hf
          · exact absurd rfl Herr
        subst Herr
        ihave Hwt : rnWalTok γ r (1 : Qp).half $$ [Hwo]
        · iunfold rnWalTok; iexists _; iframe Hst Hwo
        wp_auto_lc 2
        -- (2026-11-03, R2b-3) *enter*, after the `Save`: the busy driver, the messages' sends; (P5) through
        -- the crash-aware invariant (`rnDurK_enter.law`), the batch synced or commit-only
        iapply (wp_ncfupd _ _ (by rfl))
        unfold ncfupd
        iintro Hnc
        ihave Hcase : ((letI := γ.wal.h.W; WalFs.walSyncedLb γ.wal.h.dir γ.wal.h.γ.inc (Hs.length + 1)) ∗
              walSyncedNzK γ.walK.γs γ.wal.h) ∨
            ((∃ hs0, monoListIdxOwn γ.walK.γs Hs.length (WalOpG.save hs0 [] : WalOp)) ∗
            ⌜∀ σ, ImgOk S (srvLE γ.srv L') σ → σ.commit ≤ uint.nat p'.Commit' →
              ImgOk S' (srvLE γ.srv (L' ++ ce)) σ⌝) $$ [Hsync]
        · by_cases hms : walMustSync Hs hs.toM (es.map EntryModel.toM)
          · -- (W02 the mark) the batch's record must sync, so it writes: a synced prefix that writes
            ihave #Hsy2 := Hsync $$ %hms
            ileft
            iframe Hsy2
            iunfold walSyncedNzK
            iexists Hs ++ [WalOpG.save hs.toM (es.map EntryModel.toM)]
            iframe HhLbB
            isplitr
            · iExactEq Hsy2; simp
            · ipureintro; exact walNz_snoc_ne (walWrites_of_mustSync hms)
          · iright
            have hes : es.map EntryModel.toM = [] :=
              Classical.byContradiction fun hne => hms (Or.inl hne)
            isplitr
            · -- (#92 D22) the batch's record a `Save` of no entries
              iexists hs.toM; rw [← hes]; iexact Hop
            ipureintro
            rw [hes] at hms
            have hσp : σv.hs = p := HσvOk.2.1
            have ht : S.term = p.Term' := by rw [← hσp]; exact HσvOk.1.2.2.2.1.symm
            have hv : S.vote = p.Vote' := by rw [← hσp]; exact HσvOk.1.2.2.2.2.1.symm
            rw [HSeq, hes, Hp']
            exact imgOk_commitOnly hms Hsv.2 ht hv HwStep.2.1
        imod rnDurK_enter_law_holds γ.node γ.id γ.walK γ.wal.h _ _ γb Hs.length γ.nl _ _ qms (1 : Qp).half
            $$ Hdur Hnc Hlc1 Hlc2 Hwv Hsp Hcase with ⟨Hnc, Hwv, Hbusy, #Hsent, Hrun, #HhSy, #Hwlb⟩
        ihave Hbusy : rnBusyN γ L' ce es p' S' r' $$ [Hbusy]
        · iunfold rnBusyN; iexact Hbusy
        ihave Hwv : rnWalView γ ⟨S', p', none, srvLE γ.srv (L' ++ ce)⟩ $$ [Hwv]
        · iunfold rnWalView; iexact Hwv
        imodintro
        iframe Hnc
        -- `if !raft.IsEmptyHardState(rd.HardState) { proposalsCommitted.Set(..) }`
        wp_apply wp_IsEmptyHardState rd.HardState' hs $$ [$Hrpkg $Hhs] as %ehs -
        wp_join at next with [rh rd r islead]
        · cases ehs
          · wp_auto
            wp_apply wp_GetCommit rd.HardState' hs $$ [$Hpbpkg $Hhs]
            wp_apply Hgpcs
            wp_join_done
          · wp_auto
            wp_join_done
        -- the snapshot is nil: no `Sync`
        wp_apply wp_IsEmptySnap $$ [$Hrpkg]
        -- `r.raftStorage.Append(rd.Entries)`: the right becomes the receipt
        ihave #HApp := Hmsi
        iunfold isRNMemStor at HApp
        ispecialize HApp $$ %rd.Entries' %es
        ihave #Hesz' := rnEntsSized_entsROz rd.Entries' esL es $$ [$Hes $Hesz]
        wp_apply HApp $$ [$Hesz' $Happ] as Hrcpt
        -- (2026-10-30, the repair) the batch's committed entries frozen before `Advance`: the
        -- frozen range for `raftAdvancedC`, the receipt with the frozen prefix
        iunfold rnCeFrozen at Hcfz
        icases Hcfz with ⟨#Hcf, %Hcfp⟩
        iunfold rnAppendReceipt at Hrcpt
        imod (letI : MemStorReg GF := ⟨γ.reg⟩;
          rn_freeze_receipt γ.ms γ.γs (srvLE γ.srv L').length (ce.map EntryModel.toLE)
            (es.map EntryModel.toM) (fun e0 h => (Hcfp e0 h).2) (fun e0 h => (Hcfp e0 h).1))
          $$ Hreg Hcf Hrcpt with ⟨#Hfr, #Hall, Hrcpt⟩
        have hlenL : (srvLE γ.srv L').length = (γ.pre ++ L').length := by simp [srvLE]
        have hlenLce : (srvLE γ.srv L').length + (ce.map EntryModel.toLE).length =
            (srvLE γ.srv (L' ++ ce)).length := by simp [srvLE]; omega
        have hlenR : (srvLE γ.srv L').length + 1 + (ce.map EntryModel.toLE).length =
            (γ.pre ++ L' ++ ce).length + 1 := by simp [srvLE]; omega
        rw [hlenLce] at *
        ihave Hrcpt : rnAdvReceipt γ L' ce es $$ [Hrcpt]
        · iunfold rnAdvReceipt; iexact Hrcpt
        ihave #Hfr : srvFrozenRange γ.γs ((γ.pre ++ L').length + 1) ((γ.pre ++ L' ++ ce).length + 1)
          $$ []
        · rw [← hlenR, ← hlenL]; iexact Hfr
        ihave #Hftb : srvFrozenTerms γ.γs ((γ.pre ++ L').length + 1) ce $$ []
        · rw [← hlenL]
          iapply srvFrozenTerms_of_memLog γ.γs _ (srvLE γ.srv L').length ce $$ Hall
        ihave #Hft : srvFrozenTerms γ.γs (γ.pre.length + 1) (L' ++ ce) $$ []
        · iapply srvFrozenTerms_app γ.γs (γ.pre.length + 1) L' ce
          iframe Hfzt
          rw [show γ.pre.length + 1 + L'.length = (γ.pre ++ L').length + 1 by simp; omega]
          iexact Hftb
        -- the confChange scan (`confChanged` only decides an extra `notifyc` send)
        ihave %Hcelen := ownSlice_len _ _ _ $$ Hce
        ihave #Hcea' := Hcea
        iunfold entriesAt at Hcea'
        icases Hcea' with ⟨%Hcl, #Hcef⟩
        -- (D43 M3) its result: whether the batch has a `ConfChange` entry (`ccIn`)
        wp_join iprop(∃ cc : Bool, confChanged_ptr ↦ cc ∗ ⌜cc = ccIn ce⌝) at next
            with [i confChanged ent]
          as ⟨%cc, confChanged, %Hcc⟩
        · ihave IH : iprop(∃ (n : w64) (e : Loc),
              "i" ∷ i_ptr ↦ n ∗ "confChanged" ∷ confChanged_ptr ↦ false ∗ "ent" ∷ ent_ptr ↦ e ∗
              "%Hn" ∷ ⌜0 ≤ sint.Z n⌝ ∗
              "%Hnc" ∷ ⌜∀ (k : Nat) (m : EntryModel), k < sint.nat n → ce[k]? = some m →
                m.typ ≠ W32 1⌝) $$ [i confChanged ent]
          · iexists W64 0, _
            iframe
            ipureintro
            refine ⟨by decide, fun k m hk _ => absurd hk (by simp [sint.nat])⟩
          wp_for IH
          wp_if_destruct
          · have Hif : sint.Z n < sint.Z rd.CommittedEntries'.len := by
              first | exact Hif | simpa using Hif | (simp at Hif; exact Hif)
            rw [ite_eq_left ⟨Hn, Hif⟩]
            have hlt : sint.nat n < ceL.length := by word
            obtain ⟨e, He⟩ : ∃ e, ceL[sint.nat n]? = some e := ⟨_, List.getElem?_eq_getElem hlt⟩
            obtain ⟨m, Hm⟩ : ∃ m, ce[sint.nat n]? = some m :=
              ⟨_, List.getElem?_eq_getElem (by rw [← Hcl]; exact hlt)⟩
            wp_apply wp_load_slice_index rd.CommittedEntries' (sint.Z n) ceL DFrac.discard e Hn $$ [] as -
            · iframe Hce
              ipureintro; exact He
            ihave #He' := Hcef $$ %(sint.nat n) %e %m %He %Hm
            wp_apply wp_GetType e m $$ [$Hpbpkg $He']
            wp_if_destruct
            · -- a conf change: `confChanged = true; break`
              wp_for_post
              isplitr
              · itrivial
              iexists true
              iframe
              ipureintro
              symm
              unfold ccIn
              refine List.any_eq_true.2 ⟨m, List.mem_of_getElem? Hm, ?_⟩
              simp only [decide_eq_true_eq]
              first | exact Hif | (simp at Hif; exact Hif) | word
            · wp_for_post
              iframe
              iexists _, e
              iframe
              ipureintro
              refine ⟨by word, fun k m' hk hm' => ?_⟩
              have hn1 : sint.nat (n + W64 1) = sint.nat n + 1 := by
                show (sint.Z (n + W64 1)).toNat = (sint.Z n).toNat + 1
                have : sint.Z (n + W64 1) = sint.Z n + 1 := by word
                rw [this]; omega
              rw [hn1] at hk
              rcases Nat.lt_or_ge k (sint.nat n) with hk' | hk'
              · exact Hnc k m' hk' hm'
              · have hkn : k = sint.nat n := by omega
                subst hkn
                rw [Hm] at hm'
                cases hm'
                intro hty
                apply Hif
                first | exact hty | (simp; exact hty) | (rw [hty]; rfl) | word
          · isplitr
            · itrivial
            iexists false
            iframe
            ipureintro
            symm
            unfold ccIn
            refine List.any_eq_false.2 fun m hm => ?_
            obtain ⟨k, hk⟩ := List.getElem?_of_mem hm
            have hkl : k < ce.length := (List.getElem?_eq_some_iff.1 hk).1
            have hge : ce.length ≤ sint.nat n := by
              have : ¬ (sint.Z n < sint.Z rd.CommittedEntries'.len) := by
                first | exact Hif | (intro h; exact Hif ⟨Hn, h⟩) | word
              rw [← Hcl]; word
            simpa using Hnc k m (by omega) hk
        -- `if !islead { .. } else { notifyc <- struct{}{} }`
        cases b'
        · -- a follower: `msgs := r.processMessages(rd.Messages)`, `notifyc <- `, then (on a conf
          -- change) a second `notifyc` send or `<-r.stopped`, `r.transport.Send(msgs)`
          wp_auto
          icases Hraw with (%Hlead | Hraw)
          · cases Hlead
          imod rnRawMsgs_sent E γ qms r' $$ Henv Hraw Hsent with Hmsok
          wp_apply wp_processMessages E γ r _ (qms.map QMsg.loc) $$ [$Hpkg $Hr $Hms $Hmsok] as %out
            ⟨%outL, Hout, Houtok⟩
          wp_apply wp_notify_send1 γnc nc _ $$ [$Hncb $Hnsnd] as Hnsnd
          cases cc
          · wp_auto
            wp_bind (App (Val #(methods ti.ty go!"Send" ti.v)) (Val #out))
            iapply HSend $$ [Hout Houtok HS]
            · iframe
            inext
            iintro HS
            (try wp_auto)
            -- `r.Advance()`: the driver moves to `L' ++ ce`
            rw [method_unfold (t := go.GoType.PointerType raftNode.ty) (m := go!"Advance")]
            wp_auto
            rw [method_unfold (t := go.GoType.PointerType raftNodeConfig.ty) (m := go!"Advance")]
            wp_auto
            -- (D43 M3) the view after the batch: no conf entry, the loop's own
            ihave Hcv' := rnCfgAt_back_false γ E.γr.raft _ L' ce Hnm HidxOk.2 Hcc.symm $$ [$Hrok $HLb $Hkeep]
            ihave HAdv' := HAdv $$ %L' %ce %es %p'
            wp_apply HAdv' $$ [$Hbusy $Hcv' $Hrcpt $Hrun $Hrok $HLb] as ⟨Hdrv, Hrun, #Hfl⟩
            ihave ⟨Hdrv, #HcA⟩ := rn_storDL γ (L' ++ ce) p' _ _ $$ Hdrv
            -- `close(raftAdvancedC)`, with the floor's witness
            -- (R2b-1 stage 5) the batch's log handed at the `Save`
            ihave #Hwh : rnWalHanded γ (γ.pre ++ L' ++ ce).length $$ []
            · rw [List.append_assoc]; iapply rnWalHanded_intro γ (L' ++ ce) $$ Hwlb [] HhSy
              iapply deliveredLogLb_committed $$ Hdlb
            wp_apply wp_stop_chan_close ac γac _ $$ [$Hacp] as -
            · imodintro; iframe Hfl Hfr Hft Hwh
              rw [List.append_assoc]; iexact HcA
            (try wp_auto)
            wp_for_post
            iframe
            iexists (L' ++ ce), false, rt', p', next
            iframe Hnext
            iframe
            isplitr
            · ipureintro; exact Hrt'
            iunfold rnLoopTokP
            iexists _, cums ++ [L' ++ ce], _, _
            iframe
            isplitr
            · ipureintro; first | exact Hb' | exact Hb' rfl | (intro h; cases h)
            isplitr
            · ipureintro
              simp only [List.length_append, List.length_singleton, List.getLast?_append, List.getLast?_singleton]
              constructor
              · omega
              · rfl
            isplitr
            · ipureintro; exact ⟨E.γr.raft.ai0, HEai, HidxN⟩
            isplitr
            · iexact Hft
            -- (S1) the loop's fact at the new hard state, and the batch's log committed
            isplitr
            · ipureintro; omega
            iapply deliveredLogLb_committed $$ Hdlb
          · wp_auto
            wp_apply_core chan.wp_select_blocking_nil
            iapply BigAndL.bigAndL_cons.2
            isplit
            · ileft
              simp only [chan.blockingClausePre]
              iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, nc, γnc.ch, ()
              isplitr
              · ipureintro; exact ⟨rfl, rfl⟩
              isplitr
              · iapply is_notify_is_chan γnc nc _ $$ Hncb
              iapply notify_send2_au γnc nc _ _ $$ [$HlcA $HlcB] Hncb Hnsnd
              inext
              iintro ⟨-, HRr⟩
              wp_auto
              wp_bind (App (Val #(methods ti.ty go!"Send" ti.v)) (Val #out))
              iapply HSend $$ [Hout Houtok HS]
              · iframe
              inext
              iintro HS
              (try wp_auto)
              -- `r.Advance()`: the driver moves to `L' ++ ce`
              rw [method_unfold (t := go.GoType.PointerType raftNode.ty) (m := go!"Advance")]
              wp_auto
              rw [method_unfold (t := go.GoType.PointerType raftNodeConfig.ty) (m := go!"Advance")]
              wp_auto
              -- (D43 M3) the view after the batch: the second send's, or the loop's own (static)
              ihave Hcv' := rnCfgAt_back_true γ L' ce Hcc.symm $$ [$Hkeep $HRr]
              ihave HAdv' := HAdv $$ %L' %ce %es %p'
              wp_apply HAdv' $$ [$Hbusy $Hcv' $Hrcpt $Hrun $Hrok $HLb] as ⟨Hdrv, Hrun, #Hfl⟩
              ihave ⟨Hdrv, #HcA⟩ := rn_storDL γ (L' ++ ce) p' _ _ $$ Hdrv
              -- `close(raftAdvancedC)`, with the floor's witness
              -- (R2b-1 stage 5) the batch's log handed at the `Save`
              ihave #Hwh : rnWalHanded γ (γ.pre ++ L' ++ ce).length $$ []
              · rw [List.append_assoc]; iapply rnWalHanded_intro γ (L' ++ ce) $$ Hwlb [] HhSy
                iapply deliveredLogLb_committed $$ Hdlb
              wp_apply wp_stop_chan_close ac γac _ $$ [$Hacp] as -
              · imodintro; iframe Hfl Hfr Hft Hwh
                rw [List.append_assoc]; iexact HcA
              (try wp_auto)
              wp_for_post
              iframe
              iexists (L' ++ ce), false, rt', p', next
              iframe Hnext
              iframe
              isplitr
              · ipureintro; exact Hrt'
              iunfold rnLoopTokP
              iexists _, cums ++ [L' ++ ce], _, _
              iframe
              isplitr
              · ipureintro; first | exact Hb' | exact Hb' rfl | (intro h; cases h)
              isplitr
              · ipureintro
                simp only [List.length_append, List.length_singleton, List.getLast?_append, List.getLast?_singleton]
                constructor
                · omega
                · rfl
              isplitr
              · ipureintro; exact ⟨E.γr.raft.ai0, HEai, HidxN⟩
              isplitr
              · iexact Hft
              -- (S1) the loop's fact at the new hard state, and the batch's log committed
              isplitr
              · ipureintro; omega
              iapply deliveredLogLb_committed $$ Hdlb
            iapply BigAndL.bigAndL_cons.2
            isplit
            · ileft
              simp only [chan.blockingClausePre]
              iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, stc, γst
              isplitr
              · ipureintro; rfl
              isplitr
              · iapply is_bag_is_chan $$ Hstb
              iapply bag_recv_au γst stc _ _ $$ [$HlcA $HlcB] Hstb
              inext
              iintro %u ⟨HST, Hrun2, Hwo2, Hwap⟩
              wp_auto
              wp_for_post
              ihave Hrun := rnRun_join γ.nl γ.node.cl srvClusterN $$ [$Hrun $Hrun2]
              ihave Hwt := rnWalTok_join γ r _ $$ [$Hst $Hwt $Hwo2]
              wp_apply wp_onStop E γ r $$ [$Hpkg $Hr $Hdone $HST $Hrun $Hwt Hwl Hwap Hwv Hbusy Hprod]
              · icases Hwap with ⟨Hwap, Hws⟩
                iframe Hws Hwap Hwl
                iexists S', p', L' ++ ce, _
                iframe Hwv Hprod
                simp only [List.length_append, List.length_singleton]
                iframe Hcn1
                isplitr
                · ipureintro; omega
                iapply deliveredLogLb_committed $$ Hdlb
              itrivial
            iapply BigAndL.bigAndL_nil.2
            itrivial
        · -- the leader: `notifyc <- struct{}{}`, then (on a conf change, D43 M3: the fork's
          -- leader wait) a second `notifyc` send or `<-r.stopped`
          wp_auto
          wp_apply wp_notify_send1 γnc nc _ $$ [$Hncb $Hnsnd] as Hnsnd
          cases cc
          · wp_auto
            -- `r.Advance()`: the driver moves to `L' ++ ce`
            rw [method_unfold (t := go.GoType.PointerType raftNode.ty) (m := go!"Advance")]
            wp_auto
            rw [method_unfold (t := go.GoType.PointerType raftNodeConfig.ty) (m := go!"Advance")]
            wp_auto
            -- (D43 M3) the view after the batch: no conf entry, the loop's own
            ihave Hcv' := rnCfgAt_back_false γ E.γr.raft _ L' ce Hnm HidxOk.2 Hcc.symm $$ [$Hrok $HLb $Hkeep]
            ihave HAdv' := HAdv $$ %L' %ce %es %p'
            wp_apply HAdv' $$ [$Hbusy $Hcv' $Hrcpt $Hrun $Hrok $HLb] as ⟨Hdrv, Hrun, #Hfl⟩
            ihave ⟨Hdrv, #HcA⟩ := rn_storDL γ (L' ++ ce) p' _ _ $$ Hdrv
            -- `close(raftAdvancedC)`, with the floor's witness
            -- (R2b-1 stage 5) the batch's log handed at the `Save`
            ihave #Hwh : rnWalHanded γ (γ.pre ++ L' ++ ce).length $$ []
            · rw [List.append_assoc]; iapply rnWalHanded_intro γ (L' ++ ce) $$ Hwlb [] HhSy
              iapply deliveredLogLb_committed $$ Hdlb
            wp_apply wp_stop_chan_close ac γac _ $$ [$Hacp] as -
            · imodintro; iframe Hfl Hfr Hft Hwh
              rw [List.append_assoc]; iexact HcA
            (try wp_auto)
            wp_for_post
            iframe
            iexists (L' ++ ce), true, rt', p', next
            iframe Hnext
            iframe
            isplitr
            · ipureintro; exact Hrt'
            iunfold rnLoopTokP
            iexists _, cums ++ [L' ++ ce], _, _
            iframe
            isplitr
            · ipureintro; first | exact Hb' | exact Hb' rfl | (intro h; cases h)
            isplitr
            · ipureintro
              simp only [List.length_append, List.length_singleton, List.getLast?_append, List.getLast?_singleton]
              constructor
              · omega
              · rfl
            isplitr
            · ipureintro; exact ⟨E.γr.raft.ai0, HEai, HidxN⟩
            isplitr
            · iexact Hft
            -- (S1) the loop's fact at the new hard state, and the batch's log committed
            isplitr
            · ipureintro; omega
            iapply deliveredLogLb_committed $$ Hdlb
          · wp_auto
            wp_apply_core chan.wp_select_blocking_nil
            iapply BigAndL.bigAndL_cons.2
            isplit
            · ileft
              simp only [chan.blockingClausePre]
              iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, nc, γnc.ch, ()
              isplitr
              · ipureintro; exact ⟨rfl, rfl⟩
              isplitr
              · iapply is_notify_is_chan γnc nc _ $$ Hncb
              iapply notify_send2_au γnc nc _ _ $$ [$HlcA $HlcB] Hncb Hnsnd
              inext
              iintro ⟨-, HRr⟩
              wp_auto
              -- `r.Advance()`: the driver moves to `L' ++ ce`
              rw [method_unfold (t := go.GoType.PointerType raftNode.ty) (m := go!"Advance")]
              wp_auto
              rw [method_unfold (t := go.GoType.PointerType raftNodeConfig.ty) (m := go!"Advance")]
              wp_auto
              -- (D43 M3) the view after the batch: the second send's, or the loop's own (static)
              ihave Hcv' := rnCfgAt_back_true γ L' ce Hcc.symm $$ [$Hkeep $HRr]
              ihave HAdv' := HAdv $$ %L' %ce %es %p'
              wp_apply HAdv' $$ [$Hbusy $Hcv' $Hrcpt $Hrun $Hrok $HLb] as ⟨Hdrv, Hrun, #Hfl⟩
              ihave ⟨Hdrv, #HcA⟩ := rn_storDL γ (L' ++ ce) p' _ _ $$ Hdrv
              -- `close(raftAdvancedC)`, with the floor's witness
              -- (R2b-1 stage 5) the batch's log handed at the `Save`
              ihave #Hwh : rnWalHanded γ (γ.pre ++ L' ++ ce).length $$ []
              · rw [List.append_assoc]; iapply rnWalHanded_intro γ (L' ++ ce) $$ Hwlb [] HhSy
                iapply deliveredLogLb_committed $$ Hdlb
              wp_apply wp_stop_chan_close ac γac _ $$ [$Hacp] as -
              · imodintro; iframe Hfl Hfr Hft Hwh
                rw [List.append_assoc]; iexact HcA
              (try wp_auto)
              wp_for_post
              iframe
              iexists (L' ++ ce), true, rt', p', next
              iframe Hnext
              iframe
              isplitr
              · ipureintro; exact Hrt'
              iunfold rnLoopTokP
              iexists _, cums ++ [L' ++ ce], _, _
              iframe
              isplitr
              · ipureintro; first | exact Hb' | exact Hb' rfl | (intro h; cases h)
              isplitr
              · ipureintro
                simp only [List.length_append, List.length_singleton, List.getLast?_append, List.getLast?_singleton]
                constructor
                · omega
                · rfl
              isplitr
              · ipureintro; exact ⟨E.γr.raft.ai0, HEai, HidxN⟩
              isplitr
              · iexact Hft
              -- (S1) the loop's fact at the new hard state, and the batch's log committed
              isplitr
              · ipureintro; omega
              iapply deliveredLogLb_committed $$ Hdlb
            iapply BigAndL.bigAndL_cons.2
            isplit
            · ileft
              simp only [chan.blockingClausePre]
              iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, stc, γst
              isplitr
              · ipureintro; rfl
              isplitr
              · iapply is_bag_is_chan $$ Hstb
              iapply bag_recv_au γst stc _ _ $$ [$HlcA $HlcB] Hstb
              inext
              iintro %u ⟨HST, Hrun2, Hwo2, Hwap⟩
              wp_auto
              wp_for_post
              ihave Hrun := rnRun_join γ.nl γ.node.cl srvClusterN $$ [$Hrun $Hrun2]
              ihave Hwt := rnWalTok_join γ r _ $$ [$Hst $Hwt $Hwo2]
              wp_apply wp_onStop E γ r $$ [$Hpkg $Hr $Hdone $HST $Hrun $Hwt Hwl Hwap Hwv Hbusy Hprod]
              · icases Hwap with ⟨Hwap, Hws⟩
                iframe Hws Hwap Hwl
                iexists S', p', L' ++ ce, _
                iframe Hwv Hprod
                simp only [List.length_append, List.length_singleton]
                iframe Hcn1
                isplitr
                · ipureintro; omega
                iapply deliveredLogLb_committed $$ Hdlb
              itrivial
            iapply BigAndL.bigAndL_nil.2
            itrivial
      iapply BigAndL.bigAndL_cons.2
      isplit
      · ileft
        simp only [chan.blockingClausePre]
        iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, stc, γst
        isplitr
        · ipureintro; rfl
        isplitr
        · iapply is_bag_is_chan $$ Hstb
        iapply bag_recv_au γst stc _ _ $$ [$HlcA $HlcB] Hstb
        inext
        iintro %u ⟨HST, Hrun2, Hwo2, Hwap⟩
        wp_auto
        wp_for_post
        ihave Hrun := rnRun_join γ.nl γ.node.cl srvClusterN $$ [$Hrun $Hrun2]
        ihave Hwt := rnWalTok_join γ r _ $$ [$Hst $Hwt $Hwo2]
        wp_apply wp_onStop E γ r $$ [$Hpkg $Hr $Hdone $HST $Hrun $Hwt Hwl Hwap Hwv Hpend Hprod]
        · icases Hwap with ⟨Hwap, Hws⟩
          iframe Hws Hwap Hwl
          iexists S, p, L', sent
          iframe Hwv Hprod Hcn HcL0
          ipureintro; exact Ha0p
        itrivial
      iapply BigAndL.bigAndL_nil.2
      itrivial
    -- `<-r.stopped`: return (the deferred `onStop`)
    iapply BigAndL.bigAndL_cons.2
    isplit
    · ileft
      simp only [chan.blockingClausePre]
      iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, stc, γst
      isplitr
      · ipureintro; rfl
      isplitr
      · iapply is_bag_is_chan $$ Hstb
      iapply bag_recv_au γst stc _ _ $$ [$Hlc1 $Hlc2] Hstb
      inext
      iintro %u ⟨HST, Hrun2, Hwo2, Hwap⟩
      wp_auto
      wp_for_post
      iunfold rnLoopTokP at Htok
      icases Htok with ⟨%sent, %cums, %S, %ro, Hdrv, -, Hwv, Hrun, Hprod, Hauth, %Hcums, -, -, %Hc0,
        #HcL0⟩
      ihave %Ha0p := rnRestartOk_a0_le γ _ Hc0 $$ Hrok
      ihave Hrun := rnRun_join γ.nl γ.node.cl srvClusterN $$ [$Hrun $Hrun2]
      ihave Hwt := rnWalTok_join γ r _ $$ [$Hst $Hwt $Hwo2]
      wp_apply wp_onStop E γ r $$ [$Hpkg $Hr $Hdone $HST $Hrun $Hwt Hwl Hwap Hwv Hdrv Hprod Hauth]
      · icases Hwap with ⟨Hwap, Hws⟩
        iframe Hws Hwap Hwl
        ihave #Hidx := cum_idx_last γ.cum cums L' sent.length Hcums.1 Hcums.2 $$ Hauth
        iexists S, p, L', sent
        iframe Hwv Hprod Hidx HcL0
        ipureintro; exact Ha0p
      itrivial
    iapply BigAndL.bigAndL_nil.2
    itrivial
  · iapply HΦ
    itrivial

end proof

end EtcdGrove
end Perennial

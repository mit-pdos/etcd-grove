/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.EndDue

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.CmpSteps
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.storeTxnWrite__End

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- Only the ghost update at writeback needs the reserved quarter.
The writer already holds the new index authority. Every log from the
publication invariant is a prefix of it, including the initial image. -/
theorem mvcc.published.update (γ : mvcc.StoreNames) (old L : mvcc.Log) (m m' : mvcc.Bucket)
    (q : Qp) (W : IProp GF) :
    mvcc.published (GF := GF) γ old ∗ mvcc.idxLogAuth γ.idx q L ∗ mvcc.idxCert γ.idx L ∗
      mvcc.bucketLog γ L m' ∗ mvcc.bucketView γ mvcc.txQ m ∗
      mvcc.bucketView γ (1 : Qp).half.half.half m ∗
      (mvcc.bucketView γ (1 : Qp).half m' -∗ W) ⊢
    mvcc.bucketView γ (1 : Qp).half.half m ={⊤, ⊤ \ ↑mvcc.publicationN}=∗
      mvcc.bucketView γ 1 m ∗
      (mvcc.bucketView γ 1 m' ={⊤ \ ↑mvcc.publicationN, ⊤}=∗ W ∗
        mvcc.revBucket γ (1 : Qp).half L ∗ mvcc.idxLogAuth γ.idx q L) := by
  iintro ⟨#Hpub, Hlog, #Hcert, #Hbl, Htx, Hcmp, Hret⟩ Hrev
  iunfold mvcc.published at Hpub
  icases Hpub with ⟨%g, -, #Hi⟩
  imod inv_acc (E := ⊤) (N := mvcc.publicationN) (P := mvcc.publicationBody (GF := GF) γ g)
    CoPset.subseteq_top $$ Hi with ⟨Hb, Hclose⟩
  iunfold mvcc.publicationBody at Hb
  imod Hb
  icases Hb with ⟨%L0, Ha, #Hc0, Hv⟩
  ihave %Hpre := mvcc.idxLogAuth_cert_prefix γ.idx q L L0 $$ [Hlog]
  · iframe Hlog Hc0
  iunfold mvcc.bucketViewL at Hv
  icases Hv with ⟨%m0, Hv, -⟩
  icases mvcc.bucketView_join_quarters γ m m0 $$ [$Hrev $Hv] with ⟨-, Hwhole⟩
  imodintro
  isplitl [Hwhole Htx Hcmp]
  · iapply mvcc.bucketView_join3 γ m $$ [$Hwhole $Htx $Hcmp]
  iintro Hv
  icases (mvcc.bucketView_halves γ 1 m').1 $$ Hv with ⟨Hw, Hr⟩
  icases (mvcc.bucketView_quarters γ m').1 $$ Hr with ⟨Hr, Hp⟩
  imod monoListAuthOwn_update L Hpre $$ Ha with ⟨Ha, #Hlb⟩
  imod Hclose $$ [Ha Hp] with -
  · inext
    iunfold mvcc.publicationBody
    iexists L
    iframe Ha Hcert
    iunfold mvcc.bucketViewL
    iexists m'; iframe Hp Hbl
  imodintro
  iframe Hlog
  isplitl [Hw Hret]
  · iapply Hret $$ Hw
  iunfold mvcc.revBucket
  isplitl [Hr]
  · iunfold mvcc.bucketViewL; iexists m'; iframe Hr Hbl
  iunfold mvcc.published; iexists g; iframe Hlb Hi

theorem mvcc.storeTxnWrite.End.wp_proofDue (D : Option (IProp GF)) : mvcc.storeTxnWrite.End.specDue (GF := GF) (hG := hG) D := by
  intro trace tw s γ ilog pend chs ps sealed P crev Z ld Y G R Zu
  wp_start as ⟨Htw, #HhookC, HPu, #HokN, Hq, HG, #HFG, Hcb⟩
  iunfold mvcc.storeTxnWriteCoreYDue at Htw
  iNamed Htw
  icases Hcres with ⟨Hcres, Hloan, Hrtk⟩
  obtain ⟨Hps, Hlen⟩ := Hps
  ihave #Hs0 : mvcc.isStore s γ $$ []
  · iexact Hs
  iunfold mvcc.isStore at Hs
  iNamedSuffix Hs "S"
  -- the committed log is below the receipts' bound (track A, request 3: the writer's free token)
  ihave %Hsm : ⌜mvcc.logCh ilog < 2 ^ 48⌝ $$ []
  · ihave %h1 := mvcc.idxSealed_small γ.idx ilog $$ [Hcert]
    · iapply mvcc.idxCert_sealed; iexact Hcert
    ipureintro; omega
  have hsplit := dfrac_own_half_half (1 : Qp)
  have hpend : pend = [] ↔ chs.len = 0 := by
    obtain ⟨h1, h2⟩ := Hlen
    constructor
    · intro h
      have hz : ps.length = 0 := by rw [Hps, h]; rfl
      rw [← mvcc.W64_sint_nat chs.len h2, ← h1, hz]; rfl
    · intro h
      rw [h] at h1
      exact List.length_eq_zero_iff.1 (by rw [← Hps, h1]; rfl)
  wp_auto_lc 3
  -- the caller's invariant is the store's
  imod mvcc.hookP_agree_lc2 ⊤ γ Pw P $$ [$Hlc1 $Hhook $HhookC] with ⟨#HPwP, #HPPw⟩
  -- `len(tw.changes) != 0`
  wp_if_destruct
  · -- no change: the lock is released, nothing committed
    have hnil : pend = [] := hpend.2 Hif
    subst hnil
    ihave Hw := mvcc.idxWriterB_nil γ.idx ilog sealed $$ Hw
    (try wp_auto)
    -- the writer's state checked back in (D22 receiver epochs, S2): the batch lock's key and the
    -- transaction's part of `s.mu`'s deposit ghost back
    icases ghostVar_halves γ.wv ilog $$ Hwv with ⟨Hwv, HwvW⟩
    -- the view's parts: the writer's pin's quarter and `writerRes`'s eighth (M2's item 37)
    icases (mvcc.bucketViewL_split γ (1 : Qp).half.half (1 : Qp).half.half.half _).1 $$ Hbv
      with ⟨HbvP, Hbv⟩
    -- the caller's step: the writer's slot back at the committed log
    ihave Hcb := (mvcc.endCb_nil_iff γ ilog crev Y R).1 $$ Hcb
    imod Hcb $$ Hcert HY with ⟨HY, HR⟩
    -- the token, the loan and the pin's view: to the writer's state and the batch lock's
    -- resource, or the caller's (track A, request 3)
    icases mvcc.wr_nil γ ilog Hsm $$ [$Htok $Hrtk $HbvP $Hloan] with ⟨Hrtk, HwPin⟩
    ihave HL : mvcc.writerL s γ $$ [Htoks Hw Hclog Hwv Hcur Hlrd HY Hrtk]
    · iunfold mvcc.writerL
      iexists ilog, ntok
      simp only [named]
      iframe Htoks Hw Hclog Hwv Hcur Hlrd HY Hrtk
      iframe #
      ipureintro; exact ⟨Hbudget, Hne, Hsh⟩
    icases mvcc.muHeld_cur s γ crev ti $$ Hmu with ⟨%o, %Ho, Hpin, Hmub⟩
    imod mvcc.writerInv_checkinG s γ iprop(G ∗ □ (mvcc.slotF γ ∗ G -∗ False))
        (mvcc.slotF_excl_of γ G) ilog _ o $$ Hlc2 HwiS [HG] Hpin HL HwvW
      with ⟨Hwk, Hwr, ⟨HG, -⟩, HwvW, Hpin⟩
    · iframe HG HFG
    ihave HW : mvcc.writerRes s γ $$ [Hwk HwvW Hbv Hcres HwPin]
    · iunfold mvcc.writerRes
      iexists ilog
      simp only [named]
      iframe Hwk HwvW Hbv Hcres HwPin
      iframe #
      ipureintro; exact ⟨Hne, Hsh⟩
    ihave HW := mvcc.storeW_put s γ $$ [$Hreg $HW]
    -- ((O5)) the caller's update, after its step: the batch lock's invariant
    imod HPu $$ HR with ⟨Hpaid, HZu⟩
    icases mvcc.lockDue_pay D P _ $$ [$Hlocked $Hpaid] with ⟨Hlocked, HP⟩
    ihave HP := HPPw $$ HP
    icases mvcc.lockedIs_unlock ld bt _ _ _ _ _ _ _ _ _ _ _ _ _ (mvcc.pendPuts ilog [])
      $$ [$Hbt $Hlocked] with ⟨%U, Hlocked, #Hul⟩
    iunfold mvcc.unlockAt at Hul
    icases Hul with ⟨#HUnlock0, -⟩
    rw [mvcc.pendPuts_nil]
    wp_apply HUnlock0 $$ [$Hlocked $HW $HP]
    · ipureintro; rfl
    (try wp_auto)
    wp_if_destruct
    rotate_left
    · exfalso
      exact Hif (hpend.1 rfl)
    (try wp_auto)
    -- the slot of the index's lock back in the readers' pool (D22 receiver epochs, S4)
    subst Ho
    imod mvcc.readerPool_checkin γ _ o $$ Hlc3 HpoolS Hpin [Hti Hrt] Htko with ⟨Htk, Hwr2, Hpin⟩
    · iunfold mvcc.idxSlot; iframe Hti Hrt
    ihave Hmu := Hmub $$ Hpin
    iunfold mvcc.muHeld at Hmu
    icases Hmu with ⟨Hmu, Hmua, %o', %Ho', Hfs⟩
    wp_apply +noauto sync.RWMutex.wp_RUnlock $$ [$Hmu Hmua Hwr Hwr2 Hfs] as Hmu
    · inext; iunfold mvcc.muInv; iexists crev; iframe Hmua
      isplitl [Hwr Hwr2]
      · iapply (mvcc.wDep_halves γ).2; iframe Hwr Hwr2
      iapply mvcc.fieldShare_of_at s γ _ o'; iexact Hfs
    (try wp_auto)
    iapply HΦ
    iframe HZ
    isplitl [Hmu HrevMu Htk]
    · iunfold mvcc.storeReaderC
      simp only [named]
      iframe Hmu HrevMu Htk
    unfold mvcc.commitLog
    rw [ite_eq_left rfl, mvcc.logQPost_nil]
    try rw [if_pos rfl]
    iframe Hcert HG HZu

  · -- a change: commit the pending revision under `s.revMu`
    have hne' : pend ≠ [] := fun h => Hif (hpend.1 h)
    (try wp_auto)
    wp_apply +noauto sync.RWMutex.wp_Lock $$ [$HrevMu] as ⟨Hlk, HP⟩
    wp_auto_lc 1
    imod (lc_fupd_elim_later (E := ⊤) (P := mvcc.revMuInv s γ 1)) $$ Hlc1 HP with HP
    icases mvcc.revMuInv_open_held s γ _ crev $$ [HP Hmu] with ⟨HP, HrstR, Hmu⟩
    · iframe HP Hmu
    iunfold mvcc.revMuBody at HP
    icases HP with ⟨%log, %ntokL, %cL, HP⟩
    iNamedSuffix HP "L"
    obtain ⟨HcL1, HcL2⟩ := HcL
    -- the committed log is the writer's
    ihave %Hlog := ghostVar_agree γ.clog _ _ _ _ $$ HclogL Hclog
    subst log
    -- `currentRev++`: both halves
    ihave Hcur : (s.[store, go!"currentRev"] ↦{DFrac.own (1 : Qp).half • DFrac.own (1 : Qp).half}
        (W64 ((ilog.length : Int) - 1) : w64) : IProp GF) $$ [HrevL Hcur]
    · iapply ((typedPointsto_dfractional (GF := GF) _ _).dfractional _ _).2
      iframe
    rw [← hsplit]
    (try wp_auto)
    -- the ghost commit: the index writer, the committed log, the revision budget
    iunfold mvcc.revToken at Htok
    icombine Htoks Htok gives %Hge
    icombine HtoksL Htoks gives %Hn
    obtain ⟨-, Hn⟩ := Hn
    subst Hn
    ihave Htoks : ownTokAuth γ.revs ntokL $$ [HtoksL Htoks]
    · iapply (mvcc.ownTokAuth_halves γ.revs ntokL).2; iframe HtoksL Htoks
    obtain ⟨n, rfl⟩ : ∃ n, ntokL = n + 1 := ⟨ntokL - 1, by omega⟩
    imod ownTokAuth_delete_S γ.revs n $$ Htoks Htok with Htoks
    icases (mvcc.ownTokAuth_halves γ.revs n).1 $$ Htoks with ⟨HtoksL, Htoks⟩
    imod ghostVar_update_halves (ilog ++ [pend]) γ.clog _ _ $$ HclogL Hclog with ⟨HclogL, Hclog⟩
    -- the committed log's authority: `s.revMu`'s fraction and the caller's (`logQPre`)
    ihave HlogH := mvcc.revQ_commit_pre γ ilog pend hne' $$ [$HlogL $Hq]
    imod mvcc.idxWriterB_commit γ.idx ilog pend sealed (by omega) $$ Hw HlogH with ⟨Hw, HlogH, #Hcert'⟩
    icases mvcc.idxWriter_nevLb_nil γ.idx (ilog ++ [pend]) $$ Hw with ⟨Hw, #Hnev'⟩
    icases mvcc.revQ_commit_post γ ilog pend hne' $$ HlogH with ⟨HlogL, Hq⟩
    have hrev : (W64 ((ilog.length : Int) - 1) : w64) + W64 1 =
        W64 (((ilog ++ [pend]).length : Int) - 1) := by
      rw [← mvcc.W64_add_one]; simp
    rw [hrev]
    ihave Hcur2 : (s.[store, go!"currentRev"] ↦{DFrac.own (1 : Qp).half • DFrac.own (1 : Qp).half}
        (W64 (((ilog ++ [pend]).length : Int) - 1) : w64) : IProp GF) $$ [Hcur]
    · rw [← hsplit]; iexact Hcur
    icases ((typedPointsto_dfractional (GF := GF) _ _).dfractional _ _).1 $$ Hcur2 with ⟨HcurL, Hcur⟩
    -- the bucket's full view: `s.revMu`'s half, the transaction's and the compaction's part's eighth
    -- (the snapshot image's (a)), its bucket `m`, of `ilog` (M2's item 15: thin after a restore in
    -- compaction mode); the commit's puts keep it of the committed log
    iunfold mvcc.compactRes at Hcres
    icases Hcres with ⟨%sched, %fin, %nf, %mC, Hmeta, Hfin, %Hnf, Hmk, HbmC, HtrC⟩
    iunfold mvcc.revBucket at HbucketL
    icases HbucketL with ⟨HbucketL, #Hpub⟩
    iunfold mvcc.bucketViewL at HbucketL
    icases HbucketL with ⟨%m1, HbucketL, -⟩
    iunfold mvcc.bucketViewL at Hbv
    icases Hbv with ⟨%m, Hbv, #Hbl⟩
    ihave %He1 := mvcc.bucketView_agree γ _ _ m1 m $$ [HbucketL Hbv]
    · iframe HbucketL Hbv
    ihave %He2 := mvcc.bucketView_agree γ _ _ mC m $$ [HbmC Hbv]
    · iframe HbmC Hbv
    subst m1 mC
    ihave #Hbl' := mvcc.bucketLog_append γ ilog pend m Hne $$ Hbl
    -- `tw.tx.Unlock()`: the write-back, then the batch lock's resource at the committed log
    -- (half the new view), the other half kept for `s.revMu`
    -- the writer's state at the committed log, checked back in (D22 receiver epochs, S2)
    imod ghostVar_update (ilog ++ [pend]) γ.wv ilog $$ Hwv with Hwv
    icases ghostVar_halves γ.wv (ilog ++ [pend]) $$ Hwv with ⟨Hwv, HwvW⟩
    -- the caller's step at the bump: `s.revMu`'s slot (at the transaction's compaction revision)
    -- and the writer's to the committed log
    icases mvcc.muHeld_crevUB s γ crev ti _ cL HcL1 $$ [$Hmu $HcrevL] with ⟨Hmu, HcrevL, %HcLe⟩
    subst HcLe
    ihave Hcb := (mvcc.endCb_cons_iff γ ilog pend hne' crev Y R).1 $$ Hcb
    imod Hcb $$ Hcert' [HXL HY] with ⟨HXL, HY, HR⟩
    · iframe HXL HY
    ihave Hrtk := mvcc.wr_commit γ ilog pend hne' $$ [$Hrtk $Hloan]
    ihave #Hpc' := mvcc.pendCost_commit (GF := GF) ilog pend $$ Hpc
    ihave HL : mvcc.writerL s γ $$ [Htoks Hw Hclog Hwv Hcur Hlrd HY Hrtk]
    · iunfold mvcc.writerL
      iexists (ilog ++ [pend]), n
      simp only [named]
      iframe Htoks Hw Hclog Hwv Hcur Hlrd HY Hrtk
      iframe #
      ipureintro
      exact ⟨by simp; omega, by simp, Hsh.append hne'⟩
    icases mvcc.muHeld_cur s γ crev ti $$ Hmu with ⟨%o, %Ho, Hpin, Hmub⟩
    imod mvcc.writerInv_checkinG s γ iprop(G ∗ □ (mvcc.slotF γ ∗ G -∗ False))
        (mvcc.slotF_excl_of γ G) (ilog ++ [pend]) _ o $$ Hlc2 HwiS [HG] Hpin HL HwvW
      with ⟨Hwk, Hwr, ⟨HG, -⟩, HwvW, Hpin⟩
    · iframe HG HFG
    ihave #Hc3 := Hcert'
    iunfold mvcc.idxCert at Hc3
    icases Hc3 with ⟨-, %Hlwf', -⟩
    have hb' : mvcc.LogB (ilog ++ [pend]) := ⟨Hlwf'.2.1, Hlwf'.2.2⟩
    ihave HtrC := mvcc.cmpTrack_append γ ilog pend hb' Hne m ⟨fin, sched⟩ $$ HtrC
    -- ((O5)) the caller's update, after the bump: the batch lock's invariant
    imod HPu $$ HR with ⟨Hpaid, HZu⟩
    icases mvcc.lockDue_pay D P _ $$ [$Hlocked $Hpaid] with ⟨Hlocked, HP⟩
    ihave HP := HPPw $$ HP
    icases mvcc.lockedIs_unlock ld bt _ _ _ _ _ _ _ _ _ _ _ _ _ (mvcc.pendPuts ilog pend)
      $$ [$Hbt $Hlocked] with ⟨%U, Hlocked, #Hul⟩
    iunfold mvcc.unlockAt at Hul
    icases Hul with ⟨-, #HUnlock⟩
    ihave #HUnlock' := HUnlock $$ %((1 : Qp).half.half) %m
      %(iprop(mvcc.revBucket γ (1 : Qp).half (ilog ++ [pend]) ∗
        mvcc.idxLogAuth γ.idx (mvcc.revQ γ 1) (ilog ++ [pend]))) %(⊤ \ ↑mvcc.publicationN)
    wp_apply HUnlock' $$ [$Hlocked $HbucketL $HP HlogL Hbv HbmC Hwk HwvW Hmeta Hfin Hmk HtrC]
      as ⟨Hbucket, HlogL⟩
    · iapply mvcc.published.update γ ilog (ilog ++ [pend]) m _ (mvcc.revQ γ 1) (mvcc.storeW s γ)
        $$ [$Hpub $HlogL $Hcert' $Hbl' $Hbv $HbmC Hwk HwvW Hmeta Hfin Hmk HtrC]
      iintro Hv
      icases (mvcc.bucketView_quarters γ _).1 $$ Hv with ⟨Hv1, Hv1b⟩
      ihave Hv1b : mvcc.bucketViewL γ (1 : Qp).half.half (ilog ++ [pend]) $$ [Hv1b]
      · iunfold mvcc.bucketViewL; iexists _; iframe Hv1b; iexact Hbl'
      icases (mvcc.bucketView_halves γ (1 : Qp).half.half _).1 $$ Hv1 with ⟨Hv1, HvC⟩
      ihave Hv1 : mvcc.bucketViewL γ (1 : Qp).half.half.half (ilog ++ [pend]) $$ [Hv1]
      · iunfold mvcc.bucketViewL; iexists _; iframe Hv1; iexact Hbl'
      ihave HwPin : mvcc.wrPin γ (ilog ++ [pend]) $$ [Hv1b]
      · iunfold mvcc.wrPin; iexact Hv1b
      iapply mvcc.storeW_put s γ
      iframe Hreg
      iunfold mvcc.writerRes
      iexists (ilog ++ [pend])
      simp only [named]
      iframe Hwk HwvW Hv1 HwPin
      iframe #
      isplitr
      · ipureintro; simp
      isplitr
      · ipureintro; exact Hsh.append hne'
      iunfold mvcc.compactRes
      iexists sched, fin, nf, _
      iframe Hmeta Hfin Hmk HvC HtrC
      ipureintro; exact Hnf
    (try wp_auto)
    -- `tw.s.revMu.Unlock()`
    wp_if_destruct
    · exfalso
      exact hne' (hpend.2 Hif)
    · (try wp_auto)
      wp_apply sync.RWMutex.wp_Unlock $$ [$Hlk HcurL HclogL Hbucket HtoksL HlogL HcmpL HcrevL HXL HrstR]
        as HrevMu
      · inext
        iapply mvcc.revMuInv_close; iframe HrstR; iunfold mvcc.revMuBody
        iexists (ilog ++ [pend]), n, crev
        simp only [named]
        iframe HcurL HclogL Hbucket HtoksL HlogL HcmpL HcrevL HXL
        iframe #
        isplitl []
        · iunfold mvcc.certOkNext at HokN
          icases HokN with (%Hp0 | #Hok')
          · exact absurd Hp0 hne'
          · iexact Hok'
        ipureintro; simp; omega
      (try wp_auto)
      -- `tw.s.mu.RUnlock()`
      -- the slot of the index's lock back in the readers' pool (D22 receiver epochs, S4)
      subst Ho
      imod mvcc.readerPool_checkin γ _ o $$ Hlc3 HpoolS Hpin [Hti Hrt] Htko with ⟨Htk, Hwr2, Hpin⟩
      · iunfold mvcc.idxSlot; iframe Hti Hrt
      ihave Hmu := Hmub $$ Hpin
      iunfold mvcc.muHeld at Hmu
      icases Hmu with ⟨Hmu, Hmua, %o', %Ho', Hfs⟩
      wp_apply +noauto sync.RWMutex.wp_RUnlock $$ [$Hmu Hmua Hwr Hwr2 Hfs] as Hmu
      · inext; iunfold mvcc.muInv; iexists crev; iframe Hmua
        isplitl [Hwr Hwr2]
        · iapply (mvcc.wDep_halves γ).2; iframe Hwr Hwr2
        iapply mvcc.fieldShare_of_at s γ _ o'; iexact Hfs
      (try wp_auto)
      iapply HΦ
      iframe HZ
      isplitl [Hmu HrevMu Htk]
      · iunfold mvcc.storeReaderC
        simp only [named]
        iframe Hmu HrevMu Htk
      unfold mvcc.commitLog
      rw [ite_eq_right hne']
      try rw [ite_eq_right hne']
      iframe Hcert' Hq HG HZu

theorem mvcc.storeTxnWrite.End.wp_proof : mvcc.storeTxnWrite.End.spec (GF := GF) (hG := hG) :=
  mvcc.storeTxnWrite.End.wp_proofDue none
end proof

end EtcdGrove
end Perennial

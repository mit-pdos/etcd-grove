/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/batchTxBuffered__unsafeCommit.lean`.
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__unsafeCommit
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__unsafeCommit
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTx__commit
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__begin
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.GuardedSpecs
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.readTx__reset
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.ReadSide
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvCommit
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBbolt
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.KeepOpen
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RegLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RegWindow
public import Spec.go_etcd_io.bbolt.Tx__Rollback

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend backend go_uber_org

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [go_etcd_io.bbolt.Assumptions] [go_uber_org.zap.Assumptions] [_root_.Perennial.time.Assumptions]

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt backend Fs in
/-- (S3e) bbolt's canonical spec in the backend's vocabulary, at `theFs` (until then the
`_kv` spec `Tx.Rollback_kv`). -/
private theorem bbolt.kvGlue_Tx__Rollback_kv (h : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.Tx.Rollback.spec (GF := GF) (hG := hG)) :
  ∀ (tx : Loc) (γ : DBNames) (D : backend.Data),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ txLive tx γ 1 (bbolt.TxView.ro D) ∗ rdRest γ }}
    (App (Val (tx @!! go.GoType.PointerType go_etcd_io.bbolt.Tx.ty @!! go!"Rollback")) (Val #()))
  {{ RET #GoInterface.nil; backend.txDone tx ∗ threadTok }} := by
  intro tx γ D
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [backend.ownDB, backend.isDB, backend.txLive, backend.txBytes, backend.ownWTx, backend.ownWTxG,
      backend.wBkt, backend.ownCur, backend.txDone, backend.txDB, onFs_none hfs]
    iintro %Φ ⟨-, H, -⟩ HΦ
    iexfalso; iexact H
  · simp only [backend.ownDB, backend.isDB, backend.txLive, backend.txBytes, backend.ownWTx, backend.ownWTxG,
      backend.wBkt, backend.ownCur, backend.txDone, backend.txDB, backend.curAt_eq, backend.bktEnts_eq, backend.seekIdx_eq,
      onFs_some hfs]
    iintro %Φ ⟨-, Hl, Hrs⟩ HΦ
    have h' := h tx γ (TxView.ro D) false false
    try simp only [wView.proj_rw, wView.proj_base, wView.proj_cur, wView.proj_gen, TxView.ro.proj_rw, TxView.ro.proj_base, TxView.ro.proj_cur, TxView.ro.proj_gen, wView_setBkt, wView_dropBkt, Bool.false_eq_true, ↓reduceIte] at h'
    wp_apply h' $$ [$Hl] as %err ⟨%He, #Hd, Ht⟩
    subst He
    iapply HΦ; iframe Hd
    iapply rdRest_join γ
    isplitl [Ht]
    · iexact Ht
    · iexact Hrs

/-- (#92 landing 1) The batch lock's database is bbolt's database at the generation's names (its history
entry's `isBolt`). -/
theorem ownDBN_isDB (db : Loc) (γv : VDB) (nm : DBNames) (D : Data) :
    ownDBN (GF := GF) db γv nm D ⊢ ownDBN db γv nm D ∗ isDB db nm := by
  unfold ownDBN
  iintro ⟨%gd, Hc, #Ha, %h, Hr⟩
  isplitl [Hc Hr]
  · iexists gd; iframe Hc Ha Hr; ipureintro; exact h
  iunfold genAt at Ha
  icases Ha with ⟨-, -, H⟩
  unfold isDB
  obtain ⟨h1, h2⟩ := h
  rw [← h1, ← h2]
  iexact H

private theorem unsafeCommit_coreG (G : Data → IProp GF)
    (hRollback : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.Tx.Rollback.spec (GF := GF) (hG := hG))
    (hReset : backend.readTx.reset.spec (GF := GF) (hG := hG))
    (hBC : ∀ (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF)
      (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) (b t db : Loc) (st : BSess)
      (stop : Bool) (n : Nat) (F : IProp GF) (md : BMode hlc GF) (kp : Bool),
      armStep γ P W Pk γ.db.ns F st.S n →
      mkStep P st.C st.S (dlR P st.dl) →
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
          isBackendG G γ P W Pk b Pr ∗ cmtInvMH γ P W Pk Pkh Pr md Hk ∗ bModeTag γ md.tagOf ∗
          bF go!"batchTx" b ↦□ t ∗ btW γ t st ∗ ownDBN db γ.db st.nm st.C ∗ txDB st.tx st.nm db ∗
          sync.ownRWMutex (bF go!"mu" b) (bmGuard γ.db b) ∗
          dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗
          (if stop then (if kp then iprop(F ∗ cntLb γ n) else iprop(stopPay γ ∗ F)) else iprop(F ∗ cntLb γ n)) ∗
          cmtCertR γ P W Pkh Pr F st.C st.S md Hk ∗ fkRd γ P (st.S, ⟨∅, W64 0⟩) ∗ dpdHalf γ P st ∗
          ⌜st.pend = W64 0 → st.S = st.C⌝ }}
        (App (Val (btOf t @!! go.GoType.PointerType batchTx.ty @!! go!"commit")) (Val #stop))
      {{ RET #(); sync.ownRWMutex (bF go!"mu" b) (bmGuard γ.db b) ∗ dpdHalf γ P st ∗
          ((⌜st.pend = W64 0 ∧ stop = false⌝ ∗ btW γ t st ∗ ownDBN db γ.db st.nm st.C ∗ txDB st.tx st.nm db ∗
              dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ F ∗ cntLb γ (n + 1) ∗ bSynced γ st.S) ∨
           (⌜¬ (st.pend = W64 0 ∧ stop = false)⌝ ∗ ownDBN db γ.db st.nm st.S ∗ pendOf t ↦ W64 0 ∗
            ∃ tx' : Loc, txFOf t ↦ tx' ∗
              (if stop then (if kp then iprop(dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ F ∗ cntLb γ (n + 1) ∗ wrTok st.nm)
              else iprop(bStopped γ ∗ (∃ t, bModeTag γ t ∗ stopOutM γ t st.S) ∗ F))
               else iprop(ownWTx tx' st.nm st.S st.S ∗ txDB tx' st.nm db ∗
                 dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ F ∗ cntLb γ (n + 1) ∗ bSynced γ st.S)))) }})
    (hBegin : backend.backend.begin.spec (GF := GF) (hG := hG)) :
    ∀ (γ : BNames) (P : BParams) (W Pk Pkh Sv : IProp GF)
      (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) (b t rt : Loc) (st : BSess)
      (win stop : Bool) (m u : Nat) (X : IProp GF) (Y : Data → IProp GF) (L' : VData) (c : Bool)
      (Sc : List GoString) (Rr : IProp GF) (E : CoPset) (n : Nat) (Qw : IProp GF),
    ↑rbClaimN ⊆ E → (stop = true → m ≠ 0 → Sc = []) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
        isBackendSG G γ P W Pk Pkh Sv b Pr Hk ∗ bF go!"batchTx" b ↦□ t ∗ bF go!"readTx" b ↦□ rt ∗
        batchLockedW γ P b st win c ∗ G st.S ∗ Pk ∗ Pr (rbData P st.S) ∗ rtRes γ P rt 1 ∗
        ⌜sint.Z st.pend + P.hookMax < 2 ^ 58 ∧ st.cnt.p0 = sint.nat st.pend ∧
          (∀ nm i, P.BT.lookup nm = some i → P.HB nm = false → bkOf st.W.bks i = []) ∧
          (∀ n, P.RB n = true → st.tk n = .idle ∨ st.tk n = .del)⌝ ∗
        (if win then thinV γ (sData P st.S) L' else thinV γ (sData P st.S) (vData P (st.C, st.R))) ∗
        ⌜win = true → st.win = true ∧ dlsOk P st L'⌝ ∗ ⌜st.cnt.hw = false⌝ ∗
        payIn γ st stop m u ∗ X ∗ commitReqDG G γ P Pk Pkh Sv b X Y Pr Hk ∗
        ⌜Sc.Nodup ∧ (c = false ∨ ∀ n, st.cw n = true → n ∈ Sc)⌝ ∗ Rr ∗
        rbAcc γ Sc (fun n _ v => v = bktOf st.S n) Rr E ∗
        cntLb γ n ∗ (if win then iprop(bView γ 1 L' -∗ W ∗ Qw) else W) }}
      (App (Val (t @!! go.GoType.PointerType batchTxBuffered.ty @!! go!"unsafeCommit")) (Val #stop))
    {{ RET #(); (∃ D : Data, Y D ∗ (⌜stop = true⌝ ∨ bSynced γ D)) ∗ Rr ∗
        (if stop then (if m = 0 then rtRes γ P rt 1 else iprop(True)) else rtRes γ P rt 1) ∗ Pk ∗
        Pr (rbData P st.S) ∗ payOut γ stop m ∗
        (if stop then (if m = 0 then iprop(sync.ownMutex γ.mu (muOf t) ∗ pendOf t ↦ W64 0 ∗ bStopped γ ∗
            (∃ tg, bModeTag γ tg ∗ bDBOutGM γ P tg) ∗ threadTok)
          else kpOut γ P b t rt st G)
         else iprop(∃ (st' : BSess) (db : Loc), sync.ownMutex γ.mu (muOf t) ∗ batchPhys γ P b t db st' ∗
            batchGhostAt γ P st' true ∗ G st'.S ∗
            ⌜freeOk P st' ∧ vData P (st'.C, st'.R) = sData P st.S ∧ st'.pend = W64 0 ∧
              rbData P st'.S = rbData P st.S⌝)) ∗
        (if stop then (if win then iprop(W ∗ Qw) else W) else iprop(cntLb γ (n + 1) ∗
          (if win then iprop(W ∗ Qw) else W))) }} := by
  replace hRollback := bbolt.kvGlue_Tx__Rollback_kv hRollback
  intro γ P W Pk Pkh Sv Pr Hk b t rt st win stop m u X Y L' c Sc Rr E nc Qw hE hm
  wp_start as ⟨#HbS, #Ht, #Hrt, Hl, HG, HWR, HPr, Hrr, %Hc, #Hpre, %Hdlw, %Hhw0, Hpay, HX, #Hrq, %Hsc, HRr, #Hacc, #Hlb, HWc⟩
  obtain ⟨Hroom, Hp0, HWe, Htk⟩ := Hc
  ihave #Hb := isBackendSG_isBackendG G γ P W Pk Pkh Sv b Pr $$ HbS
  -- (D11 (b) layer 2) the hooks' contract and the commit invariant at the request's held resources
  icases isBackendSG_cmt G γ P W Pk Pkh Sv b t Pr $$ [HbS Ht] with
    ⟨%h, #Hh, #Hhs, #Hgb, ⟨%md, #Hcmt, #Htag⟩, %path, %hns⟩
  · iframe #
  icases isBackendG_bt G γ P W Pk b t Pr $$ [Hb Ht] with
    ⟨%db0, %lg, %h0, %Pkh0, %Sv0, %HkC0, #Hbe, #Hlg, #Hlgn, #Hlim, #-, #-, #-, #Hm, #Hdb0, %HP⟩
  · iframe #
  icases isBackendG_b G γ P W Pk b Pr $$ Hb with
    ⟨%t2, %rt2, %db1, %lg2, #-, #Hrt2, #-, #-, #Hmi, #-, #-, #Hrg, #-, #-, #Hci, %-⟩
  ihave #Hbc := isBackendG_beginCtx G γ P W Pk b Pr $$ Hb
  icombine Hrt Hrt2 gives %Heq
  subst Heq
  unfold batchLockedW batchGhostW
  icases Hl with ⟨%t1, %db0', #Ht1, Hown, Hph, ⟨Hv, %n0, %w0, %u00, Hrvs, Ha, Hmo, Hus, Hopn, Hhkd, Hfkh,
    #Hbr0, %Hbg0⟩, %Hwf⟩
  icombine Ht Ht1 gives %Heq1
  subst Heq1
  imod (rtRes_cm_open γ P rt st.C st.R win st.nm) $$ [$Hrr $Hrvs] with
    ⟨%rtx, %cm, %wg, %mR, %PbR, Hrtx, Hcm, Hwg, HRB, Hrb, HrtCm, Hrvs, Hhkc⟩
  -- (I-B; D67 step 1b) the client's law of the committed hook keys, for the commit point
  ihave #Hhkl := isBackendSG_hkcLaw G γ P W Pk Pkh Sv b Pr $$ HbS
  iunfold hkcLaw at Hhkl
  icases rtCm_rvs γ P st.C st.R win st.nm $$ HrtCm with ⟨Hrvs2, HrtCmBack⟩
  imod ghostVar_update_halves (((st.C, st.R) : RView), false, st.nm) γ.rvs _ _ $$ Hrvs Hrvs2 with
    ⟨Hrvs, Hrvs2⟩
  -- the commit opens the hook's window (`BSess.setHw`): the hook may re-put its keys
  have Hwin := hookWin_of Hbg0 Hp0
  ihave Hpay : payIn γ (st.setHw true) stop m u $$ [Hpay]
  · rw [payIn_setHw]; iexact Hpay
  -- out of a window, the state is out of an `Unlock`'s (the batch lock's quarter's agreement)
  icases batchViewQW_win γ P st win $$ Hv with ⟨Hv, %Hwin00⟩
  have Hwin0 : win = false → st.win = false := fun h => Hwin00 h Hhw0
  icases trkSide_cw γ P st c $$ Hhkd with ⟨Hhkd, %Hcw0⟩
  -- (A1.5) the claimed writes are among `Sc` (none in the client-facing mode)
  have HcwS : ∀ n, st.cw n = true → n ∈ Sc := fun n h => by
    rcases Hsc.2 with hc | hS
    · rw [Hcw0 hc Hhw0 n] at h; cases h
    · exact hS n h
  ihave Hl : batchLocked γ P b (st.setHw true) $$ [Hown Hph Hv Hrvs Ha Hmo Hus Hopn Hhkd Hfkh]
  · ihave Hv := batchViewQ_setHw γ P st win (fun h => (Hdlw h).1) $$ Hv
    iapply batchLocked_setHw_mk γ P b t db0' st c
    iframe Ht Hown Hph Hv
    isplitl [Hrvs Ha Hmo Hus Hopn Hhkd Hfkh]
    · iexists n0, w0, u00
      iframe
      iframe #
      ipureintro; exact Hbg0
    · ipureintro; exact Hwf
  wp_auto
  have Hp0 : (st.setHw true).cnt.p0 = sint.nat (st.setHw true).pend := Hp0
  have HWe : ∀ nm i, P.BT.lookup nm = some i → P.HB nm = false →
      bkOf (st.setHw true).W.bks i = [] := HWe
  have Hwf := sessWf_setHw Hwf
  have Hbg0 := bgOk_setHw true Hbg0
  ihave HPr : Pr (rbData P (st.setHw true).S) $$ [HPr]
  · rw [setHw_S]; iexact HPr
  ihave HG : G (st.setHw true).S $$ [HG]
  · rw [setHw_S]; iexact HG
  wp_join iprop(∃ st' : BSess, G st'.S ∗ batchLocked γ P b st' ∗ Pkh ∗ Sv ∗ ⌜hookStep P (st.setHw true) st'⌝ ∗
      payIn γ (st.setHw true) stop m u ∗ t_ptr ↦ t ∗ Y st'.S ∗ Pr (rbData P st'.S) ∗ □ Hk st'.S) at next
      with [HG Hl HWR t HX Hpay HPr] as ⟨%st', HG', Hl, HWR, HSv, %Hs, Hpay, t, HY, HPr, #HHk⟩
  · unfold commitReqDG
    icases Hrq with (#Hw | ⟨%t', %h', #Ht', #Hh', #Hrq⟩)
    · -- no request: the hook as `hooksSpecHG` says, `X` passed along
      ihave HY := Hw $$ HX
      unfold hooksSpecHG
      icases Hhs with (⟨%Hnil, #Hcv, #Hall⟩ | ⟨%ho, %Hho, #Hhook⟩)
      · subst Hnil
        icases Hcv $$ HWR with ⟨HWR, HSv⟩
        wp_auto
        wp_join_done
        iexists (st.setHw true)
        ispecialize HY $$ %((st.setHw true).S)
        ihave #HHk := Hall $$ %((st.setHw true).S)
        iframe
        isplitr
        · ipureintro
          exact hookStep_refl P (st.setHw true)
        · iexact HHk
      · obtain ⟨Hho, -⟩ := Hho; subst Hho
        wp_auto
        wp_apply Hhook $$ %(st.setHw true) %stop %m %u [$HG $Hl $HWR $HPr $Hpay] as ⟨%st', HG', Hl, HWR, HSv, HPr, #HHk, Hpay, %Hs⟩
        · ipureintro
          exact ⟨rfl, Hroom, Hwin⟩
        wp_join_done
        iexists st'
        ispecialize HY $$ %(st'.S)
        iframe
        isplitr
        · ipureintro
          exact Hs
        · iexact HHk
    · -- the request: the backend's hooks serve it
      icombine Ht Ht' gives %Heqt
      subst Heqt
      icombine Hh Hh' gives %Heqh
      subst Heqh
      unfold hooksReqDG
      icases Hrq with ⟨%ho, %Hho, #Hhook⟩
      obtain ⟨Hho, -⟩ := Hho; subst Hho
      wp_auto
      wp_apply Hhook $$ %(st.setHw true) %stop %m %u [$HG $Hl $HWR $HX $HPr $Hpay] as ⟨%st', HG', Hl, HWR, HSv, HY, HPr, #HHk, Hpay, %Hs⟩
      · ipureintro
        exact ⟨rfl, Hroom, Hwin⟩
      wp_join_done
      iexists st'
      iframe
      isplitr
      · ipureintro
        exact Hs
      · iexact HHk
  ihave Hl := batchLocked_W γ P b st' $$ Hl
  unfold batchLockedW batchGhostW
  simp only [Bool.false_eq_true, ↓reduceIte]
  icases Hl with ⟨%t1, %db, #Ht1, Hown, Hph, ⟨Hv, %n, %w, %u0, Hrvs, Ha, Hmo, Hus, Hopn, Hhkd, Hfkh,
    #Hbr, %Hbg⟩, %Hwf'⟩
  unfold batchViewQ
  icases Hv with ⟨%Lb, Hv, %Hdlb⟩
  have Hdlc : dlsS P st' ∧ dlsOk P st' (if win then L' else Lb) := by
    refine ⟨Hdlb.1, ?_⟩
    cases win with
    | true =>
      simp only [↓reduceIte]
      exact dlsOk_congr Hs.2.2.1 Hs.2.2.2.2.2.2.2.2.2.2.1 (Hdlw rfl).2
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply Hdlb.2.1
      rw [Hs.2.2.2.2.2.2.2.2.2.2.2.1]
      exact Hwin0 rfl
  have hMk : mkStep P st'.C st'.S (dlR P st'.dl) := mkStep_of_sess HP (sessWf_sbKeep Hwf') Hdlc.1
  icombine Ht Ht1 gives %Heq1
  subst Heq1
  have HcwS' : ∀ n, st'.cw n = true → n ∈ Sc := fun n h => by
    rw [Hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at h; exact HcwS n h
  -- (A1.5) the commit moves every tracked bucket's readers' contents to the writer's
  have HokC : ∀ C' : Data, (C' = st'.S ∨ (st'.pend = W64 0 ∧ C' = st'.C)) → ∀ n, n ∈ Sc →
      P.RB n = true → rvBkt P (C', st'.R.reset) n = bktOf st.S n := fun C' hC' n _ hn => by
    rw [(trkOk_commitG (tx' := Loc.null) (cnt' := ⟨0, 0, 0, 0, false⟩) Hs Htk
      Hbg.2.2.2.2.2.2.2.2.2.2.1 Hwf' hC').2 n hn]
    exact bktOf_rb Hs.2.2.2.1 hn
  have Hs0 := Hs
  obtain ⟨hC, hR, hSs, hWs, hp1, hp2, hn, htx, hcnt⟩ := Hs0
  icombine Hrvs Hrvs2 gives %Hnmc
  have hnm' : st'.nm = st.nm := (Prod.mk.inj (Prod.mk.inj Hnmc.2).2).2
  imod ghostVar_update_halves (((st'.C, st'.R) : RView), win, st.nm) γ.rvs _ _ $$ Hrvs Hrvs2 with
    ⟨Hrvs, Hrvs2⟩
  ihave HrtCm : rtCm γ P st'.C st'.R win st.nm $$ [HrtCmBack Hrvs2]
  · rw [hC, hR, setHw_C, setHw_R]
    iapply HrtCmBack $$ Hrvs2
  unfold batchPhys
  icases Hph with ⟨%hk, Htxf, Hpend, Hdel, HW, Hhkf, Hhk, Hdb, Hwtx, #Htxdb, Hmu, #Hbdb, HrB⟩
  -- (I-B; D67 step 1c, ledger 1df751cf45e) the physical merge, after the pre-commit hook (Go: `readTx.reset`
  -- follows `OnPreCommitUnsafe`): the batch lock's half joined in
  unfold rtBL rtHeldBLN
  icases HrB with ⟨%rtxB, ⟨%rtB, %tmB, #HrtB, HphB, #HtmB, HslB, Hinm1⟩, Hinm2⟩
  icombine Hrt HrtB gives %HeqB
  subst HeqB
  ihave Hinm1 : ghostVar γ.inm (1 : Qp).half st'.nm $$ [Hinm1]
  · rw [hnm']; iexact Hinm1
  ihave Hinm2 : ghostVar γ.inm (1 : Qp).half st'.nm $$ [Hinm2]
  · rw [hnm']; iexact Hinm2
  ihave HphB : rtPhB γ P rt rtxB st.nm (st.C, st.R) $$ [HphB]
  · rw [show st.C = st'.C by rw [hC, setHw_C], show st.R = st'.R by rw [hR, setHw_R], ← hnm']
    iexact HphB
  icases rtRes_cm_join γ P rt st.C st.R rtx rtxB (nm := st.nm) cm wg mR PbR $$ [$Hrtx $Hcm $HRB $Hrb $Hhkc $HphB]
    with ⟨Hrtx, Hcm, HRB, Hrb, Hhkc⟩
  ihave HRB : ownRB (rbufOf (backend.baseOf rt)) st'.R $$ [HRB]
  · rw [hR, setHw_R]
    iexact HRB
  icases Hrb with (Hrb | ⟨%Hnull, #Hbs⟩)
  rotate_left
  · unfold bStopped
    icombine Hopn Hbs gives %Hcb
    exact absurd Hcb.2 (by decide)
  ihave %Hrnn : ⌜rtx ≠ Loc.null⌝ $$ [Hrb]
  · unfold rollbackRes rollbackRes0
    icases Hrb with ⟨%D, ⟨%γwg, %γw, %γo, %γd, %db1, -, -, -, -, Hl1, -⟩, -⟩
    iapply txLive_nonnull $$ Hl1
  try wp_auto
  rw [decide_eq_false Hrnn]
  wp_auto
  -- (2026-11-06, `notes/begin-tok-plan.md`) the fork's fresh token stays here, for the new read
  -- transaction (or the post, at the stop); the rollback goroutine exits with the old one's
  wp_apply wp_fork_tok_self $$ [Hrb] as Htok
  · wp_auto
    wp_apply (wp_rollback_Wait γ rtx wg (nm := st.nm)) $$ [$Hrb] as ⟨%D, Hl1, Hrs⟩
    wp_apply (hRollback rtx st.nm D) $$ [$Hl1 $Hrs] as ⟨-, Htok⟩
    iframe Htok
    itrivial
  wp_apply (hReset rt st'.R cm rtx wg) $$ [$HRB $Hcm $Hrtx $Hwg] as %cm' %wg' ⟨HRB, Hcm, Hcmm, Hrtx, Hwg, Hwgz⟩
  -- (backend-snapshot B1) a stop's payment goes to the stop's commit, which stops the backend at its
  -- commit point (`stopPay`)
  -- (#92 landing 2a) a keep-open stop's (`m ≠ 0`) is a write-back token, `Commit`'s payment
  ihave Hsplit : iprop((if stop then (if m = 0 then stopPay γ else emp) else emp) ∗
      (if stop then (if m = 0 then emp else payIn γ (st.setHw true) false 0 u)
       else payIn γ (st.setHw true) stop m u)) $$ [Hpay]
  · cases stop
    · simp only [Bool.false_eq_true, ↓reduceIte]
      iframe Hpay
    · simp only [↓reduceIte]
      by_cases hm0 : m = 0
      · subst hm0
        simp only [↓reduceIte, reduceIte, if_pos (rfl : (0 : Nat) = 0)]
        isplitl [Hpay]
        · iapply (payIn_stop0 γ (st.setHw true) u).1; iexact Hpay
        · iempintro
      · rw [if_neg hm0, if_neg hm0]
        isplitr
        · iempintro
        · iapply (payIn_keep γ (st.setHw true) m u hm0).1; iexact Hpay
  icases Hsplit with ⟨Hsp, Hpay⟩
  have hSC : st'.pend = W64 0 → st'.S = st'.C := sessWf_pendC Hwf'
  iapply wp_fupd
  -- (K-17) the backend's mode, and the commit point's frame `F` with its arming step and certificate input,
  -- shared by the ordinary and the stopping commit (a stop lends `W` too: its commit point needs the certificate)
  have hrb : rbData P st'.S = rbData P st.S := Hs.2.2.2.1
  have e1 : sData P st.S = sData P st'.S := by rw [hSs, setHw_S]
  -- ((W-real), 2026-12-05, d6 §13.3) the commit point's view move, for real, under `readTx.Lock()` once the
  -- shared read transaction is reset: in a window the view's three fractions to `L'` and the caller's wand
  -- applied (`rtCm_prep`), so `W` is the frame's in a window too; out of one, the readers' quarter out
  imod rtCm_prep γ P st'.C st'.R win Lb L' W Qw $$ [$Hci $HrtCm $Hv $HWc]
    with ⟨HW, HQw, HrtX, Hvr, Hv, #Hth⟩
  have e2 : st.C = st'.C := by rw [hC, setHw_C]
  have e3 : st.R = st'.R := by rw [hR, setHw_R]
  ihave #HpreX : thinV γ (sData P st'.S) (if win then L' else Lb) $$ []
  · cases win
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [e1, e2, e3]
      iapply thinV_trans γ (sData P st'.S) (vData P (st'.C, st'.R)) Lb $$ [$Hpre $Hth]
    · simp only [↓reduceIte]
      rw [← e1]
      iexact Hpre
  -- (B1, d6 §13.4) the commit point's frame: the batch lock's inputs `obsInX` and the rest, `certK`'s split
  -- (D11 (b) layer 2) at the hooks' held resource `Pkh`, with `Pr` at the committed rest view, the give-back
  -- resource `Sv` and the give-back wand
  have hF : iprop(obsInX (GF := GF) γ P W Pkh st'.S (dlR P st'.dl) ∗ Pr (rbData P st'.S) ∗
      (Sv ∗ □ (Sv -∗ Pkh -∗ Pk) ∗ obsRest γ P st')) ⊢
      obsIn γ P W Pk st'.S := by
    refine Entails.trans ?_ (obsIn_eq γ P W Pk st'.S).2
    iintro ⟨Ho, -, HSv, #Hgb, -⟩
    iexists (dlR P st'.dl)
    iunfold obsInX at Ho
    icases Ho with ⟨HW, HPkh, Ho⟩
    ihave HPk := Hgb $$ HSv HPkh
    iunfold obsInX
    iframe HW HPk Ho
  have hA := armStep_of_obsIn γ P W Pk γ.db.ns _ st'.S nc (hF.trans bupd_intro)
  -- (K-17, K-18; B1) the certificate input: nothing in plain mode; else the frame's split (`certK`)
  ihave Hcert : cmtCertR γ P W Pkh Pr iprop(obsInX γ P W Pkh st'.S (dlR P st'.dl) ∗ Pr (rbData P st'.S) ∗
      (Sv ∗ □ (Sv -∗ Pkh -∗ Pk) ∗ obsRest γ P st')) st'.C st'.S md Hk $$ []
  · cases md with
    | plain => simp only [cmtCertR]; itrivial
    | crash i0 KB IC Out gic gout γt gq hh hKBt =>
      simp only [cmtCertR]
      unfold certKR
      iexists (dlR P st'.dl), iprop(Sv ∗ □ (Sv -∗ Pkh -∗ Pk) ∗ obsRest γ P st')
      isplitr
      · ipureintro
        exact ⟨.rfl, .rfl⟩
      · iexact HHk
  cases stop
  · -- (backend-snapshot B2) not stopping: the commit point's inputs, a frame kept whole through it
    simp only [Bool.false_eq_true, ↓reduceIte]
    -- (backend-snapshot B4) the readers' bound at the writer's contents, for the commit invariant
    icases fkHalf_rd γ P st' (st'.S, ⟨∅, W64 0⟩)
      (fun f w h => fkOkRvG_empty (C := st'.S) (W64 0)
        (fkOkRvG_of (fkOkG_commit (C' := st'.S) (tx' := st'.tx) (cnt' := st'.cnt) (Rx := st'.R) (Or.inl rfl) f w h)))
      (okRvOf_commitE (st := st') (Or.inl rfl) (W64 0))
      (hkRdV_empty P st'.S) $$ Hfkh with ⟨Hfkh, #HfkS⟩
    icases obsInX_of_lock γ P W Pkh st' (if win then L' else Lb) Hdlc.2 $$ [$HW $HWR $Hv $Hhkd $Hfkh $HpreX]
      with ⟨HFo, HFr, Hdpd⟩
    ihave HF : iprop(obsInX γ P W Pkh st'.S (dlR P st'.dl) ∗ Pr (rbData P st'.S) ∗
        (Sv ∗ □ (Sv -∗ Pkh -∗ Pk) ∗ obsRest γ P st')) $$ [HFo HPr HSv HFr]
    · iframe HFo HPr HSv HFr Hgb
    wp_apply (hBC γ P W Pk Pkh Pr Hk b t db st' false nc _ md false hA hMk) $$
        [Htxf Hpend Hwtx $Hdb $Htxdb $Hmu $Hopn HF $Hcert $Hdpd] as ⟨Hmu, Hdpd, Hres⟩
    · iframe #
      unfold btW
      simp only [Bool.false_eq_true, ↓reduceIte]
      iframe
      iframe Hlb
      ipureintro; exact hSC
    icases Hres with (⟨%HA0, Hw, Hdb, #Htxdb, Hopn, HF, #Hlb', #Hsyn⟩ |
      ⟨%HB, Hdb, Hpend, %tx', Htxf, Hrest⟩)
    · have HA : st'.pend = W64 0 ∧ false = false := by first | exact ⟨HA0, rfl⟩ | exact HA0
      icases HF with ⟨Ho, HPr, HSv, -, HoR⟩
      icases lock_of_obsInX γ P W Pkh st' (if win then L' else Lb) $$ [$Ho $HoR $Hvr $Hdpd] with ⟨HW, HWR, Hvr, Hv, Hhkd, Hfkh⟩
      ihave HWR := Hgb $$ HSv HWR
      -- (I-B; D67 step 1b) nothing committed: the readers' committed hook keys stay
      ihave Hhkc : hkcOwn γ (hkData P st'.C) $$ [Hhkc]
      · rw [← e2]; iexact Hhkc
      ihave HPr : Pr (rbData P st.S) $$ [HPr]
      · rw [← hrb]; iexact HPr
      unfold btW
      icases Hw with ⟨Htxf, Hpend, Hwtx⟩
      rw [HA.1]
      try wp_auto
      wp_apply (hBegin γ.db st'.nm b db st'.C false) $$ [$Hmu $Hdb Htok] as %txr ⟨Hmu, Hdb, #Htxdbr, Hrd⟩
      · iframe #
        simp only [Bool.false_eq_true, ↓reduceIte]
        iexact Htok
      icases ownDBN_isDB db γ.db st'.nm _ $$ Hdb with ⟨Hdb, #Hisdb⟩
      ihave Hrd2 : iprop(txLive txr st'.nm 1 (bbolt.TxView.ro st'.C) ∗ rdRest st'.nm) $$ [Hrd]
      · iexact Hrd
      icases Hrd2 with ⟨Hrd, Hrs⟩
      ihave Hpre2 : (if win then thinV γ (vData P (st'.C, st'.R.reset)) L'
          else thinV γ (vData P (st'.C, st'.R.reset)) (vData P (st'.C, st'.R))) $$ [Hpre]
      · rw [(commit_final (tx' := st'.tx) (cnt' := ⟨0, 0, 0, 0, false⟩) HP Hwf rfl HWe Hs Hwf' (Or.inr ⟨HA.1, rfl⟩)).2.2, hC, hR,
          setHw_C, setHw_R, setHw_S]
        iexact Hpre
      icases fkHalf_rd γ P st' (st'.C, st'.R.reset)
        (fun f w h => fkOkRvG_of (fkOkG_commit (C' := st'.C) (tx' := st'.tx) (cnt' := st'.cnt) (Or.inr rfl) f w h))
        (okRvOf_commit (st := st') (Or.inr rfl))
        (hkRdV_reset P st'.C st'.R) $$ Hfkh with ⟨Hfkh, #Hfkr⟩
      ihave Hupd := trkSide_updR γ P st' (commitSt st' st'.C st'.tx ⟨0, 0, 0, 0, false⟩) (st'.C, st'.R)
        (st'.C, st'.R.reset) false false Sc (fun n _ v => v = bktOf st.S n) Rr E hE Hsc.1 rfl rfl rfl
        (fun n hn hi _ => ⟨rfl, rvBkt_commit_idle Hs Htk Hbg.2.2.2.2.2.2.2.2.2.2.1 Hwf' (Or.inr ⟨HA.1, rfl⟩) hn hi⟩)
        (fun _ _ => Or.inl rfl) (fun _ _ _ => rfl) HcwS' (fun _ _ _ => rfl) (fun n hn hRB => HokC _ (Or.inr ⟨HA.1, rfl⟩) n hn hRB)
        $$ [$Hhkd $HRr $Hacc]
      imod (rtRes_cm_closeX γ P rt st'.C st'.C st'.R win false txr cm' wg' Lb L'
        iprop(trkSide γ P (commitSt st' st'.C st'.tx ⟨0, 0, 0, 0, false⟩) ∗ Rr) st.nm st'.nm) $$
        [$Hci $HrtX $Hvr $Hrvs $Hv $Hth $Hrtx $Hcm $Hcmm $Hwg $Hwgz $HRB $Hpre2 $Hupd $Hhkc Hrd Hrs]
        with ⟨Hrr, Hrvs, ⟨Hhkd, HRr⟩, Hv, HB⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        iframe Hrd Hrs; isplitr; · iexists db; iexact Hisdb
        iframe #
      -- (I-B; D67 step 1c) the batch lock's physical half of the new interval, with its slot of `txMu`
      ihave HB : (∃ rtx, rtPhB γ P rt rtx st'.nm (st'.C, st'.R.reset)) $$ [HB]
      · iapply ite_false_ent; iexact HB
      imod (commit_ghost γ P (st.setHw true) st' st'.C st'.tx m u n w u0 _ ⟨0, 0, 0, 0, false⟩ HWe Hp0 Hs
        Hwf Hbg
        (Or.inr ⟨HA.1, rfl⟩) Hdlc Htk Hwf') $$ [$Hpay $Ha $Hmo $Hus $Hopn $Hv $Hrvs $Hhkd $Hfkh $Hbr] with ⟨%cnt', %Hcw, Hg, Hpo⟩
      obtain ⟨hsw, hfo, hv⟩ := commit_final (tx' := st'.tx) (cnt' := cnt') HP Hwf Hcw HWe Hs Hwf' (Or.inr ⟨HA.1, rfl⟩)
      imodintro
      iapply HΦ
      isplitl [HY]
      · iexists st'.S; iframe HY; iright; iexact Hsyn
      iframe Hrr HWR HPr Hpo HRr
      try simp only [Bool.false_eq_true, ↓reduceIte]
      ihave HWc := wq_join win W Qw $$ [$HW $HQw]
      iframe Hlb' HWc
      iexists (commitSt st' st'.C st'.tx cnt'), db
      iframe Hown Hg
      try unfold batchPhys
      simp only [commitSt_C, commitSt_R, commitSt_S, commitSt_W, commitSt_pend, commitSt_ndel, commitSt_tx, commitSt_nm]
      isplitl [Htxf Hpend Hdel HW Hhkf Hhk Hdb Hwtx Hmu HB HslB Hinm1 Hinm2]
      · iexists hk
        iframe
        iframe #
        try (icases HB with ⟨%x, HB⟩; iexists x; iframe)
      isplitl [HG']
      · rw [← hSC HA.1]; iexact HG'
      ipureintro
      exact ⟨hfo, hv, by simp [commitSt], Hs.2.2.2.1⟩
    · try simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hrest with ⟨Hwtx, #Htxdb', Hopn, HF, #Hlb', #Hsyn⟩
      icases HF with ⟨Ho, HPr, HSv, -, HoR⟩
      -- (I-B; D67 step 1b) the commit moves the readers' committed hook keys to `S`, by the client's law, under
      -- `readTx`'s write lock and before the readers' state moves (the frame's inputs given back at `Pk`)
      ihave Ho := obsInX_gb γ P W Pk Pkh Sv st'.S (dlR P st'.dl) $$ [$Ho $HSv $Hgb]
      -- (D67 step 2) the frame: the paid commit's parts, which refute the fresh payment rights
      ihave #Hff : iprop(□ ((ownTokAuth γ.wb n ∗ monoNatAuthOwn γ.wbc 1 w ∗ payIn γ (st.setHw true) false m u) ∗
          ownToks γ.wb wbInit ∗ dghostVar γ.opn (DFrac.own (1 : Qp).half) false -∗ False)) $$ []
      · iintro !> ⟨⟨Ha, Hmo, Hpay⟩, Htoks, -⟩
        iapply fresh_false_parts γ P st' (st.setHw true) _ m u n w u0 Hbg $$ [$Ha $Hmo $Hpay $Htoks]
      ihave Hlaw := Hhkl $$ %st.C %st'.S %(dlR P st'.dl)
        %(iprop(ownTokAuth γ.wb n ∗ monoNatAuthOwn γ.wbc 1 w ∗ payIn γ (st.setHw true) false m u)) Hhkc Ho [Ha Hmo Hpay] Hff
      · iframe Ha Hmo Hpay
      imod (fupd_mask_mono (show hkcMask ⊆ (⊤ : CoPset) from fun _ _ => CoPset.mem_full)) $$ Hlaw with
        ⟨Hhkc, Ho, Ha, Hmo, Hpay⟩
      icases lock_of_obsInX γ P W Pk st' (if win then L' else Lb) $$ [$Ho $HoR $Hvr $Hdpd] with ⟨HW, HWR, Hvr, Hv, Hhkd, Hfkh⟩
      ihave HPr : Pr (rbData P st.S) $$ [HPr]
      · rw [← hrb]; iexact HPr
      try wp_auto
      wp_apply (hBegin γ.db st'.nm b db st'.S false) $$ [$Hmu $Hdb Htok] as %txr ⟨Hmu, Hdb, #Htxdbr, Hrd⟩
      · iframe #
        simp only [Bool.false_eq_true, ↓reduceIte]
        iexact Htok
      icases ownDBN_isDB db γ.db st'.nm _ $$ Hdb with ⟨Hdb, #Hisdb⟩
      ihave Hrd2 : iprop(txLive txr st'.nm 1 (bbolt.TxView.ro st'.S) ∗ rdRest st'.nm) $$ [Hrd]
      · iexact Hrd
      icases Hrd2 with ⟨Hrd, Hrs⟩
      ihave Hpre2 : (if win then thinV γ (vData P (st'.S, st'.R.reset)) L'
          else thinV γ (vData P (st'.S, st'.R.reset)) (vData P (st'.C, st'.R))) $$ [Hpre]
      · rw [(commit_final (tx' := tx') (cnt' := ⟨0, 0, 0, 0, false⟩) HP Hwf rfl HWe Hs Hwf' (Or.inl rfl)).2.2, hC, hR,
          setHw_C, setHw_R, setHw_S]
        iexact Hpre
      icases fkHalf_rd γ P st' (st'.S, st'.R.reset)
        (fun f w h => fkOkRvG_of (fkOkG_commit (C' := st'.S) (tx' := tx') (cnt' := st'.cnt) (Or.inl rfl) f w h))
        (okRvOf_commit (st := st') (Or.inl rfl))
        (hkRdV_reset P st'.S st'.R) $$ Hfkh with ⟨Hfkh, #Hfkr⟩
      ihave Hupd := trkSide_updR γ P st' (commitSt st' st'.S tx' ⟨0, 0, 0, 0, false⟩) (st'.C, st'.R)
        (st'.S, st'.R.reset) false false Sc (fun n _ v => v = bktOf st.S n) Rr E hE Hsc.1 rfl rfl rfl
        (fun n hn hi _ => ⟨rfl, rvBkt_commit_idle Hs Htk Hbg.2.2.2.2.2.2.2.2.2.2.1 Hwf' (Or.inl rfl) hn hi⟩)
        (fun _ _ => Or.inl rfl) (fun _ _ _ => rfl) HcwS' (fun _ _ _ => rfl) (fun n hn hRB => HokC _ (Or.inl rfl) n hn hRB)
        $$ [$Hhkd $HRr $Hacc]
      imod (rtRes_cm_closeX γ P rt st'.C st'.S st'.R win false txr cm' wg' Lb L'
        iprop(trkSide γ P (commitSt st' st'.S tx' ⟨0, 0, 0, 0, false⟩) ∗ Rr) st.nm st'.nm) $$
        [$Hci $HrtX $Hvr $Hrvs $Hv $Hth $Hrtx $Hcm $Hcmm $Hwg $Hwgz $HRB $Hpre2 $Hupd $Hhkc Hrd Hrs]
        with ⟨Hrr, Hrvs, ⟨Hhkd, HRr⟩, Hv, HB⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        iframe Hrd Hrs; isplitr; · iexists db; iexact Hisdb
        iframe #
      -- (I-B; D67 step 1c) the batch lock's physical half of the new interval, with its slot of `txMu`
      ihave HB : (∃ rtx, rtPhB γ P rt rtx st'.nm (st'.S, st'.R.reset)) $$ [HB]
      · iapply ite_false_ent; iexact HB
      imod (commit_ghost γ P (st.setHw true) st' st'.S tx' m u n w u0 _ ⟨0, 0, 0, 0, false⟩ HWe Hp0 Hs
        Hwf Hbg
        (Or.inl rfl) Hdlc Htk Hwf') $$ [$Hpay $Ha $Hmo $Hus $Hopn $Hv $Hrvs $Hhkd $Hfkh $Hbr] with ⟨%cnt', %Hcw, Hg, Hpo⟩
      obtain ⟨hsw, hfo, hv⟩ := commit_final (tx' := tx') (cnt' := cnt') HP Hwf Hcw HWe Hs Hwf' (Or.inl rfl)
      imodintro
      iapply HΦ
      isplitl [HY]
      · iexists st'.S; iframe HY; iright; iexact Hsyn
      iframe Hrr HWR HPr Hpo HRr
      try simp only [Bool.false_eq_true, ↓reduceIte]
      ihave HWc := wq_join win W Qw $$ [$HW $HQw]
      iframe Hlb' HWc
      iexists (commitSt st' st'.S tx' cnt'), db
      iframe Hown Hg
      try unfold batchPhys
      simp only [commitSt_C, commitSt_R, commitSt_S, commitSt_W, commitSt_pend, commitSt_ndel, commitSt_tx, commitSt_nm]
      isplitl [Htxf Hpend Hdel HW Hhkf Hhk Hdb Hwtx Hmu HB HslB Hinm1 Hinm2]
      · iexists hk
        iframe
        iframe #
        try (icases HB with ⟨%x, HB⟩; iexists x; iframe)
      iframe HG'
      ipureintro
      exact ⟨hfo, hv, by simp [commitSt], Hs.2.2.2.1⟩
  · simp only [↓reduceIte]
    -- (backend-snapshot B4) the readers' bound at the writer's contents, for the commit invariant
    icases fkHalf_rd γ P st' (st'.S, ⟨∅, W64 0⟩)
      (fun f w h => fkOkRvG_empty (C := st'.S) (W64 0)
        (fkOkRvG_of (fkOkG_commit (C' := st'.S) (tx' := st'.tx) (cnt' := st'.cnt) (Rx := st'.R) (Or.inl rfl) f w h)))
      (okRvOf_commitE (st := st') (Or.inl rfl) (W64 0))
      (hkRdV_empty P st'.S) $$ Hfkh with ⟨Hfkh, #HfkS⟩
    icases obsInX_of_lock γ P W Pkh st' (if win then L' else Lb) Hdlc.2 $$ [$HW $HWR $Hv $Hhkd $Hfkh $HpreX]
      with ⟨HFo, HFr, Hdpd⟩
    ihave HF : iprop(obsInX γ P W Pkh st'.S (dlR P st'.dl) ∗ Pr (rbData P st'.S) ∗
        (Sv ∗ □ (Sv -∗ Pkh -∗ Pk) ∗ obsRest γ P st')) $$ [HFo HPr HSv HFr]
    · iframe HFo HPr HSv HFr Hgb
    by_cases hm0 : m ≠ 0
    · -- (#92 landing 2a) **the keep-open stop**: an ordinary commit point, nothing begun; no claimed bucket
      have hSc : Sc = [] := hm rfl hm0
      subst hSc
      simp only [hm0, ↓reduceIte]
      wp_apply (hBC γ P W Pk Pkh Pr Hk b t db st' true nc _ md true hA hMk) $$
          [Htxf Hpend Hwtx $Hdb $Htxdb $Hmu $Hopn HF $Hcert $Hdpd] as ⟨Hmu, Hdpd, Hres⟩
      · iframe #
        unfold btW
        simp only [Bool.false_eq_true, ↓reduceIte]
        iframe
        iframe Hlb
        ipureintro; exact hSC
      icases Hres with (⟨%HA, -⟩ | ⟨%HB, Hdb, Hpend, %tx', Htxf, Hrest⟩)
      · first | exact HA.elim | exact absurd HA.2 (by decide)
      try wp_auto
      try simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hrest with ⟨Hopn, HF, #Hlb', Hwr⟩
      icases HF with ⟨Ho, HPr, HSv, -, HoR⟩
      ihave Ho := obsInX_gb γ P W Pk Pkh Sv st'.S (dlR P st'.dl) $$ [$Ho $HSv $Hgb]
      -- the frame: the paid commit's parts (a write-back token), which refute the fresh payment rights
      ihave #Hff : iprop(□ ((ownTokAuth γ.wb n ∗ monoNatAuthOwn γ.wbc 1 w ∗ payIn γ (st.setHw true) false 0 u) ∗
          ownToks γ.wb wbInit ∗ dghostVar γ.opn (DFrac.own (1 : Qp).half) false -∗ False)) $$ []
      · iintro !> ⟨⟨Ha, Hmo, Hpay⟩, Htoks, -⟩
        iapply fresh_false_parts γ P st' (st.setHw true) _ 0 u n w u0 Hbg $$ [$Ha $Hmo $Hpay $Htoks]
      ihave Hlaw := Hhkl $$ %st.C %st'.S %(dlR P st'.dl)
        %(iprop(ownTokAuth γ.wb n ∗ monoNatAuthOwn γ.wbc 1 w ∗ payIn γ (st.setHw true) false 0 u)) Hhkc Ho [Ha Hmo Hpay] Hff
      · iframe Ha Hmo Hpay
      imod (fupd_mask_mono (show hkcMask ⊆ (⊤ : CoPset) from fun _ _ => CoPset.mem_full)) $$ Hlaw with
        ⟨Hhkc, Ho, Ha, Hmo, Hpay⟩
      icases lock_of_obsInX γ P W Pk st' (if win then L' else Lb) $$ [$Ho $HoR $Hvr $Hdpd] with ⟨HW, HWR, Hvr, Hv, Hhkd, Hfkh⟩
      ihave HPr : Pr (rbData P st.S) $$ [HPr]
      · rw [← hrb]; iexact HPr
      ihave HWc := wq_join win W Qw $$ [$HW $HQw]
      ihave #HaccT := rbAcc_nil (hG := hG) γ (fun n _ v => v = bktOf st.S n) iprop(True) ⊤
      imodintro
      iapply HΦ
      isplitl [HY]
      · iexists st'.S; iframe HY; ileft; ipureintro; first | rfl | trivial | simp
      iframe HRr HWR HPr HWc
      unfold payOut
      simp only [Bool.true_eq_false, _root_.false_and, ↓reduceIte]
      isplitr
      · itrivial
      iunfold kpOut
      iexists st'.S, db, st'.nm, st'.R.reset, cm', wg'
      isplitr
      · ipureintro; exact ⟨Hs.2.2.1, Hs.2.2.2.1⟩
      iframe Hdb Hwr Hrtx Htok HRB Hcm Hcmm Hwg Hwgz
      isplitl [Htxf]
      · iexists tx'; iexact Htxf
      -- the resume: the new transactions, at the new generation's names `nm'`; (#92 2a-bis B3) the read
      -- transaction's fields back, the buffer as the stop left it or reset once more: `Rx.reset`
      iintro %db' %nm' %txw %txr %R2 %cm2 %wg2 %hR2 Hdb #Hbdb' Htxf Hwtx #Htxdbw Hrtx Hrd Hrs #Hisdb'
        HRB Hcm Hcmm Hwg Hwgz
      obtain ⟨Rx, hRx, rfl⟩ : ∃ Rx : RBuf, (Rx = st'.R ∨ Rx = st'.R.reset) ∧ R2 = Rx.reset := by
        rcases hR2 with rfl | rfl
        · exact ⟨st'.R, Or.inl rfl, rfl⟩
        · exact ⟨st'.R.reset, Or.inr rfl, rfl⟩
      ihave Hpre2 : (if win then thinV γ (vData P (st'.S, Rx.reset)) L'
          else thinV γ (vData P (st'.S, Rx.reset)) (vData P (st'.C, st'.R))) $$ [Hpre]
      · rw [(commit_final (tx' := tx') (cnt' := ⟨0, 0, 0, 0, false⟩) (Rx := Rx) HP Hwf rfl HWe Hs Hwf' (Or.inl rfl)
          (hRx := hRx)).2.2, hC, hR,
          setHw_C, setHw_R, setHw_S]
        iexact Hpre
      icases fkHalf_rd γ P st' (st'.S, Rx.reset)
        (fun f w h => fkOkRvG_of (fkOkG_commit (C' := st'.S) (tx' := tx') (cnt' := st'.cnt) (Rx := Rx) (Or.inl rfl) f w h))
        (okRvOf_commit (st := st') (Rx := Rx) (Or.inl rfl))
        (hkRdV_reset P st'.S Rx) $$ Hfkh with ⟨Hfkh, #Hfkr⟩
      ihave Hupd := trkSide_updR γ P st' (commitSt { st' with nm := nm' } st'.S txw ⟨0, 0, 0, 0, false⟩ Rx) (st'.C, st'.R)
        (st'.S, Rx.reset) false false [] (fun n _ v => v = bktOf st.S n) iprop(True) ⊤ CoPset.subseteq_top
        List.nodup_nil rfl rfl rfl
        (fun n hn hi _ => ⟨rfl, rvBkt_commit_idle (Rx := Rx) Hs Htk Hbg.2.2.2.2.2.2.2.2.2.2.1 Hwf' (Or.inl rfl) hn hi⟩)
        (fun _ _ => Or.inl rfl) (fun _ _ _ => rfl) HcwS' (fun _ _ _ => rfl) (fun n hn hRB => (rvBkt_reset_eq P st'.S Rx st'.R n).trans (HokC _ (Or.inl rfl) n hn hRB))
        $$ [Hhkd]
      · iframe Hhkd HaccT
      imod (rtRes_cm_closeX γ P rt st'.C st'.S st'.R win false txr cm2 wg2 Lb L'
        iprop(trkSide γ P (commitSt { st' with nm := nm' } st'.S txw ⟨0, 0, 0, 0, false⟩ Rx) ∗ iprop(True)) st.nm nm' Rx hRx) $$
        [$Hci $HrtX $Hvr $Hrvs $Hv $Hth $Hrtx $Hcm $Hcmm $Hwg $Hwgz $HRB $Hpre2 $Hupd $Hhkc Hrd Hrs]
        with ⟨Hrr, Hrvs, ⟨Hhkd, -⟩, Hv, HB⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        iframe Hrd Hrs; isplitr; · iexists db'; iexact Hisdb'
        iframe #
      ihave HB : (∃ rtx, rtPhB γ P rt rtx nm' (st'.S, Rx.reset)) $$ [HB]
      · iapply ite_false_ent; iexact HB
      -- the batch lock's names of the shared read transaction, to the new generation's
      imod ghostVar_update_halves (GF := GF) nm' γ.inm _ _ $$ Hinm1 Hinm2 with ⟨Hinm1, Hinm2⟩
      ihave Hfkh := fkHalf_mono γ P (st := st') (st' := { st' with nm := nm' }) (fun _ _ h => h) rfl rfl
        (fun _ h => h) $$ Hfkh
      ihave #Hbr2 := bufRc_mono (GF := GF) (st := st') (st' := { st' with nm := nm' }) (fun _ => Nat.le_refl _) $$ Hbr
      have hcg := commit_ghost (GF := GF) γ P (st.setHw true) { st' with nm := nm' } st'.S txw 0 u n w u0 _
        ⟨0, 0, 0, 0, false⟩ HWe Hp0 Hs Hwf Hbg (Or.inl rfl) Hdlc Htk Hwf' Rx hRx
      dsimp only at hcg
      imod hcg $$ [$Hpay $Ha $Hmo $Hus $Hopn $Hv $Hrvs $Hhkd $Hfkh $Hbr2] with ⟨%cnt', %Hcw, Hg, -⟩
      obtain ⟨hsw, hfo, hv⟩ := commit_final (st' := { st' with nm := nm' }) (tx' := txw) (cnt' := cnt') (Rx := Rx) HP Hwf Hcw HWe
        Hs Hwf' (Or.inl rfl) (hRx := hRx)
      imodintro
      iframe Hrr
      iexists (commitSt { st' with nm := nm' } st'.S txw cnt' Rx)
      iframe Hown Hg
      try unfold batchPhys
      simp only [commitSt_C, commitSt_R, commitSt_S, commitSt_W, commitSt_pend, commitSt_ndel, commitSt_tx, commitSt_nm]
      isplitl [Htxf Hpend Hdel HW Hhkf Hhk Hdb Hwtx Hmu HB HslB Hinm1 Hinm2]
      · iexists hk
        iframe
        iframe #
        iunfold rtBL
        icases HB with ⟨%x, HB⟩
        iexists x
        iframe Hinm2
        iunfold rtHeldBLN
        iexists rt, tmB
        iframe HB HslB Hinm1
        iframe #
      iframe HG'
      ipureintro
      exact ⟨hfo, hv, by simp [commitSt], Hs.2.2.2.1, by first | rfl | trivial⟩
    have hm0 : m = 0 := Classical.not_not.mp hm0
    subst hm0
    simp only [↓reduceIte, reduceIte, if_pos (rfl : (0 : Nat) = 0)]
    wp_apply (hBC γ P W Pk Pkh Pr Hk b t db st' true nc _ md false hA hMk) $$
        [Htxf Hpend Hwtx $Hdb $Htxdb $Hmu $Hopn Hsp HF $Hcert $Hdpd] as ⟨Hmu, Hdpd, Hres⟩
    · iframe #
      unfold btW
      simp only [Bool.false_eq_true, ↓reduceIte]
      iframe
      ipureintro; exact hSC
    icases Hres with (⟨%HA, -⟩ | ⟨%HB, Hdb, Hpend, %tx', Htxf, Hrest⟩)
    · first | exact HA.elim | exact absurd HA.2 (by decide)
    try wp_auto
    try simp only [Bool.false_eq_true, ↓reduceIte]
    -- (backend-snapshot B1) the stop's commit stopped the backend and took the commit invariant's half
    icases Hrest with ⟨#Hbs, ⟨%tg, #Htg, Hhalf⟩, HF⟩
    icases HF with ⟨Ho, HPr, HSv, -, HoR⟩
    -- (I-B; D67 step 1b) the commit moves the readers' committed hook keys to `S`, by the client's law, under
    -- `readTx`'s write lock and before the readers' state moves (the frame's inputs given back at `Pk`)
    ihave Ho := obsInX_gb γ P W Pk Pkh Sv st'.S (dlR P st'.dl) $$ [$Ho $HSv $Hgb]
    -- (D67 step 2) the frame: the stop, which refutes the fresh payment rights
    ihave #Hff : iprop(□ (bStopped γ ∗ ownToks γ.wb wbInit ∗ dghostVar γ.opn (DFrac.own (1 : Qp).half) false -∗ False)) $$ []
    · iintro !> H
      iapply stopped_fresh_false γ $$ H
    ihave Hlaw := Hhkl $$ %st.C %st'.S %(dlR P st'.dl) %(bStopped γ) Hhkc Ho Hbs Hff
    imod (fupd_mask_mono (show hkcMask ⊆ (⊤ : CoPset) from fun _ _ => CoPset.mem_full)) $$ Hlaw with ⟨Hhkc, Ho, -⟩
    icases lock_of_obsInX γ P W Pk st' (if win then L' else Lb) $$ [$Ho $HoR $Hvr $Hdpd] with ⟨HW, HWR, Hvr, Hv, Hhkd, Hfkh⟩
    ihave HPr : Pr (rbData P st.S) $$ [HPr]
    · rw [← hrb]; iexact HPr
    ihave Hpre2 : (if win then thinV γ (vData P (st'.S, st'.R.reset)) L'
        else thinV γ (vData P (st'.S, st'.R.reset)) (vData P (st'.C, st'.R))) $$ [Hpre]
    · rw [(commit_final (tx' := tx') (cnt' := ⟨0, 0, 0, 0, false⟩) HP Hwf rfl HWe Hs Hwf' (Or.inl rfl)).2.2, hC, hR,
        setHw_C, setHw_R, setHw_S]
      iexact Hpre
    icases fkHalf_rd γ P st' (st'.S, st'.R.reset)
      (fun f w h => fkOkRvG_of (fkOkG_commit (C' := st'.S) (tx' := tx') (cnt' := st'.cnt) (Or.inl rfl) f w h))
      (okRvOf_commit (st := st') (Or.inl rfl))
      (hkRdV_reset P st'.S st'.R) $$ Hfkh with ⟨Hfkh, #Hfkr⟩
    ihave Hupd := trkSide_updR γ P st' (commitSt st' st'.S tx' ⟨0, 0, 0, 0, false⟩) (st'.C, st'.R)
      (st'.S, st'.R.reset) false false Sc (fun n _ v => v = bktOf st.S n) Rr E hE Hsc.1 rfl rfl rfl
      (fun n hn hi _ => ⟨rfl, rvBkt_commit_idle Hs Htk Hbg.2.2.2.2.2.2.2.2.2.2.1 Hwf' (Or.inl rfl) hn hi⟩)
      (fun _ _ => Or.inl rfl) (fun _ _ _ => rfl) HcwS' (fun _ _ _ => rfl) (fun n hn hRB => HokC _ (Or.inl rfl) n hn hRB)
      $$ [$Hhkd $HRr $Hacc]
    imod (rtRes_cm_closeX γ P rt st'.C st'.S st'.R win true Loc.null cm' wg' Lb L'
      iprop(trkSide γ P (commitSt st' st'.S tx' ⟨0, 0, 0, 0, false⟩) ∗ Rr) st.nm st'.nm) $$
      [$Hci $HrtX $Hvr $Hrvs $Hv $Hth $Hrtx $Hcm $Hcmm $Hwg $Hwgz $HRB $Hpre2 $Hupd $Hhkc] with ⟨Hrr, -, ⟨Hhkd, HRr⟩, Hvq, -⟩
    · simp only [↓reduceIte]
      iframe Hbs Hfkr
    imodintro
    iapply HΦ
    ihave HWc := wq_join win W Qw $$ [$HW $HQw]
    isplitl [HY]
    · iexists st'.S; iframe HY; ileft; ipureintro; first | rfl | trivial | simp
    iframe Hrr HWR HPr HRr HWc
    unfold payOut
    simp only [Bool.true_eq_false, _root_.false_and, ↓reduceIte]
    iframe Hown Hbs Hpend Htok
    -- (R2b-3c part 2) the database, and the lock's ghost shares at the committed data; (G1 (β)) at the tag
    iexists tg
    iframe Htg
    iunfold bDBOutGM
    iunfold bDBOutGX
    iexists db, st'.S
    iframe Hbdb Hhalf
    isplitl [Hdb]
    · unfold ownDB; iexists st'.nm; iexact Hdb
    unfold bStopG fkHalf fkHalfF
    icases Hfkh with ⟨⟨-, Hfkd, Hdls⟩, -⟩
    iunfold trkSide at Hhkd
    icases Hhkd with ⟨Hhkd, -⟩
    ihave Hhkd := trkHalf_mono γ P _ _ (fun _ => True) (fun _ _ => trivial) $$ Hhkd
    ihave Hhkd := (show trkHalf (GF := GF) γ P (commitSt st' st'.S tx' ⟨0, 0, 0, 0, false⟩).S ⊢
      trkHalf γ P st'.S from .rfl) $$ Hhkd
    iframe Hhkd Hfkd
    isplitl [Hvq Hdls]
    · iexists _, _
      rw [← vData_reset P st'.S st'.R]
      iframe Hvq Hdls
      -- (2026-11-07, the stop image) the quarter's agreement with the deleted entries
      ipureintro; rw [vData_reset P st'.S st'.R]; exact dlVd_of_dlsOk Hdlc.2
    iexists _
    iexact Hfkr

theorem backend.batchTxBuffered.unsafeCommit.wp_proofG
    (hRollback : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.Tx.Rollback.spec (GF := GF) (hG := hG))
    (hReset : backend.readTx.reset.spec (GF := GF) (hG := hG))
    (hBC : backend.batchTx.commit.specG (GF := GF) (hG := hG))
    (hBegin : backend.backend.begin.spec (GF := GF) (hG := hG)) :
    backend.batchTxBuffered.unsafeCommit.specG (GF := GF) (hG := hG) :=
  fun G => unsafeCommit_coreG G hRollback hReset (hBC G) hBegin

theorem backend.batchTxBuffered.unsafeCommit.wp_proof
    (hRollback : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.Tx.Rollback.spec (GF := GF) (hG := hG))
    (hReset : backend.readTx.reset.spec (GF := GF) (hG := hG))
    (hBC : backend.batchTx.commit.spec (GF := GF) (hG := hG))
    (hBegin : backend.backend.begin.spec (GF := GF) (hG := hG)) :
    backend.batchTxBuffered.unsafeCommit.spec (GF := GF) (hG := hG) := by
  intro γ P W Pk Pkh Sv Pr Hk b t rt st win stop m u X Y L' c Sc Rr E nc Qw hE hm
  iintro %Φ ⟨#Hpkg, #HbS, #Ht, #Hrt, Hl, HWR, HPr, Hrr, %Hc, Hpre, %Hdlw, %Hhw0, Hpay, HX, #Hrq, %Hsc, HRr, #Hacc, #Hlb, HWc⟩ HΦ
  iapply (unsafeCommit_coreG (fun _ => iprop(True)) hRollback hReset
      (fun γ P W Pk Pkh Pr Hk b t db st stop n F md kp hArm hMk => by
        iintro %Ψ ⟨#Hp, #Hb, #Hcm, #Htg, #Ht, Hw, Hown, #Htd, Hmu, Hopn, Hsp, Hct, #Hfk, Hdp, %hsc⟩ HΨ
        iapply (hBC γ P W Pk Pkh Pr Hk b t db st stop n F md kp hArm hMk) $$ [Hw Hown Hmu Hopn Hsp Hct Hdp] HΨ
        iframe Hp Hcm Htg Ht Hw Hown Htd Hmu Hopn Hsp Hct Hfk Hdp
        isplitr
        · iapply isBackendG_release (fun _ => iprop(True)) $$ Hb; iintro !> %_; itrivial
        · ipureintro; exact hsc)
      hBegin γ P W Pk Pkh Sv Pr Hk b t rt st win stop m u X Y L' c Sc Rr E nc Qw hE hm)
    $$ [Hl HWR HPr Hrr Hpre Hpay HX HRr HWc]
  · iframe Hpkg Ht Hrt Hl HWR HPr Hrr Hpre Hpay HX HRr Hacc Hlb HWc
    isplitr
    · iapply isBackendSG_of_true $$ HbS
    isplitr
    · ipureintro; exact Hc
    isplitr
    · ipureintro; exact Hdlw
    isplitr
    · ipureintro; exact Hhw0
    isplitr
    · iapply commitReqDG_of_true $$ Hrq
    ipureintro; exact Hsc
  inext
  iintro ⟨HY, HRr, Hrr, HWR, HPr, Hpo, Hpost, Hcnt⟩
  iapply HΦ
  iframe HY HRr Hrr HWR HPr Hpo Hcnt
  cases stop
  · simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hpost with ⟨%st', %db, Hown, Hph, Hg, -, %Hfin⟩
    iexists st', db; iframe Hown Hph Hg; ipureintro; exact Hfin
  · simp only [↓reduceIte]
    iexact Hpost

end proof

end EtcdGrove
end Perennial

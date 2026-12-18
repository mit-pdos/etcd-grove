/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/batchTxBuffered__Commit.lean`.
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__CommitObs
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTx__lock
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__commit
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTx__Unlock
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.CommitLemmas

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

theorem backend.batchTxBuffered.Commit.wp_proofObs
    (hlock : backend.batchTx.lock.spec (GF := GF) (hG := hG))
    (hC : backend.batchTxBuffered.commit.spec (GF := GF) (hG := hG))
    (hBU : backend.batchTx.Unlock.spec (GF := GF) (hG := hG)) :
    backend.batchTxBuffered.Commit.specObs (GF := GF) (hG := hG) := by
  intro γ P W Pk Pkh Sv Pr Hk b t qo X Y Q n
  wp_start as ⟨#HbS, #Ht, Ho, Htok, HX, #Hrq, Hcb, #Hlb⟩
  ihave #Hb := isBackendS_isBackend γ P W Pk Pkh Sv b Pr $$ HbS
  unfold bOpen
  icases Ho with ⟨Ho, Hcls⟩
  icases isBackend_b γ P W Pk b Pr $$ Hb with
    ⟨%t2, %rt, %db1, %lg2, #Ht2, #Hrt, #-, #-, #Hmi, #-, #-, #Hrg, #-, #-, #Hci, %HP⟩
  wp_auto
  wp_method_call
  wp_call
  wp_apply (hlock γ P W Pk Pr b t qo.half) $$ [$Ho] as ⟨%st, Hl, %Hfo, ⟨HWv, HWR, HPr⟩, Ho⟩
  · iframe #
  ihave Hl := batchLocked_W γ P b st $$ Hl
  ihave #Hacc0 := rbAcc_nil (hG := hG) γ (fun n _ v => v = bktOf st.S n) iprop(True) ⊤
  wp_apply (hC γ P W Pk Pkh Sv Pr Hk b t rt st false false 0 0 X Y (vData P (st.C, st.R)) false [] iprop(True) ⊤ n iprop(True)
      CoPset.subseteq_top (fun h => absurd h (by decide))) $$ [$Hl $HWR $HPr Htok $HX HWv] as ⟨HY, -, HWR, HPr, -, Hpost, Hcnt⟩
  · iframe #
    isplitr
    · ipureintro
      exact ⟨room_of_freeOk HP Hfo.1, Hfo.2, Hfo.1.2.2.2.1, fun n hn => Or.inl (Hfo.1.2.2.2.2.2 n hn)⟩
    isplitr
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [vData_free P st Hfo.1.1 Hfo.1.2.2.1 Hfo.1.2.2.2.1]
      iapply thinV_refl
    isplitr
    · ipureintro; intro h; cases h
    isplitr
    · ipureintro; exact Hfo.1.2.2.2.2.1
    unfold payIn
    rw [ite_eq_right (by decide), ite_eq_left rfl]
    iframe Htok
    isplitr
    · ipureintro; exact ⟨List.nodup_nil, Or.inl rfl⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe
    try iframe #
  try simp only [Bool.false_eq_true, ↓reduceIte]
  icases HY with ⟨%D, HY, (%Hf | #Hsyn)⟩
  · exact absurd Hf (by decide)
  ihave HYD : iprop(∃ D : Data, Y D ∗ bSynced γ D) $$ [HY]
  · iexists D; iframe HY Hsyn
  icases Hcnt with ⟨#Hlb', HWv⟩
  icases Hpost with ⟨%st2, %db2, Hown, Hph2, Hg2, %Hfin⟩
  have hSC := sessWf_pendC Hfin.1.1 Hfin.2.2.1
  ihave Ho' : bOpen γ qo $$ [Ho Hcls]
  · iunfold bOpen; iframe Ho Hcls
  ihave HPr' : Pr (rbData P st2.S) $$ [HPr]
  · rw [Hfin.2.2.2]; iexact HPr
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  iunfold batchSyncObs at Hcb
  imod Hcb $$ %st2 %t %db2 %(And.intro Hfin.1 hSC) Hph2 Hg2 HWv HWR HPr' Ho' Hnc with
    ⟨Hph2, Hg2, HWv, HWR, HPr', Ho', Hnc, HQ⟩
  imodintro
  iframe Hnc
  iunfold bOpen at Ho'
  icases Ho' with ⟨Ho, Hcls⟩
  wp_method_call
  wp_call
  unfold batchPhys
  icases Hph2 with ⟨%hk, Htxf, Hpend, Hdel, HW, Hhkf, Hhk, Hdb, Hwtx, #Htxdb, Hmu⟩
  rw [Hfin.2.2.1]
  wp_auto
  wp_apply (hBU γ P W Pk Pr b t) $$ [$Hown Htxf Hpend Hdel HW Hhkf Hhk Hdb Hwtx Hmu Hg2 HWv HWR HPr']
  · iframe #
    ileft
    iexists st2, db2
    iframe HWv HWR HPr' Hg2
    isplitl
    · unfold batchPhys
      iexists hk
      rw [Hfin.2.2.1]
      iframe
      iframe #
    · ipureintro
      exact Hfin.1
  iapply HΦ
  iframe
  iframe #

theorem backend.batchTxBuffered.Commit.wp_proofCnt
    (hlock : backend.batchTx.lock.spec (GF := GF) (hG := hG))
    (hC : backend.batchTxBuffered.commit.spec (GF := GF) (hG := hG))
    (hBU : backend.batchTx.Unlock.spec (GF := GF) (hG := hG)) :
    backend.batchTxBuffered.Commit.specCnt (GF := GF) (hG := hG) := by
  intro γ P W Pk Pkh Sv Pr Hk b t qo X Y n
  wp_start_folded as ⟨#Hb, #Ht, Ho, Htok, HX, #Hrq, #Hlb⟩
  wp_apply (backend.batchTxBuffered.Commit.wp_proofObs hlock hC hBU γ P W Pk Pkh Sv Pr Hk b t qo X Y iprop(True) n)
    $$ [$Ho $Htok $HX] as ⟨Ho, -, HY, #Hlb'⟩
  · iframe #
    iunfold batchSyncObs
    iintro %st %t' %db %_ Hph Hg HW HPk HPr Ho Hnc
    imodintro
    iframe
  iapply HΦ
  iframe Ho HY Hlb'

/-- `Commit.spec`, from `Commit.specCnt` at the trivial lower bound. -/
theorem backend.batchTxBuffered.Commit.wp_proof
    (hlock : backend.batchTx.lock.spec (GF := GF) (hG := hG))
    (hC : backend.batchTxBuffered.commit.spec (GF := GF) (hG := hG))
    (hBU : backend.batchTx.Unlock.spec (GF := GF) (hG := hG)) :
    backend.batchTxBuffered.Commit.spec (GF := GF) (hG := hG) := by
  intro γ P W Pk Pkh Sv Pr Hk b t qo X Y
  wp_start_folded as ⟨#Hb, #Ht, Ho, Htok, HX, #Hrq⟩
  ihave #Hlb := backend.cntLb_zero (GF := GF) γ
  wp_apply (backend.batchTxBuffered.Commit.wp_proofCnt hlock hC hBU γ P W Pk Pkh Sv Pr Hk b t qo X Y 0)
      $$ [$Ho $Htok $HX] as ⟨Ho, HY, -⟩
  · iframe #
  iapply HΦ
  iframe Ho HY

end proof

end EtcdGrove
end Perennial

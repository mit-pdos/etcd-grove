/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/batchTxBuffered__Commit.lean`.
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__Commit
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

theorem backend.batchTxBuffered.Commit.wp_proofCntM (md : BMode hlc GF)
    (hlock : backend.batchTx.lock.specM (GF := GF) (hG := hG) md)
    (hC : backend.batchTxBuffered.commit.specM (GF := GF) (hG := hG) md)
    (hBU : backend.batchTx.Unlock.specM (GF := GF) (hG := hG) md) :
    backend.batchTxBuffered.Commit.specCntM (GF := GF) (hG := hG) md := by
  intro γ P W Pk b t qo X Y n
  wp_start as ⟨#Hb, #Ht, Ho, Htok, HX, #Hrq, #Hlb⟩
  unfold bOpen
  icases Ho with ⟨Ho, Hcls⟩
  icases isBackend_b γ P W Pk b $$ Hb with
    ⟨%t2, %rt, %db1, %lg2, #Ht2, #Hrt, #-, #-, #Hmi, #-, #-, #Hrg, #-, #-, #Hci, %HP⟩
  wp_auto
  wp_method_call
  wp_call
  wp_apply (hlock γ P W Pk b t qo.half) $$ [$Ho] as ⟨%st, Hl, %Hfo, ⟨HWv, HWR⟩, Ho⟩
  · iframe #
  ihave Hl := batchLocked_W γ P b st $$ Hl
  ihave #Hacc0 := rbAcc_nil (hG := hG) γ (fun n _ v => v = bktOf st.S n) iprop(True) ⊤
  wp_apply (hC γ P W Pk b t rt st false false 0 0 X Y (vData P (st.C, st.R)) false [] iprop(True) ⊤ n iprop(True)
      CoPset.subseteq_top) $$ [$Hl $HWR Htok $HX HWv] as ⟨HY, -, HWR, -, Hpost, Hcnt⟩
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
    rw [if_neg (by decide), if_pos rfl]
    iframe Htok
    isplitr
    · ipureintro; exact ⟨List.nodup_nil, Or.inl rfl⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe
    try iframe #
  try simp only [Bool.false_eq_true, ↓reduceIte]
  icases Hcnt with ⟨#Hlb', HWv⟩
  icases Hpost with ⟨%st2, %db2, Hown, Hph2, Hg2, %Hfin, -⟩
  wp_method_call
  wp_call
  unfold batchPhys
  icases Hph2 with ⟨%hk, Htxf, Hpend, Hdel, HW, Hhkf, Hhk, Hdb, Hwtx, #Htxdb, Hmu⟩
  rw [Hfin.2.2.1]
  wp_auto
  wp_apply (hBU γ P W Pk b t) $$ [$Hown Htxf Hpend Hdel HW Hhkf Hhk Hdb Hwtx Hmu Hg2 HWv HWR]
  · iframe #
    ileft
    iexists st2, db2
    iframe HWv HWR Hg2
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

/-- The plain instance (G1). -/
theorem backend.batchTxBuffered.Commit.wp_proofCnt
    (hlock : backend.batchTx.lock.spec (GF := GF) (hG := hG))
    (hC : backend.batchTxBuffered.commit.spec (GF := GF) (hG := hG))
    (hBU : backend.batchTx.Unlock.spec (GF := GF) (hG := hG)) :
    backend.batchTxBuffered.Commit.specCnt (GF := GF) (hG := hG) := by
  have hlock' : backend.batchTx.lock.specM (GF := GF) (hG := hG) .plain := by
    simpa only [backend.batchTx.lock.specM, backend.batchTx.lock.spec, stopOutM, bDBOutM, bDBOut, bDBOutGM, bDBOutGX, bDBOutG] using hlock
  have hC' : backend.batchTxBuffered.commit.specM (GF := GF) (hG := hG) .plain := by
    simpa only [backend.batchTxBuffered.commit.specM, backend.batchTxBuffered.commit.spec, stopOutM, bDBOutM, bDBOut, bDBOutGM, bDBOutGX, bDBOutG] using hC
  have hBU' : backend.batchTx.Unlock.specM (GF := GF) (hG := hG) .plain := by
    simpa only [backend.batchTx.Unlock.specM, backend.batchTx.Unlock.spec, stopOutM, bDBOutM, bDBOut, bDBOutGM, bDBOutGX, bDBOutG] using hBU
  have h := backend.batchTxBuffered.Commit.wp_proofCntM (GF := GF) (hG := hG) .plain hlock' hC' hBU'
  simpa only [backend.batchTxBuffered.Commit.specCntM, backend.batchTxBuffered.Commit.specCnt, stopOutM, bDBOutM, bDBOut, bDBOutGM, bDBOutGX, bDBOutG] using h

/-- `Commit.spec`, from `Commit.specCnt` at the trivial lower bound. -/
theorem backend.batchTxBuffered.Commit.wp_proofM (md : BMode hlc GF)
    (hlock : backend.batchTx.lock.specM (GF := GF) (hG := hG) md)
    (hC : backend.batchTxBuffered.commit.specM (GF := GF) (hG := hG) md)
    (hBU : backend.batchTx.Unlock.specM (GF := GF) (hG := hG) md) :
    backend.batchTxBuffered.Commit.specM (GF := GF) (hG := hG) md := by
  intro γ P W Pk b t qo X Y
  wp_start_folded as ⟨#Hb, #Ht, Ho, Htok, HX, #Hrq⟩
  ihave #Hlb := backend.cntLb_zero (GF := GF) γ
  wp_apply (backend.batchTxBuffered.Commit.wp_proofCntM md hlock hC hBU γ P W Pk b t qo X Y 0)
      $$ [$Ho $Htok $HX] as ⟨Ho, HY, -⟩
  · iframe #
  iapply HΦ
  iframe Ho HY

/-- The plain instance (G1). -/
theorem backend.batchTxBuffered.Commit.wp_proof
    (hlock : backend.batchTx.lock.spec (GF := GF) (hG := hG))
    (hC : backend.batchTxBuffered.commit.spec (GF := GF) (hG := hG))
    (hBU : backend.batchTx.Unlock.spec (GF := GF) (hG := hG)) :
    backend.batchTxBuffered.Commit.spec (GF := GF) (hG := hG) := by
  have hlock' : backend.batchTx.lock.specM (GF := GF) (hG := hG) .plain := by
    simpa only [backend.batchTx.lock.specM, backend.batchTx.lock.spec, stopOutM, bDBOutM, bDBOut, bDBOutGM, bDBOutGX, bDBOutG] using hlock
  have hC' : backend.batchTxBuffered.commit.specM (GF := GF) (hG := hG) .plain := by
    simpa only [backend.batchTxBuffered.commit.specM, backend.batchTxBuffered.commit.spec, stopOutM, bDBOutM, bDBOut, bDBOutGM, bDBOutGX, bDBOutG] using hC
  have hBU' : backend.batchTx.Unlock.specM (GF := GF) (hG := hG) .plain := by
    simpa only [backend.batchTx.Unlock.specM, backend.batchTx.Unlock.spec, stopOutM, bDBOutM, bDBOut, bDBOutGM, bDBOutGX, bDBOutG] using hBU
  have h := backend.batchTxBuffered.Commit.wp_proofM (GF := GF) (hG := hG) .plain hlock' hC' hBU'
  simpa only [backend.batchTxBuffered.Commit.specM, backend.batchTxBuffered.Commit.spec, stopOutM, bDBOutM, bDBOut, bDBOutGM, bDBOutGX, bDBOutG] using h

end proof

end EtcdGrove
end Perennial

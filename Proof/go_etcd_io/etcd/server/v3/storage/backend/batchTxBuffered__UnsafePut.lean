/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/batchTxBuffered__UnsafePut.lean`.
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__UnsafePut
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTx__UnsafePut
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.txWriteBuffer__put
public import Proof.ReceiptTactics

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
variable [go_etcd_io.bbolt.Assumptions] [go_uber_org.zap.Assumptions]

theorem backend.batchTxBuffered.UnsafePut.wp_proofM (md : BMode hlc GF)
    (hBT : backend.batchTx.UnsafePut.specM (GF := GF) (hG := hG) md)
    (hBuf : backend.txWriteBuffer.put.spec (GF := GF) (hG := hG)) :
    backend.batchTxBuffered.UnsafePut.specM (GF := GF) (hG := hG) md := by
  intro γ P W Pk b t st bk bi key value kb vb Hhas Hk0 Hk1 Hp Hsb Hfv c k Hkc
  wp_start as ⟨#Hb, #Ht, Hl, #Hbk, #Hkey, #Hval, Hhkp, Hrbp, Hfkp⟩
  icases isBackend_bt γ P W Pk b t $$ [Hb Ht] with
    ⟨%db0, %lg, %h, #Hbe, #Hlg, #Hlgn, #Hlim, #Hh, #Hhs, #Hm, #Hdb, %HP⟩
  · iframe #
  unfold batchLocked batchLockedAt batchPhys
  icases Hl with ⟨%t', %db, #Ht', Hown, ⟨%hk, Htxf, Hpend, Hdel, HW, Hhkf, Hhk, Hdb', Hwtx, #Htxdb, Hmu⟩,
    Hg, %Hwf⟩
  icombine Ht Ht' gives %Heq
  subst Heq
  wp_auto
  wp_apply +noauto (hBT γ P W Pk b t st bk bi key value kb vb DFrac.discard Hk0 Hk1)
    $$ [Htxf Hpend Hwtx] as ⟨%Hkv, Hw, -⟩
  · iframe #
    unfold btW
    iframe
  unfold btW
  icases Hw with ⟨Htxf, Hpend, Hwtx⟩
  ihave %Hbb := batchGhostAt_bound γ P st false HP Hwf c $$ Hg
  have Hlen : (bkOf st.W.bks bi.id).length < bufBound := by have := Hbb bi.id; omega
  -- (step 2 of `notes/step-bounds-plan.md`, 2026-11-22) the new entry paid by this put's own step:
  -- the buffers' receipt `⧖ m`, raised at the write buffer's `put` resolution
  icases batchGhostAt_bufRc γ P st false c $$ Hg with ⟨Hg, #Hbr⟩
  iunfold bufRc at Hbr
  icases Hbr with ⟨%m, #Hm, %Hfit, %Hrb⟩
  wp_raise_receipt Hm
  ihave #Hbr' := bufRc_grow (st := st) (st' := st.put bi kb vb false k) m rfl
    (fun i => put_W_le st bi kb vb false i) Hfit Hrb $$ Hm
  imod batchGhost_step_put γ P (st := st) (st' := (st.put bi kb vb false k)) rfl rfl rfl
    (pend_succ_nat Hwf Hp) (fun i => put_W_le st bi kb vb false i) bi.name kb
    (hkData_put_other st bi kb vb false) (rbData_put_other st bi kb vb false)
    (fun hk => fkOkG_put false HP Hhas hk) (fun hk => fkOkG_putFk false HP Hhas (Hfv hk)) (fun hk => fkVals_put false hk)
    (fun _ => ⟨bi.id, Hhas⟩) (BSess.put_S_other st bi kb vb false) rfl
    (trkOk_putS HP Hwf Hhas kb vb false) (fun L _ hd => dlsW_step (dlsS_put false (fun h1 _ => (Hsb h1).2))
      (dlsOk_put false (fun h1 _ => (Hsb h1).2)) rfl rfl hd) (fun m hm => tkSet_ne _ _ hm)
    k c (fun m hm => by cases k <;> simp [BSess.put, cwAdd, hm]) (fun h => by subst h; rfl)
    (fun h _ => by subst h; right; simp [BSess.put, cwAdd]) (fun h => by subst h; revert Hkc; cases c <;> decide)
    $$ Hbr' Hg Hhkp Hrbp Hfkp
    with ⟨Hg, Hhkp, Hrbp, Hfkp⟩
  wp_apply (hBuf (wbOf t) st.W bk bi key value kb vb Hlen) $$ [$HW] as HW
  · iframe #
  iapply HΦ
  iframe Hhkp Hrbp Hfkp
  iexists t, db
  iframe Ht' Hown
  iframe Hg
  isplitl
  · iexists hk
    simp only [BSess.put, BSess.del, BSess.create, BSess.delBucket]
    iframe
    iframe #
  · ipureintro
    exact sessWf_put HP Hwf Hhas (by simp) Hp (fun h => (Hsb h).1)

/-- The plain instance (G1). -/
theorem backend.batchTxBuffered.UnsafePut.wp_proof
    (hBT : backend.batchTx.UnsafePut.spec (GF := GF) (hG := hG))
    (hBuf : backend.txWriteBuffer.put.spec (GF := GF) (hG := hG)) :
    backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG) := by
  have hBT' : backend.batchTx.UnsafePut.specM (GF := GF) (hG := hG) .plain := by
    simpa only [backend.batchTx.UnsafePut.specM, backend.batchTx.UnsafePut.spec, stopOutM, bDBOutM, bDBOut, bDBOutGM, bDBOutGX, bDBOutG] using hBT
  have h := backend.batchTxBuffered.UnsafePut.wp_proofM (GF := GF) (hG := hG) .plain hBT' hBuf
  simpa only [backend.batchTxBuffered.UnsafePut.specM, backend.batchTxBuffered.UnsafePut.spec, stopOutM, bDBOutM, bDBOut, bDBOutGM, bDBOutGX, bDBOutG] using h

end proof

end EtcdGrove
end Perennial

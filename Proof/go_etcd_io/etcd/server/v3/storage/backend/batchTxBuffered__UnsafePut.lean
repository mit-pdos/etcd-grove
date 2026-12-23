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

theorem backend.batchTxBuffered.UnsafePut.wp_proofCell (secured : Bool)
    (hBT : backend.batchTx.UnsafePut.spec (GF := GF) (hG := hG))
    (hBuf : backend.txWriteBuffer.put.spec (GF := GF) (hG := hG)) :
    backend.batchTxBuffered.UnsafePut.specCell (GF := GF) (hG := hG) secured := by
  intro γ P W Pk Pr b t st bk bi key value kb vb Hhas Hk0 Hk1 Hp Hsb Hfv Hhv Hhw c k Hkc
  wp_start as ⟨#Hb, #Ht, Hl, #Hbk, #Hkey, #Hval, Hhkp, Hrbp, Hfkp⟩
  icases isBackend_bt γ P W Pk b t Pr $$ [Hb Ht] with
    ⟨%db0, %lg, %h, %Pkh, %Sv, %HkC, #Hbe, #Hlg, #Hlgn, #Hlim, #Hh, #Hhs, #-, #Hm, #Hdb, %HP⟩
  · iframe #
  unfold batchLocked batchLockedAt batchPhys
  icases Hl with ⟨%t', %db, #Ht', Hown, ⟨%hk, Htxf, Hpend, Hdel, HW, Hhkf, Hhk, Hdb', Hwtx, #Htxdb, Hmu⟩,
    Hg, %Hwf⟩
  icombine Ht Ht' gives %Heq
  subst Heq
  wp_auto
  wp_apply +noauto (hBT γ P W Pk Pr b t st bk bi key value kb vb DFrac.discard Hk0 Hk1)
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
  imod batchGhost_step_put (secured := secured) γ P (st := st) (st' := (st.put bi kb vb false k)) rfl rfl rfl
    (pend_succ_nat Hwf Hp) (fun i => put_W_le st bi kb vb false i) bi.name kb
    (hkData_put_other st bi kb vb false) (rbData_put_other st bi kb vb false)
    (fun hk => fkOkG_put false HP Hhas hk (fun h => (Hsb h).2.2) Hhv)
    (fun hk => fkOkG_putFk false HP Hhas (Hfv hk) (fun h => (Hsb h).2.2) Hhv) (fun hk => fkVals_put false hk)
    (fun _ => ⟨bi.id, Hhas⟩) (BSess.put_S_other st bi kb vb false) rfl
    (trkOk_putS HP Hwf Hhas kb vb false) (fun L _ hd => dlsW_step (dlsS_put false (fun h1 _ => (Hsb h1).2.1))
      (dlsOk_put false (fun h1 _ => (Hsb h1).2.1)) rfl rfl hd) (fun m hm => tkSet_ne _ _ hm)
    k c (fun m hm => by cases k <;> simp [BSess.put, cwAdd, hm]) (fun h => by subst h; rfl)
    (fun h _ => by subst h; right; simp [BSess.put, cwAdd]) (fun h => by subst h; revert Hkc; cases c <;> decide)
    $$ Hbr' Hg Hhkp Hrbp Hfkp
    with ⟨Hg, Hhkp, Hrbp, Hfkp⟩
  wp_apply (hBuf (wbOf t) st.W bk bi key value kb vb Hlen) $$ [$HW] as HW
  · iframe #
  iapply HΦ
  isplitr
  · ipureintro; exact Hkv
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
    exact sessWf_put HP Hwf Hhas (by simp) Hp (fun h => (Hsb h).1) Hhw

theorem backend.batchTxBuffered.UnsafePut.wp_proof
    (hBT : backend.batchTx.UnsafePut.spec (GF := GF) (hG := hG))
    (hBuf : backend.txWriteBuffer.put.spec (GF := GF) (hG := hG)) :
    backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG) :=
  backend.batchTxBuffered.UnsafePut.wp_proofCell false hBT hBuf

end proof

end EtcdGrove
end Perennial

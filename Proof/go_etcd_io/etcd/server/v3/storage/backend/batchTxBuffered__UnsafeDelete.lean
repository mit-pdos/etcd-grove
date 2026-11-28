/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/batchTxBuffered__UnsafeDelete.lean`.
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__UnsafeDelete
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTx__UnsafeDelete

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

theorem backend.batchTxBuffered.UnsafeDelete.wp_proofM (md : BMode hlc GF)
    (hBT : backend.batchTx.UnsafeDelete.specM (GF := GF) (hG := hG) md) :
    backend.batchTxBuffered.UnsafeDelete.specM (GF := GF) (hG := hG) md := by
  intro γ P W Pk b t st bk bi key kb dk own Hhas Hp Hhk Hfk Hsb c k Hkc
  wp_start as ⟨#Hb, #Ht, Hl, #Hbk, Hkey, Hrbp, Hdlp⟩
  icases isBackend_bt γ P W Pk b t $$ [Hb Ht] with
    ⟨%db0, %lg, %h, #Hbe, #Hlg, #Hlgn, #Hlim, #Hh, #Hhs, #Hm, #Hdb, %HP⟩
  · iframe #
  unfold batchLocked batchLockedAt batchPhys
  icases Hl with ⟨%t', %db, #Ht', Hown, ⟨%hk, Htxf, Hpend, Hdel, HW, Hhkf, Hhk, Hdb', Hwtx, #Htxdb, Hmu⟩,
    Hg, %Hwf⟩
  icombine Ht Ht' gives %Heq
  subst Heq
  wp_auto
  icases batchGhostAt_bufRc γ P st false c $$ Hg with ⟨Hg, #Hbr⟩
  ihave #Hbr' := bufRc_congr (st := st) (st' := (st.del bi kb k)) rfl rfl $$ Hbr
  imod batchGhost_step_dl γ P (st := st) (st' := (st.del bi kb k)) rfl rfl rfl
    (pend_succ_nat Hwf Hp) (fun i => by simp [BSess.del, BSess.create, BSess.delBucket])
    bi.name (hkData_del st bi kb Hhk)
    (rbData_del_other st bi kb) (fkOkG_del Hfk) (fkVals_del Hfk) (fun _ => ⟨bi.id, Hhas⟩)
    (BSess.del_S_other st bi kb) (fun h => dlR_del_other P st bi kb (Or.inl h))
    (trkOk_delS Hwf bi kb) (fun L hsub hd => dlsW_step dlsS_del (dlsOk_del (fun h1 _ hs => by
      have := Hsb h1 hs
      cases hq : (vData P (st.C, st.R)).lookup (bi.name, kb) with
      | none => exact absurd hq this
      | some v => rw [hsub _ v hq]; simp)) rfl rfl hd) (fun m hm => tkSet_ne _ _ hm)
    k c (fun m hm => by cases k <;> simp [BSess.del, cwAdd, hm]) (fun h => by subst h; rfl)
    (fun h _ => by subst h; right; simp [BSess.del, cwAdd]) (fun h => by subst h; revert Hkc; cases c <;> decide)
    $$ Hbr' Hg Hrbp Hdlp with ⟨Hg, Hrbp, Hdlp⟩
  wp_apply (hBT γ P W Pk b t st bk bi key kb dk own) $$ [Htxf Hpend Hwtx $Hkey] as ⟨Hw, Hkey⟩
  · iframe #
    unfold btW
    iframe
  unfold btW
  icases Hw with ⟨Htxf, Hpend, Hwtx⟩
  iapply HΦ
  iframe Hrbp Hdlp
  iframe Hkey
  iexists t, db
  iframe Ht' Hown
  iframe Hg
  isplitl
  · iexists hk
    simp only [BSess.put, BSess.del, BSess.create, BSess.delBucket]
    iframe
    iframe #
  · ipureintro
    exact sessWf_del Hwf Hp

/-- The plain instance (G1). -/
theorem backend.batchTxBuffered.UnsafeDelete.wp_proof
    (hBT : backend.batchTx.UnsafeDelete.spec (GF := GF) (hG := hG)) :
    backend.batchTxBuffered.UnsafeDelete.spec (GF := GF) (hG := hG) := by
  have hBT' : backend.batchTx.UnsafeDelete.specM (GF := GF) (hG := hG) .plain := by
    simpa only [backend.batchTx.UnsafeDelete.specM, backend.batchTx.UnsafeDelete.spec, stopOutM, bDBOutM, bDBOut, bDBOutGM, bDBOutGX, bDBOutG] using hBT
  have h := backend.batchTxBuffered.UnsafeDelete.wp_proofM (GF := GF) (hG := hG) .plain hBT'
  simpa only [backend.batchTxBuffered.UnsafeDelete.specM, backend.batchTxBuffered.UnsafeDelete.spec, stopOutM, bDBOutM, bDBOut, bDBOutGM, bDBOutGX, bDBOutG] using h

end proof

end EtcdGrove
end Perennial

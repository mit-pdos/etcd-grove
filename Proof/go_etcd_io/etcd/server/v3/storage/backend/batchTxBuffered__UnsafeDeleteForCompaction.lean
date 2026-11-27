/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/batchTxBuffered__UnsafeDeleteForCompaction.lean`
(etcd-io/etcd#21982). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__UnsafeDeleteForCompaction
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTx__UnsafeDeleteForCompaction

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

/-- The deleted entries a compaction delete adds: its key's, if any. -/
theorem dlR_delC_new (P : BParams) (st : BSess) (bi : BucketInfo) (kb : GoString) (nk : GoString × GoString)
    (h1 : (dlR P (st.delC bi kb).dl).lookup nk ≠ none) (h2 : (dlR P st.dl).lookup nk = none) :
    nk = (bi.name, kb) := by
  by_cases hne : nk = (bi.name, kb)
  · exact hne
  · exfalso
    apply h1
    rw [show (st.delC bi kb).dl = (st.del bi kb).dl from rfl, dlR_lookup, del_dl_lookup]
    rw [dlR_lookup] at h2
    simp only [hne, ↓reduceIte]
    exact h2

theorem backend.batchTxBuffered.UnsafeDeleteForCompaction.wp_proof
    (hBT : backend.batchTx.UnsafeDeleteForCompaction.spec (GF := GF) (hG := hG)) :
    backend.batchTxBuffered.UnsafeDeleteForCompaction.spec (GF := GF) (hG := hG) := by
  intro γ P W Pk b t st bk bi key kb dk own Hhas Hp Hhk Hfk HSB HRB HWe Hsb
  wp_start as ⟨#Hb, #Ht, Hl, #Hbk, Hkey, Hdlp, #Hreg⟩
  icases isBackend_bt γ P W Pk b t $$ [Hb Ht] with
    ⟨%db0, %lg, %h, #Hbe, #Hlg, #Hlgn, #Hlim, #Hh, #Hhs, #Hm, #Hdb, %HP⟩
  · iframe #
  unfold batchLocked batchLockedAt batchPhys
  icases Hl with ⟨%t', %db, #Ht', Hown, ⟨%hk, Htxf, Hpend, Hdel, HW, Hhkf, Hhk, Hdb', Hwtx, #Htxdb, Hmu⟩,
    Hg, %Hwf⟩
  icombine Ht Ht' gives %Heq
  subst Heq
  wp_auto
  icases batchGhostAt_bufRc γ P st false false $$ Hg with ⟨Hg, #Hbr⟩
  ihave #Hbr' := bufRc_congr (st := st) (st' := (st.delC bi kb)) rfl rfl $$ Hbr
  -- the deleted entries it adds: its key's, registered
  ihave #Hdn : dlNew γ P st (st.delC bi kb) $$ []
  · iunfold dlNew
    iintro !> %nk %hn
    rw [dlR_delC_new P st bi kb nk hn.1 hn.2]
    iexact Hreg
  ihave Hrbp := rbPut_other (GF := GF) γ P bi.name st.S HRB
  have hp0 : 0 ≤ sint.Z st.pend := Hwf.2.2.2.2.1
  have hp1 : sint.Z st.pend < 2 ^ 58 := Hwf.2.2.2.2.2.1
  imod batchGhost_step_dl γ P (st := st) (st' := (st.delC bi kb)) rfl rfl rfl
    (pend_succ_nat Hwf Hp) (fun i => by simp [BSess.delC, BSess.del])
    bi.name (hkData_del st bi kb Hhk)
    (rbData_del_other st bi kb) (fkOkG_del Hfk) (fkVals_del Hfk) (fun _ => ⟨bi.id, Hhas⟩)
    (BSess.del_S_other st bi kb) (fun h => by rw [HSB] at h; cases h)
    (fun h => trkOk_delC h bi kb HRB hp0 hp1)
    (fun L hsub hd => dlsW_step (st' := st.delC bi kb) dlsS_del (dlsOk_del (fun _ _ hs => by
      have := Hsb hs
      cases hq : (vData P (st.C, st.R)).lookup (bi.name, kb) with
      | none => exact absurd hq this
      | some v => rw [hsub _ v hq]; simp)) rfl rfl hd) (fun m hm => tkSet_ne _ _ hm)
    false false (fun m _ => by simp [BSess.delC, BSess.del]) (fun _ => by simp [BSess.delC, BSess.del])
    (fun h => by cases h) (fun h => by cases h)
    $$ Hbr' Hg Hrbp Hdlp Hdn with ⟨Hg, -, Hdlp⟩
  wp_apply (hBT γ P W Pk b t st bk bi key kb dk own) $$ [Htxf Hpend Hwtx $Hkey] as ⟨Hw, Hkey⟩
  · iframe #
    unfold btW
    iframe
  unfold btW
  icases Hw with ⟨Htxf, Hpend, Hwtx⟩
  iapply HΦ
  iframe Hdlp
  iframe Hkey
  iexists t, db
  iframe Ht' Hown
  iframe Hg
  isplitl
  · iexists hk
    simp only [BSess.put, BSess.del, BSess.delC, BSess.create, BSess.delBucket]
    iframe
    iframe #
  · ipureintro
    exact sessWf_delC Hwf Hp HSB HWe

end proof

end EtcdGrove
end Perennial

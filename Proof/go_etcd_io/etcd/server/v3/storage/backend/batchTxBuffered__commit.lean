/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/batchTxBuffered__commit.lean`.
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__commit
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__unsafeCommit
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.readTx__Lock
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.readTx__Unlock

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

theorem backend.batchTxBuffered.commit.wp_proofM (md : BMode hlc GF)
    (hLock : backend.readTx.Lock.spec (GF := GF) (hG := hG))
    (hUC : backend.batchTxBuffered.unsafeCommit.specM (GF := GF) (hG := hG) md)
    (hUnlock : backend.readTx.Unlock.spec (GF := GF) (hG := hG)) :
    backend.batchTxBuffered.commit.specM (GF := GF) (hG := hG) md := by
  intro γ P W Pk b t rt st win stop m u X Y L' c Sc Rr E nc Qw hE
  wp_start as ⟨#Hb, #Ht, #Hrt, Hl, HWR, %Hc, Hpre, %Hdlw, %Hhw0, Hpay, HX, #Hrq, %Hsc, HRr, #Hacc, #Hlb, HWc⟩
  icases isBackend_bt γ P W Pk b t $$ [Hb Ht] with
    ⟨%db0, %lg, %h, #Hbe, #-⟩
  · iframe #
  icases isBackend_b γ P W Pk b $$ Hb with
    ⟨%t', %rt', %db1, %lg', #-, #Hrt', #-, #-, #-, #-, #-, #Hrg, #-⟩
  icombine Hrt Hrt' gives %Heq
  subst Heq
  wp_auto
  wp_apply (hLock γ P rt) $$ [$Hrg] as ⟨Hwl, Hrr⟩
  wp_apply (hUC γ P W Pk b t rt st win stop m u X Y L' c Sc Rr E nc Qw hE)
      $$ [$Hl $HWR $Hrr $Hpre $Hpay $HX $HRr $Hlb $HWc]
    as ⟨HY, HRr, Hrr, HWR, Hpo, Hpost, Hcnt⟩
  · iframe #
    ipureintro
    exact ⟨Hc, Hdlw, Hhw0, Hsc⟩
  wp_apply (hUnlock γ P rt) $$ [$Hwl $Hrr]
  iapply HΦ
  iframe

/-- The plain instance (G1). -/
theorem backend.batchTxBuffered.commit.wp_proof
    (hLock : backend.readTx.Lock.spec (GF := GF) (hG := hG))
    (hUC : backend.batchTxBuffered.unsafeCommit.spec (GF := GF) (hG := hG))
    (hUnlock : backend.readTx.Unlock.spec (GF := GF) (hG := hG)) :
    backend.batchTxBuffered.commit.spec (GF := GF) (hG := hG) := by
  have hUC' : backend.batchTxBuffered.unsafeCommit.specM (GF := GF) (hG := hG) .plain := by
    simpa only [backend.batchTxBuffered.unsafeCommit.specM, backend.batchTxBuffered.unsafeCommit.spec, stopOutM, bDBOutGM, bDBOutGX, bDBOutG] using hUC
  have h := backend.batchTxBuffered.commit.wp_proofM (GF := GF) (hG := hG) .plain hLock hUC' hUnlock
  simpa only [backend.batchTxBuffered.commit.specM, backend.batchTxBuffered.commit.spec, stopOutM, bDBOutGM, bDBOutGX, bDBOutG] using h

end proof

end EtcdGrove
end Perennial

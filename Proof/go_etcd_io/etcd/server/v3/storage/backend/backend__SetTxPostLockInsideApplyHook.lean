/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/backend__SetTxPostLockInsideApplyHook.lean`.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.UnlockBare
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__SetTxPostLockInsideApplyHook
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__SetTxPostLockInsideApplyHook
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTx__lock
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__Unlock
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

theorem backend.backend.SetTxPostLockInsideApplyHook.wp_proofM (md : BMode hlc GF)
    (hlock : backend.batchTx.lock.specM (GF := GF) (hG := hG) md)
    (hUnlock : backend.batchTxBuffered.Unlock.specM (GF := GF) (hG := hG) md) :
    backend.backend.SetTxPostLockInsideApplyHook.specM (GF := GF) (hG := hG) md := by
  intro γ P W Pk b qo f hook
  wp_start as ⟨#Hb, Ho, Hpl, Htok⟩
  unfold bOpen
  icases Ho with ⟨Ho, Hcls⟩
  icases isBackend_b γ P W Pk b $$ Hb with
    ⟨%t, %rt, %db1, %lg2, #Ht, #-, #-, #-, #-, #-, #-, #-, #-, #-, #-, %HP⟩
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  wp_method_call
  wp_call
  wp_apply (hlock γ P W Pk b t qo.half) $$ [$Ho] as ⟨%st, Hl, %Hfo, ⟨HWv, HWR⟩, Ho⟩
  · iframe #
  unfold batchLocked batchLockedAt batchPhys
  icases Hl with ⟨%t1, %db, #Ht1, Hown, ⟨%hk, Htxf, Hpend, Hdel, HW, Hhkf, Hhk, Hdb, Hwtx, #Htxdb, Hmu⟩,
    Hg, %Hwf⟩
  icombine Ht Ht1 gives %Heq1
  subst Heq1
  unfold plHook plHookAt
  imod dghostVar_update_halves hook γ.hook f hk $$ Hpl Hhk with ⟨Hpl, Hhk⟩
  wp_auto
  wp_apply ((backend.batchTxBuffered.Unlock.bareM hUnlock) γ P W Pk b t st iprop(True) Hfo.1.2.2.2.2.1 (room_of_freeOk HP Hfo.1)) $$ [Hown Htxf Hpend Hdel HW Hhkf Hhk Hdb Hwtx Hmu Hg Htok HWv HWR]
  · iframe #
    unfold batchLocked batchLockedAt batchPhys
    iframe Htok
    isplitl [Hown Htxf Hpend Hdel HW Hhkf Hhk Hdb Hwtx Hmu Hg]
    · iexists t, db
      iframe Ht Hown Hg
      isplitl
      · iexists hook
        iframe
        iframe #
      · ipureintro
        exact Hwf
    · ileft
      iframe HWv HWR
      iapply viewSame_thin γ P st (viewSame_of_freeOk Hfo.1)
  iapply HΦ
  iframe

/-- The plain instance (G1). -/
theorem backend.backend.SetTxPostLockInsideApplyHook.wp_proof
    (hlock : backend.batchTx.lock.spec (GF := GF) (hG := hG))
    (hUnlock : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG)) :
    backend.backend.SetTxPostLockInsideApplyHook.spec (GF := GF) (hG := hG) := by
  have hlock' : backend.batchTx.lock.specM (GF := GF) (hG := hG) .plain := by
    simpa only [backend.batchTx.lock.specM, backend.batchTx.lock.spec, stopOutM, bDBOutM, bDBOut, bDBOutGM, bDBOutGX, bDBOutG] using hlock
  have hUnlock' : backend.batchTxBuffered.Unlock.specM (GF := GF) (hG := hG) .plain := by
    simpa only [backend.batchTxBuffered.Unlock.specM, backend.batchTxBuffered.Unlock.spec, stopOutM, bDBOutM, bDBOut, bDBOutGM, bDBOutGX, bDBOutG] using hUnlock
  have h := backend.backend.SetTxPostLockInsideApplyHook.wp_proofM (GF := GF) (hG := hG) .plain hlock' hUnlock'
  simpa only [backend.backend.SetTxPostLockInsideApplyHook.specM, backend.backend.SetTxPostLockInsideApplyHook.spec, stopOutM, bDBOutM, bDBOut, bDBOutGM, bDBOutGX, bDBOutG] using h

end proof

end EtcdGrove
end Perennial

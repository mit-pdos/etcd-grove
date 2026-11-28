/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/batchTx__LockOutsideApply.lean`.
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTx__LockOutsideApply
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTx__lock
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.ValidateCalledOutSideApply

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

theorem backend.batchTx.LockOutsideApply.wp_proofM (md : BMode hlc GF)
    (hValidate : backend.ValidateCalledOutSideApply.spec (GF := GF) (hG := hG))
    (hlock : backend.batchTx.lock.specM (GF := GF) (hG := hG) md) :
    backend.batchTx.LockOutsideApply.specM (GF := GF) (hG := hG) md := by
  intro γ P W Pk b t qo
  wp_start as ⟨#Hb, #Ht, Ho⟩
  -- (sweep repairs 1, B4) `ETCD_VERIFY` off, the backend's (what the lock check takes)
  ihave #Hvoff := isBackend_etcdVerifyOff γ P W Pk b $$ Hb
  unfold bOpen
  icases Ho with ⟨Ho, Hcls⟩
  icases isBackend_bt γ P W Pk b t $$ [Hb Ht] with
    ⟨%db, %lg, %h, #Hbe, #Hlg, #Hlgn, #Hlim, #Hh, #Hhs, #Hm, #Hdb, %HP⟩
  · iframe #
  wp_auto
  wp_apply hValidate $$ []
  · iframe #
  wp_apply (hlock γ P W Pk b t qo.half) $$ [$Ho] as ⟨%st, Hl, %Hfo, HWR, Ho⟩
  · iframe #
  iapply HΦ
  iexists st
  iframe
  ipureintro
  exact Hfo.1

/-- The plain instance (G1). -/
theorem backend.batchTx.LockOutsideApply.wp_proof
    (hValidate : backend.ValidateCalledOutSideApply.spec (GF := GF) (hG := hG))
    (hlock : backend.batchTx.lock.spec (GF := GF) (hG := hG)) :
    backend.batchTx.LockOutsideApply.spec (GF := GF) (hG := hG) := by
  have hlock' : backend.batchTx.lock.specM (GF := GF) (hG := hG) .plain := by
    simpa only [backend.batchTx.lock.specM, backend.batchTx.lock.spec, stopOutM, bDBOutM, bDBOut, bDBOutGM, bDBOutGX, bDBOutG] using hlock
  have h := backend.batchTx.LockOutsideApply.wp_proofM (GF := GF) (hG := hG) .plain hValidate hlock'
  simpa only [backend.batchTx.LockOutsideApply.specM, backend.batchTx.LockOutsideApply.spec, stopOutM, bDBOutM, bDBOut, bDBOutGM, bDBOutGX, bDBOutG] using h

end proof

end EtcdGrove
end Perennial

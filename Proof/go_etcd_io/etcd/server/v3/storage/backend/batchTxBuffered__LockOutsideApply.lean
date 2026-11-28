/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/batchTxBuffered__LockOutsideApply.lean`.
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__LockOutsideApply
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTx__LockOutsideApply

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

theorem backend.batchTxBuffered.LockOutsideApply.wp_proofM (md : BMode hlc GF)
    (hM : backend.batchTx.LockOutsideApply.specM (GF := GF) (hG := hG) md) :
    backend.batchTxBuffered.LockOutsideApply.specM (GF := GF) (hG := hG) md := by
  intro γ P W Pk b t qo
  wp_start as ⟨#Hb, #Ht, Ho⟩
  wp_apply (hM γ P W Pk b t qo) $$ [$Ho] as ⟨%st, Hl, %Hfo, HWR, Ho⟩
  · iframe #
  iapply HΦ
  iexists st
  iframe
  ipureintro
  exact Hfo

/-- The plain instance (G1). -/
theorem backend.batchTxBuffered.LockOutsideApply.wp_proof
    (hM : backend.batchTx.LockOutsideApply.spec (GF := GF) (hG := hG)) :
    backend.batchTxBuffered.LockOutsideApply.spec (GF := GF) (hG := hG) := by
  have hM' : backend.batchTx.LockOutsideApply.specM (GF := GF) (hG := hG) .plain := by
    simpa only [backend.batchTx.LockOutsideApply.specM, backend.batchTx.LockOutsideApply.spec, stopOutM, bDBOutM, bDBOut, bDBOutGM, bDBOutGX, bDBOutG] using hM
  have h := backend.batchTxBuffered.LockOutsideApply.wp_proofM (GF := GF) (hG := hG) .plain hM'
  simpa only [backend.batchTxBuffered.LockOutsideApply.specM, backend.batchTxBuffered.LockOutsideApply.spec, stopOutM, bDBOutM, bDBOut, bDBOutGM, bDBOutGX, bDBOutG] using h

end proof

end EtcdGrove
end Perennial

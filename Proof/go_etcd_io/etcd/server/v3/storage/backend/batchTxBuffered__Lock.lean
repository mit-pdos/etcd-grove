/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/batchTxBuffered__Lock.lean`.
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__Lock
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTx__Lock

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

theorem backend.batchTxBuffered.Lock.wp_proofM (md : BMode hlc GF)
    (hM : backend.batchTx.Lock.specM (GF := GF) (hG := hG) md) :
    backend.batchTxBuffered.Lock.specM (GF := GF) (hG := hG) md := by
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
theorem backend.batchTxBuffered.Lock.wp_proof
    (hM : backend.batchTx.Lock.spec (GF := GF) (hG := hG)) :
    backend.batchTxBuffered.Lock.spec (GF := GF) (hG := hG) := by
  have hM' : backend.batchTx.Lock.specM (GF := GF) (hG := hG) .plain := by
    simpa only [backend.batchTx.Lock.specM, backend.batchTx.Lock.spec, stopOutM, bDBOutM, bDBOut, bDBOutGM, bDBOutGX, bDBOutG] using hM
  have h := backend.batchTxBuffered.Lock.wp_proofM (GF := GF) (hG := hG) .plain hM'
  simpa only [backend.batchTxBuffered.Lock.specM, backend.batchTxBuffered.Lock.spec, stopOutM, bDBOutM, bDBOut, bDBOutGM, bDBOutGX, bDBOutG] using h

end proof

end EtcdGrove
end Perennial

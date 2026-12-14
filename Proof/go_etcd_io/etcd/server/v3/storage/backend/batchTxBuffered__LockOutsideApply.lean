/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/batchTxBuffered__LockOutsideApply.lean`.
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__LockOutsideApply
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTx__LockOutsideApply
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.GuardedSpecs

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

theorem backend.batchTxBuffered.LockOutsideApply.wp_proofG
    (hM : backend.batchTx.LockOutsideApply.specG (GF := GF) (hG := hG)) :
    backend.batchTxBuffered.LockOutsideApply.specG (GF := GF) (hG := hG) := by
  intro G γ P W Pk Pr b t qo
  wp_start as ⟨#Hb, #Ht, Ho⟩
  wp_apply (hM G γ P W Pk Pr b t qo) $$ [$Ho] as ⟨%st, Hl, %Hfo, HWR, Ho⟩
  · iframe #
  iapply HΦ
  iexists st
  iframe
  ipureintro
  exact Hfo

theorem backend.batchTxBuffered.LockOutsideApply.wp_proof
    (hM : backend.batchTx.LockOutsideApply.spec (GF := GF) (hG := hG)) :
    backend.batchTxBuffered.LockOutsideApply.spec (GF := GF) (hG := hG) := by
  intro γ P W Pk Pr b t qo
  wp_start as ⟨#Hb, #Ht, Ho⟩
  wp_apply (hM γ P W Pk Pr b t qo) $$ [$Ho] as ⟨%st, Hl, %Hfo, HWR, Ho⟩
  · iframe #
  iapply HΦ
  iexists st
  iframe
  ipureintro
  exact Hfo

end proof

end EtcdGrove
end Perennial

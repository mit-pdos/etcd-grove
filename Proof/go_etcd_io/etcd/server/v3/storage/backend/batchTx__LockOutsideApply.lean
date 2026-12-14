/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/batchTx__LockOutsideApply.lean`.
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTx__LockOutsideApply
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTx__lock
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.ValidateCalledOutSideApply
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
variable [go_etcd_io.bbolt.Assumptions] [go_uber_org.zap.Assumptions] [_root_.Perennial.time.Assumptions]

theorem backend.batchTx.LockOutsideApply.wp_proofG
    (hValidate : backend.ValidateCalledOutSideApply.spec (GF := GF) (hG := hG))
    (hlock : backend.batchTx.lock.specG (GF := GF) (hG := hG)) :
    backend.batchTx.LockOutsideApply.specG (GF := GF) (hG := hG) := by
  intro G γ P W Pk Pr b t qo
  wp_start as ⟨#Hb, #Ht, Ho⟩
  ihave #Hvoff := isBackendG_etcdVerifyOff G γ P W Pk b Pr $$ Hb
  unfold bOpen
  icases Ho with ⟨Ho, Hcls⟩
  icases isBackendG_bt G γ P W Pk b t Pr $$ [Hb Ht] with
    ⟨%db, %lg, %h, %Pkh, %Sv, %HkC, #Hbe, #Hlg, #Hlgn, #Hlim, #Hh, #Hhs, #-, #Hm, #Hdb, %HP⟩
  · iframe #
  wp_auto
  wp_apply hValidate $$ []
  · iframe #
  wp_apply (hlock G γ P W Pk Pr b t qo.half) $$ [$Ho] as ⟨%st, Hl, %Hfo, HWR, Ho⟩
  · iframe #
  iapply HΦ
  iexists st
  iframe
  ipureintro
  exact Hfo.1

theorem backend.batchTx.LockOutsideApply.wp_proof
    (hValidate : backend.ValidateCalledOutSideApply.spec (GF := GF) (hG := hG))
    (hlock : backend.batchTx.lock.spec (GF := GF) (hG := hG)) :
    backend.batchTx.LockOutsideApply.spec (GF := GF) (hG := hG) := by
  intro γ P W Pk Pr b t qo
  wp_start as ⟨#Hb, #Ht, Ho⟩
  -- (sweep repairs 1, B4) `ETCD_VERIFY` off, the backend's (what the lock check takes)
  ihave #Hvoff := isBackend_etcdVerifyOff γ P W Pk b Pr $$ Hb
  unfold bOpen
  icases Ho with ⟨Ho, Hcls⟩
  icases isBackend_bt γ P W Pk b t Pr $$ [Hb Ht] with
    ⟨%db, %lg, %h, %Pkh, %Sv, %HkC, #Hbe, #Hlg, #Hlgn, #Hlim, #Hh, #Hhs, #-, #Hm, #Hdb, %HP⟩
  · iframe #
  wp_auto
  wp_apply hValidate $$ []
  · iframe #
  wp_apply (hlock γ P W Pk Pr b t qo.half) $$ [$Ho] as ⟨%st, Hl, %Hfo, HWR, Ho⟩
  · iframe #
  iapply HΦ
  iexists st
  iframe
  ipureintro
  exact Hfo.1

end proof

end EtcdGrove
end Perennial

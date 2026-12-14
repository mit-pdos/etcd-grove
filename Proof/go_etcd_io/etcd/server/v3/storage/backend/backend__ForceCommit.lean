/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/backend__ForceCommit.lean`.
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__ForceCommitObs
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__CommitObs
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBatch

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

theorem backend.backend.ForceCommit.wp_proof
    (hCommit : backend.batchTxBuffered.Commit.spec (GF := GF) (hG := hG)) :
    backend.backend.ForceCommit.spec (GF := GF) (hG := hG) := by
  intro γ P W Pk Pkh Sv Pr Hk b qo X Y
  wp_start as ⟨#HbS, Ho, Htok, HX, #Hrq⟩
  ihave #Hb := isBackendS_isBackend γ P W Pk Pkh Sv b Pr $$ HbS
  icases isBackend_b γ P W Pk b Pr $$ Hb with
    ⟨%t, %rt, %db1, %lg2, #Ht, #-⟩
  wp_auto
  wp_apply (hCommit γ P W Pk Pkh Sv Pr Hk b t qo X Y) $$ [$Ho $Htok $HX] as ⟨Ho, HY⟩
  · iframe #
  iapply HΦ
  iframe

theorem backend.backend.ForceCommit.wp_proofObs
    (hCommit : backend.batchTxBuffered.Commit.specObs (GF := GF) (hG := hG)) :
    backend.backend.ForceCommit.specObs (GF := GF) (hG := hG) := by
  intro γ P W Pk Pkh Sv Pr Hk b qo X Y Q
  wp_start as ⟨#HbS, Ho, Htok, HX, #Hrq, Hcb⟩
  ihave #Hb := isBackendS_isBackend γ P W Pk Pkh Sv b Pr $$ HbS
  icases isBackend_b γ P W Pk b Pr $$ Hb with
    ⟨%t, %rt, %db1, %lg2, #Ht, #-⟩
  wp_auto
  ihave #Hlb := backend.cntLb_zero (GF := GF) γ
  wp_apply (hCommit γ P W Pk Pkh Sv Pr Hk b t qo X Y Q 0) $$ [$Ho $Htok $HX $Hcb] as ⟨Ho, HQ, HY, -⟩
  · iframe #
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial

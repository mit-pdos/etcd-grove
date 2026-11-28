/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.applierV3Corrupt__Range
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

theorem apply.applierV3Corrupt.Range.wp_proof :
    apply.applierV3Corrupt.Range.spec (GF := GF) (hG := hG) := by
  intro E c inner p r rq o log info
  wp_start as ⟨-, Htt, Hpre⟩
  ihave Hai : (go_etcd_io.etcd.server.v3.etcdserver.apply.applyInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hai with ⟨-, -, #Hev⟩
  icases applyErrVars_corrupt $$ Hev with ⟨%eC, #HeC, #HeI⟩
  iunfold apply.rangePre at Hpre
  icases Hpre with ⟨%Hk, -, Hkv, Hres⟩
  wp_auto
  iapply HΦ
  iframe Htt
  isplitl
  rotate_left
  · iapply apply.traceRes_null
  ihave #Hcls : apply.chainClass (GF := GF) E.authMode info (.corrupt c) rq (.rejected .corrupt) $$ []
  · iapply apply.chainClass_corrupt_rejected
  iunfold apply.rangePost
  iexists (.rejected .corrupt)
  isplitr
  · ipureintro
    simp only [apply.chainStep, apply.corruptRejects, Hk.2.1, ↓reduceIte]
  simp only [apply.rangeOutcomeIs, apply.rejErrIs, apply.Outcome.logAfter]
  iframe Hkv Hres Hcls
  isplitl []
  · ipureintro; trivial
  iunfold txn.errVarIs
  iexists eC
  iframe HeC
  ipureintro; rfl

end proof

end EtcdGrove
end Perennial

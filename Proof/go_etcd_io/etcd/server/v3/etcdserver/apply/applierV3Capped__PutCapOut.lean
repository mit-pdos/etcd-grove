/-
`applierV3Capped.Put` at the latest-state verdict under the capped layer (`capOut`, `CapOut.lean`): refused, whoever
asks. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.CappedKVL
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
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **(4) `applierV3Capped.Put` in the shape of `applierKVL`'s `Put` clause at the capped chain**, the verdict
`capOut true` of the base clause's, for every principal `info`, permitted or not. -/
theorem apply.applierV3Capped.Put.wp_proofCapOut :
    apply.applierV3Capped.Put.capOutSpec (GF := GF) (hG := hG) := by
  intro E Ch c ci inner p r rq o log F Pre Q Post info L hs
  wp_start as ⟨-, Hpre, #HF, HL, Htt⟩
  ihave Hai : (go_etcd_io.etcd.server.v3.etcdserver.apply.applyInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hai with ⟨-, -, #Hev⟩
  icases applyErrVars_noSpace $$ Hev with ⟨%eN, #HeN, #HeI⟩
  iunfold apply.putPreWC at Hpre
  icases Hpre with ⟨%Hk, -, %T, -, -, Hm⟩
  have href : apply.cappedRefuses rq = true := by
    simp [apply.cappedRefuses, apply.cappedRejects, Hk.2.1]
  icases apply.mPreAt_split_chain _ _ _ _ _ _ _ _ _ _ _ $$ Hm with ⟨Hm, Hres⟩
  ihave Hm := apply.mPreRest_of_at _ _ _ _ _ _ _ _ _ (apply.closeOk_rejected _ _ _ _ _ .noSpace (by decide)
    (by simp only [apply.chainStep, Hk.2.1, apply.cappedRejects, ↓reduceIte])
    ((apply.capOut_refused rq _ _ href).2 rfl)) $$ Hm
  icases apply.mPreRest_reject _ _ _ _ _ $$ Hm with ⟨Hkv, HPre⟩
  ihave Hkv := apply.kvOwn_rejected E log rq .noSpace (by decide) $$ Hkv
  wp_auto
  iapply HΦ
  iframe Htt HL
  isplitl
  rotate_left
  · iapply apply.traceRes_null
  ihave #Hcls : apply.chainClass (GF := GF) E.authMode info (.capped c) rq (.rejected .noSpace) $$ []
  · iapply apply.chainClass_capped_rejected
  ihave #Hlc : apply.chainLeaseClass (GF := GF) E.authMode info (mvcc.leaseItemsOf (mvcc.stateAfter log)) (.capped c) rq (.rejected .noSpace) $$ []
  · iapply apply.chainLeaseClass_capped_rejected
  iunfold apply.kvPostFL
  iexists (.rejected .noSpace)
  isplitr
  · ipureintro
    refine ⟨?_, (fun _ _ h => by cases h), (apply.capOut_refused rq _ _ href).2 rfl⟩
    simp only [apply.chainStep, apply.cappedRejects, Hk.2.1, ↓reduceIte]
  simp only [apply.putAnswerIs, apply.putOutcomeIs, apply.rejErrIs, apply.Outcome.logAfter]
  iframe Hkv Hres Hcls Hlc
  isplitl []
  · isplitl []
    · isplitl []
      · ipureintro; trivial
      iunfold txn.errVarIs
      iexists eN
      iframe HeN
      ipureintro; rfl
    · iunfold apply.putRejWhy
      iintro !> %h
      cases h.1
  iright; iframe HPre; ipureintro
  exact ⟨trivial, trivial⟩

end proof

end EtcdGrove
end Perennial

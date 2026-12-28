/-
`etcdserverpb.NewLoggableTxnRequest`, proved over its translated body (`return &txnRequestStringer{request}`,
`api/etcdserverpb/raft_internal_stringer.go:81-83`) and the stringer's `String` (`txnRequestStringer.String.spec`). Unit
P4 (2026-10-14). (2026-12-28: until then `String` was the trust boundary here, the axiom
`txnRequestStringer.String.implOk`.)
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.NewLoggableTxnRequest
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.txnRequestStringer__String
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbText.RedactOfRoC

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- `NewLoggableTxnRequest(r)`: allocates `txnRequestStringer{r}` (read-only from then on) and returns it as a
`fmt.Stringer`; its `String` reads the request, whose size bounds the text (`txnReqRoC_redact`). -/
theorem NewLoggableTxnRequest.wp_proof
    (wp_String : txnRequestStringer.String.spec (GF := GF) (hG := hG)) :
    NewLoggableTxnRequest.spec (GF := GF) (hG := hG) := by
  intro r t
  wp_start as ⟨-, %rc, #HrC, %hsz⟩
  ihave #HR := txnReqRoC_redact r rc _ (Nat.le_refl _) $$ HrC
  wp_auto
  wp_alloc p as Hp
  ipersist Hp
  wp_auto
  iapply HΦ
  unfold txn.stringerOk
  iexists _
  isplitl []
  · ipureintro; rfl
  imodintro
  iintro !> %Φ' - HΦ'
  dsimp only
  wp_apply (wp_String _ p r _) $$ [$Hpkg $Hp $HR] as %s -
  · ipureintro
    exact redactCost_lt _ (Nat.le_trans (Nat.le_of_lt hsz) (by unfold EtcdPb.reqSizeMax; decide))
  iapply HΦ'
  itrivial

end proof

end EtcdGrove
end Perennial

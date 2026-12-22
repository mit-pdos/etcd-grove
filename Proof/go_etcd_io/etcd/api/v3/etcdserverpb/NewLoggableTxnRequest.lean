/-
`etcdserverpb.NewLoggableTxnRequest`, proved over its translated body (`return &txnRequestStringer{request}`,
`api/etcdserverpb/raft_internal_stringer.go:81-83`), and the trust boundary of the stringer's `String`
(`raft_internal_stringer.go:85-121`): goose `trusted`, an `opaque` body
(`TrustedCode/go_etcd_io/etcd/api/v3/etcdserverpb.lean`), the axiom `txnRequestStringer.String.implOk` with the
model witness `txnRequestStringer.String.implOk_witness` (#94 batch S, helper ctx, 2026-12-16: until then the
axiom `NewLoggableTxnRequest.wp_proof`, over a names-only function). Unit P4 (2026-10-14).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.NewLoggableTxnRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- `txnRequestStringer.String()` of a body `impl` in place of the method: on a stringer `p` holding the
transaction request `r` (`txnRequestIs0`, read-only; until 2026-12-22 `txnRequestIs`, which adds only that a put of it setting
`IgnoreLease` has no lease, which nothing here reads), frozen, the unknown fields well-formed at every level (`txnReqRoC`;
2026-12-22, the claim was false without it: `notes/axiom-review/string-unknown-fields.md`), it returns a string. -/
abbrev txnRequestStringer.String.implSpec (impl : val) : Prop :=
  ∀ (p r : Loc) (t : TxnModel),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      p ↦□ etcdserverpb.txnRequestStringer.mk r ∗ txn.txnRequestIs0 r t ∗
      (∃ rc : EtcdPb.TxnReqC, EtcdPb.txnReqRoC r rc) }}
    (App (App (Val impl) (Val #p)) (Val #()))
  {{ (s : GoString), RET #s; True }}

include sem in
/-- (TRUSTED) **`txnRequestStringer.String()`** (#94 batch S, helper ctx, 2026-12-16): the claim made about the
`opaque` body `etcdserverpb.txnRequestStringer.String.impl` (`TrustedCode/`, goose `trusted`), to which the
package's `Assumptions` pin the method of `*txnRequestStringer`. Go (`raft_internal_stringer.go:85-121`, etcd
`8b012706e`): it reads `as.Request` (a non-nil `*TxnRequest` here, `txnRequestIs0`; `NewLoggableTxnRequest(nil)`
would panic in `String`, which no caller does) and its comparisons and operations, formats them through
protobuf's `String()` and the redacting stringers, and returns the `loggableTxnRequest`'s `String()`; it writes
nothing. Until then the axiom `NewLoggableTxnRequest.wp_proof`, which made the same claim through `stringerOk`. -/
axiom txnRequestStringer.String.implOk [_root_.Perennial.go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions] :
    txnRequestStringer.String.implSpec (GF := GF) (hG := hG)
      _root_.Perennial.go_etcd_io.etcd.api.v3.etcdserverpb.txnRequestStringer.String.impl

/-- **A model of `etcdserverpb.txnRequestStringer.String.impl`**: the body that returns the empty string has
`txnRequestStringer.String.implSpec` in every semantics instance, so interpreting the `opaque` as it turns
`txnRequestStringer.String.implOk` into this theorem. -/
theorem txnRequestStringer.String.implOk_witness :
    txnRequestStringer.String.implSpec (GF := GF) (hG := hG)
      (λ: "p", λ: <>, #(go!"") : val) := by
  intro p r t
  wp_start
  iapply HΦ
  itrivial

/-- `NewLoggableTxnRequest(r)`: allocates `txnRequestStringer{r}` (read-only from then on) and returns it as a
`fmt.Stringer`; its `String` is the trusted body's (`txnRequestStringer.String.implOk`). -/
theorem NewLoggableTxnRequest.wp_proof : NewLoggableTxnRequest.spec (GF := GF) (hG := hG) := by
  intro r t
  wp_start as ⟨#Hreq, #HrC⟩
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
  rw [method_unfold (t := go.GoType.PointerType etcdserverpb.txnRequestStringer.ty) (m := go!"String")]
  wp_apply (txnRequestStringer.String.implOk p r t) $$ [$Hpkg $Hp $Hreq $HrC] as %s -
  iapply HΦ'
  itrivial

end proof

end EtcdGrove
end Perennial

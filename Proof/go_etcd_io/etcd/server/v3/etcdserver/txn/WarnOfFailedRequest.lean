/-
The trust boundary: `txn.WarnOfFailedRequest` (the txn package's `util.go` is names-only (`isNil` uses reflect)).

(etcd-grove#94 N8, 2026-12-15) The table entry is pinned by the package's `Assumptions` to an `opaque`
body (`TrustedCode/`, goose `trusted`): the axiom is `txn.WarnOfFailedRequest.implOk`, of that body, with the model witness
`txn.WarnOfFailedRequest.implOk_witness`, and `txn.WarnOfFailedRequest.wp_proof` is a theorem from it.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.WarnOfFailedRequest

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode 

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.txn.Assumptions]

/-- `txn.WarnOfFailedRequest.spec` (`Spec/go_etcd_io/etcd/server/v3/etcdserver/txn/WarnOfFailedRequest.lean`) of a body `impl` in place of the table entry. -/
abbrev txn.WarnOfFailedRequest.implSpec (impl : val) : Prop :=
  ∀ (lg : Loc) (now : time.Time) (req resp err : GoInterface) (P : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.txn ∗ zapLoggerOk lg ∗
      (∃ (sp p : Loc), ⌜req = interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.api.v3.etcdserverpb.InternalRaftStringer.ty) #sp ∧ p ≠ null⌝ ∗
        sp ↦ (go_etcd_io.etcd.api.v3.etcdserverpb.InternalRaftStringer.mk p) ∗
        ∃ rq : apply.IRRModel, apply.internalRaftRequestFullIs p rq ∗ apply.irrUfIs p rq) ∗
      P ∗
      (⌜resp = GoInterface.nil⌝ ∨ ∃ (T : go.GoType) (l : Loc),
        ⌜resp = interface.mkOk (go.GoType.PointerType T) #l⌝ ∗ (⌜l = null⌝ ∨ txn.sizeOk resp P)) }}
    (App (App (App (App (App (Val impl) (Val #lg)) (Val #now))
      (Val #req)) (Val #resp)) (Val #err))
  {{ RET #(); P }}

include sem in
/-- **Trust boundary**: `txn.WarnOfFailedRequest.spec` of the `opaque` body `go_etcd_io.etcd.server.v3.etcdserver.txn.WarnOfFailedRequest.impl` (`TrustedCode/`, goose
`trusted`; etcd-grove#94 N8, 2026-12-15), to which the package's `Assumptions` pin the table entry. Until
then the axiom `txn.WarnOfFailedRequest.wp_proof` over the entry itself, which an instance could bind to another body. -/
axiom txn.WarnOfFailedRequest.implOk [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.txn.Assumptions] : txn.WarnOfFailedRequest.implSpec (GF := GF) (hG := hG) _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.txn.WarnOfFailedRequest.impl

/-- **A model of `go_etcd_io.etcd.server.v3.etcdserver.txn.WarnOfFailedRequest.impl`**: the body that returns, `P` given back has `txn.WarnOfFailedRequest.implSpec`, in every
semantics instance, so interpreting the `opaque` as it turns `txn.WarnOfFailedRequest.implOk` into this theorem. -/
theorem txn.WarnOfFailedRequest.implOk_witness :
    txn.WarnOfFailedRequest.implSpec (GF := GF) (hG := hG)
      (λ: "lg", λ: "now", λ: "req", λ: "resp", λ: "err", #() : val) := by
  intro lg now req resp err P
  wp_start as ⟨_, _, HP, _⟩
  iapply HΦ
  iexact HP

end proof

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.txn.Assumptions]

/-- `txn.WarnOfFailedRequest.spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem txn.WarnOfFailedRequest.wp_proof : txn.WarnOfFailedRequest.spec (GF := GF) (hG := hG) := by
  unfold txn.WarnOfFailedRequest.spec
  simp only [func_unfold]
  exact txn.WarnOfFailedRequest.implOk

end link

end EtcdGrove
end Perennial

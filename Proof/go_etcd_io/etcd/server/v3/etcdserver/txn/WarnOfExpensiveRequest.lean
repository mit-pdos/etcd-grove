/-
The trust boundary: `txn.WarnOfExpensiveRequest` (the txn package's `util.go` is names-only (`isNil` uses reflect)).

(etcd-grove#94 N8, 2026-12-15) The table entry is pinned by the package's `Assumptions` to an `opaque`
body (`TrustedCode/`, goose `trusted`): the axiom is `txn.WarnOfExpensiveRequest.implOk`, of that body, with the model witness
`txn.WarnOfExpensiveRequest.implOk_witness`, and `txn.WarnOfExpensiveRequest.wp_proof` is a theorem from it.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.WarnOfExpensiveRequest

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

/-- `txn.WarnOfExpensiveRequest.spec` (`Spec/go_etcd_io/etcd/server/v3/etcdserver/txn/WarnOfExpensiveRequest.lean`) of a body `impl` in place of the table entry. -/
abbrev txn.WarnOfExpensiveRequest.implSpec (impl : val) : Prop :=
  ∀ (lg : Loc) (d : time.Duration) (now : time.Time) (req resp err : GoInterface) (P : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.txn ∗ zapLoggerOk lg ∗
      (∃ (sp p : Loc), ⌜req = interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.api.v3.etcdserverpb.InternalRaftStringer.ty) #sp ∧ p ≠ null⌝ ∗
        sp ↦ (go_etcd_io.etcd.api.v3.etcdserverpb.InternalRaftStringer.mk p) ∗
        ∃ rq : apply.IRRModel, apply.internalRaftRequestFullIs p rq ∗ apply.irrUfIs p rq) ∗
      P ∗
      (⌜resp = GoInterface.nil⌝ ∨ ∃ (T : go.GoType) (l : Loc),
        ⌜resp = interface.mkOk (go.GoType.PointerType T) #l⌝ ∗ (⌜l = null⌝ ∨ txn.sizeOk resp P)) }}
    (App (App (App (App (App (App (Val impl) (Val #lg)) (Val #d))
      (Val #now)) (Val #req)) (Val #resp)) (Val #err))
  {{ RET #(); P }}

include sem in
/-- **Trust boundary**: `txn.WarnOfExpensiveRequest.spec` of the `opaque` body `go_etcd_io.etcd.server.v3.etcdserver.txn.WarnOfExpensiveRequest.impl` (`TrustedCode/`, goose
`trusted`; etcd-grove#94 N8, 2026-12-15), to which the package's `Assumptions` pin the table entry. Until
then the axiom `txn.WarnOfExpensiveRequest.wp_proof` over the entry itself, which an instance could bind to another body. -/
axiom txn.WarnOfExpensiveRequest.implOk [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.txn.Assumptions] : txn.WarnOfExpensiveRequest.implSpec (GF := GF) (hG := hG) _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.txn.WarnOfExpensiveRequest.impl

/-- **A model of `go_etcd_io.etcd.server.v3.etcdserver.txn.WarnOfExpensiveRequest.impl`**: the body that returns, `P` given back has `txn.WarnOfExpensiveRequest.implSpec`, in every
semantics instance, so interpreting the `opaque` as it turns `txn.WarnOfExpensiveRequest.implOk` into this theorem. -/
theorem txn.WarnOfExpensiveRequest.implOk_witness :
    txn.WarnOfExpensiveRequest.implSpec (GF := GF) (hG := hG)
      (λ: "lg", λ: "d", λ: "now", λ: "req", λ: "resp", λ: "err", #() : val) := by
  intro lg d now req resp err P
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

/-- `txn.WarnOfExpensiveRequest.spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem txn.WarnOfExpensiveRequest.wp_proof : txn.WarnOfExpensiveRequest.spec (GF := GF) (hG := hG) := by
  unfold txn.WarnOfExpensiveRequest.spec
  simp only [func_unfold]
  exact txn.WarnOfExpensiveRequest.implOk

end link

end EtcdGrove
end Perennial

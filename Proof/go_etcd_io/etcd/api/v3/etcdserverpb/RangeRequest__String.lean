/-
The trust boundary: `etcdserverpb.RangeRequest.String()` (names-only: protobuf's reflective text
format). Unit P4 (2026-10-14).

(etcd-grove#94 N8, 2026-12-15) The table entry is pinned by the package's `Assumptions` to an `opaque`
body (`TrustedCode/`, goose `trusted`): the axiom is `RangeRequest.String.implOk`, of that body, with the model witness
`RangeRequest.String.implOk_witness`, and `RangeRequest.String.wp_proof` is a theorem from it.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__String

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- `RangeRequest.String.spec` (`Spec/go_etcd_io/etcd/api/v3/etcdserverpb/RangeRequest__String.lean`) of a body `impl` in place of the table entry. -/
abbrev RangeRequest.String.implSpec (impl : val) : Prop :=
  ∀ (r : Loc) (o : OpFull),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      txn.rangeRequestIs r o ∗ (∃ rc : EtcdPb.RangeReqC, EtcdPb.rangeReqRoC r rc) }}
    (App (App (Val impl) (Val #r))
      (Val #()))
  {{ (s : GoString), RET #s; True }}

include sem in
/-- **Trust boundary**: `RangeRequest.String.spec` of the `opaque` body `go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest.String.impl` (`TrustedCode/`, goose
`trusted`; etcd-grove#94 N8, 2026-12-15), to which the package's `Assumptions` pin the table entry. Until
then the axiom `RangeRequest.String.wp_proof` over the entry itself, which an instance could bind to another body. -/
axiom RangeRequest.String.implOk [_root_.Perennial.go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions] : RangeRequest.String.implSpec (GF := GF) (hG := hG) _root_.Perennial.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest.String.impl

/-- **A model of `go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest.String.impl`**: the body that returns the empty string has `RangeRequest.String.implSpec`, in every
semantics instance, so interpreting the `opaque` as it turns `RangeRequest.String.implOk` into this theorem. -/
theorem RangeRequest.String.implOk_witness :
    RangeRequest.String.implSpec (GF := GF) (hG := hG)
      (λ: "r", λ: <>, #(go!"") : val) := by
  intro r o
  wp_start
  iapply HΦ
  itrivial

end proof

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- `RangeRequest.String.spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem RangeRequest.String.wp_proof : RangeRequest.String.spec (GF := GF) (hG := hG) := by
  intro r o
  wp_start as Hpre
  wp_apply (RangeRequest.String.implOk r o) $$ [$Hpkg $Hpre]
  iexact HΦ

end link

end EtcdGrove
end Perennial

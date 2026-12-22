/-
The trust boundary: `etcdserverpb.DeleteRangeRequest.String()` (protobuf's reflective text format, `protoimpl.X.MessageStringOf(x)`). The method is pinned by the package's `Assumptions` to an `opaque` body (`TrustedCode/`, goose
`trusted`): the axiom is `DeleteRangeRequest.String.implOk`, of that body, with the model witness
`DeleteRangeRequest.String.implOk_witness`, and `DeleteRangeRequest.String.wp_proof` is a theorem from it.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__String

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- `DeleteRangeRequest.String.spec` of a body `impl` in place of the method. -/
abbrev DeleteRangeRequest.String.implSpec (impl : val) : Prop :=
  ∀ (r : Loc) (c : EtcdPb.DelRangeReqC),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ EtcdPb.delRangeReqRoC r c }}
    (App (App (Val impl) (Val #r)) (Val #()))
  {{ (s : GoString), RET #s; True }}

include sem in
/-- **Trust boundary**: `DeleteRangeRequest.String.spec` of the `opaque` body
`etcdserverpb.DeleteRangeRequest.String.impl` (`TrustedCode/`, goose `trusted`; 2026-12-22), to which the package's
`Assumptions` pin the method. Its docstring there cites the library's source. -/
axiom DeleteRangeRequest.String.implOk [_root_.Perennial.go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions] :
    DeleteRangeRequest.String.implSpec (GF := GF) (hG := hG)
      _root_.Perennial.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest.String.impl

/-- **A model of `etcdserverpb.DeleteRangeRequest.String.impl`**: the body that returns the empty string has
`DeleteRangeRequest.String.implSpec` in every semantics instance. -/
theorem DeleteRangeRequest.String.implOk_witness :
    DeleteRangeRequest.String.implSpec (GF := GF) (hG := hG) (λ: "r", λ: <>, #(go!"") : val) := by
  intro r c
  wp_start
  iapply HΦ
  itrivial

/-- `DeleteRangeRequest.String.spec` from the axiom on the body the `Assumptions` pin the method to. -/
theorem DeleteRangeRequest.String.wp_proof : DeleteRangeRequest.String.spec (GF := GF) (hG := hG) := by
  intro r c
  wp_start as Hpre
  wp_apply (DeleteRangeRequest.String.implOk r c) $$ [$Hpkg $Hpre]
  iexact HΦ

end proof

end EtcdGrove
end Perennial

/-
The trust boundary: `etcdserverpb.loggablePutRequest.String()` (golang/protobuf's `proto.CompactTextString(m)`). The method is pinned by the package's `Assumptions` to an `opaque` body (`TrustedCode/`, goose
`trusted`): the axiom is `loggablePutRequest.String.implOk`, of that body, with the model witness
`loggablePutRequest.String.implOk_witness`, and `loggablePutRequest.String.wp_proof` is a theorem from it.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.loggablePutRequest__String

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

/-- `loggablePutRequest.String.spec` of a body `impl` in place of the method. -/
abbrev loggablePutRequest.String.implSpec (impl : val) : Prop :=
  ∀ (p : Loc) (v : etcdserverpb.loggablePutRequest) (k : List w8),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ p ↦□ v ∗ v.Key' ↦*□ k }}
    (App (App (Val impl) (Val #p)) (Val #()))
  {{ (s : GoString), RET #s; True }}

include sem in
/-- **Trust boundary**: `loggablePutRequest.String.spec` of the `opaque` body
`etcdserverpb.loggablePutRequest.String.impl` (`TrustedCode/`, goose `trusted`; 2026-12-22), to which the package's
`Assumptions` pin the method. Its docstring there cites the library's source. -/
axiom loggablePutRequest.String.implOk [_root_.Perennial.go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions] :
    loggablePutRequest.String.implSpec (GF := GF) (hG := hG)
      _root_.Perennial.go_etcd_io.etcd.api.v3.etcdserverpb.loggablePutRequest.String.impl

/-- **A model of `etcdserverpb.loggablePutRequest.String.impl`**: the body that returns the empty string has
`loggablePutRequest.String.implSpec` in every semantics instance. -/
theorem loggablePutRequest.String.implOk_witness :
    loggablePutRequest.String.implSpec (GF := GF) (hG := hG) (λ: "r", λ: <>, #(go!"") : val) := by
  intro p v k
  wp_start
  iapply HΦ
  itrivial

/-- `loggablePutRequest.String.spec` from the axiom on the body the `Assumptions` pin the method to. -/
theorem loggablePutRequest.String.wp_proof : loggablePutRequest.String.spec (GF := GF) (hG := hG) := by
  intro p v k
  wp_start as Hpre
  wp_apply (loggablePutRequest.String.implOk p v k) $$ [$Hpkg $Hpre]
  iexact HΦ

end proof

end EtcdGrove
end Perennial

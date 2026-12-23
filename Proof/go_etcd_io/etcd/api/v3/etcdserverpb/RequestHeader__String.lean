/-
The trust boundary: `etcdserverpb.RequestHeader.String()` (protobuf's `protoimpl.X.MessageStringOf(x)`). The method is pinned by the
package's `Assumptions` to an `opaque` body (`TrustedCode/`, goose `trusted`): the axiom is `RequestHeader.String.implOk`, of that body,
with the model witness `RequestHeader.String.implOk_witness`, and `RequestHeader.String.wp_proof` is a theorem from it. (as-warnof, 2026-12-23;
coordinator-E, mit-pdos/etcd-grove#102 comment 8007309076. The Go test: `notes/axiom-review/irr-stringer-gotest/`.)
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RequestHeader__String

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

/-- `RequestHeader.String.spec` of a body `impl` in place of the method: on a nil header (it returns `"<nil>"`), or one whose fields are read-only and whose unknown fields are read-only and
well-formed (prototext panics on malformed ones), its hidden `state` cell shared (`pbLvRo`: `ProtoReflect` loads
and stores it atomically), it returns a string. -/
abbrev RequestHeader.String.implSpec (impl : val) : Prop :=
  ∀ (h : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      (⌜h = null⌝ ∨ ∃ c : EtcdPb.ReqHeaderC, EtcdPb.reqHeaderCells h c ∗
        EtcdPb.pbLvRo etcdserverpb.RequestHeader h c.uf ∗ ⌜ufWire EtcdPb.reqHeaderSchema c.uf⌝) }}
    (App (App (Val impl) (Val #h)) (Val #()))
  {{ (s : GoString), RET #s; True }}

include sem in
/-- **Trust boundary**: `RequestHeader.String.spec` of the `opaque` body `etcdserverpb.RequestHeader.String.impl` (`TrustedCode/`, goose
`trusted`; 2026-12-23), to which the package's `Assumptions` pin the method. Its docstring there cites the library's
source. -/
axiom RequestHeader.String.implOk [_root_.Perennial.go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions] :
    RequestHeader.String.implSpec (GF := GF) (hG := hG)
      _root_.Perennial.go_etcd_io.etcd.api.v3.etcdserverpb.RequestHeader.String.impl

/-- **A model of `etcdserverpb.RequestHeader.String.impl`**: the body that returns the empty string has
`RequestHeader.String.implSpec` in every semantics instance. -/
theorem RequestHeader.String.implOk_witness :
    RequestHeader.String.implSpec (GF := GF) (hG := hG) (λ: "x", λ: <>, #(go!"") : val) := by
  intro h
  wp_start
  iapply HΦ
  itrivial

/-- `RequestHeader.String.spec` from the axiom on the body the `Assumptions` pin the method to. -/
theorem RequestHeader.String.wp_proof : RequestHeader.String.spec (GF := GF) (hG := hG) := by
  intro h
  wp_start as Hpre
  wp_apply (RequestHeader.String.implOk h) $$ [$Hpkg $Hpre]
  iexact HΦ

end proof

end EtcdGrove
end Perennial

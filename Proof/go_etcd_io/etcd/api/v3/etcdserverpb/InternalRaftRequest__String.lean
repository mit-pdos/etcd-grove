/-
The trust boundary: `etcdserverpb.InternalRaftRequest.String()` (protobuf's `protoimpl.X.MessageStringOf(x)`). The method is pinned by the
package's `Assumptions` to an `opaque` body (`TrustedCode/`, goose `trusted`): the axiom is `InternalRaftRequest.String.implOk`, of that body,
with the model witness `InternalRaftRequest.String.implOk_witness`, and `InternalRaftRequest.String.wp_proof` is a theorem from it. (as-warnof, 2026-12-23;
coordinator-E, mit-pdos/etcd-grove#102 comment 8007309076. The Go test: `notes/axiom-review/irr-stringer-gotest/`.)
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.InternalRaftRequest__String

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

/-- `InternalRaftRequest.String.spec` of a body `impl` in place of the method: on a decoded request, every exported field read-only (`internalRaftRequestFullIs`) and every level's unknown fields read-only and
well-formed and its hidden `state` cell shared (`ProtoReflect` loads and stores it atomically), its transaction's
nesting within the decoder's bound (`irrUfIs`), it returns a string. -/
abbrev InternalRaftRequest.String.implSpec (impl : val) : Prop :=
  ∀ (p : Loc) (rq : apply.IRRModel),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      apply.internalRaftRequestFullIs p rq ∗ apply.irrUfIs p rq }}
    (App (App (Val impl) (Val #p)) (Val #()))
  {{ (s : GoString), RET #s; True }}

include sem in
/-- **Trust boundary**: `InternalRaftRequest.String.spec` of the `opaque` body `etcdserverpb.InternalRaftRequest.String.impl` (`TrustedCode/`, goose
`trusted`; 2026-12-23), to which the package's `Assumptions` pin the method. Its docstring there cites the library's
source. -/
axiom InternalRaftRequest.String.implOk [_root_.Perennial.go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions] :
    InternalRaftRequest.String.implSpec (GF := GF) (hG := hG)
      _root_.Perennial.go_etcd_io.etcd.api.v3.etcdserverpb.InternalRaftRequest.String.impl

/-- **A model of `etcdserverpb.InternalRaftRequest.String.impl`**: the body that returns the empty string has
`InternalRaftRequest.String.implSpec` in every semantics instance. -/
theorem InternalRaftRequest.String.implOk_witness :
    InternalRaftRequest.String.implSpec (GF := GF) (hG := hG) (λ: "x", λ: <>, #(go!"") : val) := by
  intro p rq
  wp_start
  iapply HΦ
  itrivial

/-- `InternalRaftRequest.String.spec` from the axiom on the body the `Assumptions` pin the method to. -/
theorem InternalRaftRequest.String.wp_proof : InternalRaftRequest.String.spec (GF := GF) (hG := hG) := by
  intro p rq
  wp_start as Hpre
  wp_apply (InternalRaftRequest.String.implOk p rq) $$ [$Hpkg $Hpre]
  iexact HΦ

end proof

end EtcdGrove
end Perennial

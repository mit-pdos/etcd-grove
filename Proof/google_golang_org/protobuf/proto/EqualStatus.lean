/-
`proto.Equal` of two `*spb.Status`: protobuf's `proto` is names-only and `Equal` works by
reflection (see the spec): an axiom. Lean-first (no Rocq counterpart). Review:
`notes/axiom-review/proto-equal-status.md`.

(etcd-grove#94 N8, 2026-12-15) The table entry is pinned by the package's `Assumptions` to an `opaque`
body (`TrustedCode/`, goose `trusted`): the axiom is `proto.EqualStatus.implOk`, of that body, with the model witness
`proto.EqualStatus.implOk_witness`, and `proto.EqualStatus.wp_proof` is a theorem from it.
-/
module

public import Spec.google_golang_org.protobuf.proto.EqualStatus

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
variable [package_sem : google_golang_org.protobuf.proto.Assumptions]

/-- `proto.EqualStatus.spec` (`Spec/google_golang_org/protobuf/proto/EqualStatus.lean`) of a body `impl` in place of the table entry. -/
abbrev proto.EqualStatus.implSpec (impl : val) : Prop :=
  ∀ (p q : Loc) (c c' : w32) (m m' : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗
      status.pbStatusRO p c m ∗ status.pbStatusRO q c' m' }}
    (App (App (Val impl)
      (Val #(interface.mkOk
        (go.GoType.PointerType google_golang_org.genproto.googleapis.rpc.status.Status.ty) #p)))
      (Val #(interface.mkOk
        (go.GoType.PointerType google_golang_org.genproto.googleapis.rpc.status.Status.ty) #q)))
  {{ (b : Bool), RET #b; ⌜b = true → c = c' ∧ m = m'⌝ }}

include sem in
/-- protobuf's `proto` is not translated; see the comment at the spec.

(etcd-grove#94 N8, 2026-12-15) Stated of the `opaque` body `google_golang_org.protobuf.proto.Equal.impl` (`TrustedCode/`, goose
`trusted`), to which the package's `Assumptions` pin the table entry; until then the axiom
`proto.EqualStatus.wp_proof` over the entry itself, which an instance could bind to another body. -/
axiom proto.EqualStatus.implOk [_root_.Perennial.google_golang_org.protobuf.proto.Assumptions] : proto.EqualStatus.implSpec (GF := GF) (hG := hG) _root_.Perennial.google_golang_org.protobuf.proto.Equal.impl

/-- **A model of `google_golang_org.protobuf.proto.Equal.impl`**: the body that returns `false` has `proto.EqualStatus.implSpec`, in every
semantics instance, so interpreting the `opaque` as it turns `proto.EqualStatus.implOk` into this theorem. -/
theorem proto.EqualStatus.implOk_witness :
    proto.EqualStatus.implSpec (GF := GF) (hG := hG)
      (λ: "x", λ: "y", #false : val) := by
  intro p q c c' m m'
  wp_start
  iapply HΦ
  ipureintro
  intro h
  cases h

end proof

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.protobuf.proto.Assumptions]

/-- `proto.EqualStatus.spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem proto.EqualStatus.wp_proof : proto.EqualStatus.spec (GF := GF) (hG := hG) := by
  unfold proto.EqualStatus.spec
  simp only [func_unfold]
  exact proto.EqualStatus.implOk

end link

end EtcdGrove
end Perennial

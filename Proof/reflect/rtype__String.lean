/-
The trust boundary of `reflect.rtype.String` (see its spec).
(etcd-grove#94 pinP, 2026-12-16) Perennial pins the method table entry to an `opaque` body
(`Perennial/TrustedCode/reflect.lean`, goose `trusted`; `rtype.TypeAssumptions.String_unfold`): the axiom
is `reflect.rtype.String.implOk`, of that body, with the model witness `reflect.rtype.String.implOk_witness`,
and `reflect.rtype.String.wp_proof` is a theorem from it. Until then the axiom was
`reflect.rtype.String.wp_proof` over the names-only entry (reviewed, axiom skill, 2026-11-24: sound; Go's
`(*rtype).String()` never panics on a non-nil type, and the model's `rtype.mk (go.tok T)` is never nil).
-/
module

public import Spec.reflect.rtype__String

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

/-- `reflect.rtype.String.spec` of a body `impl` in place of the table entry (a method body takes the
receiver, then the arguments). -/
abbrev reflect.rtype.String.implSpec (impl : val) : Prop :=
  ∀ (T : go.GoType),
  {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
    (App (App (Val impl) (Val #(_root_.Perennial.reflect.rtype.mk (go.tok T)))) (Val #()))
  {{ (s : GoString), RET #s; True }}

include sem in
/-- The trust boundary (see the spec's file header; go1.26.11 `reflect/type.go`, `(*rtype).String`).
(etcd-grove#94 pinP, 2026-12-16) Stated of the `opaque` body `reflect.rtype.String.impl`, to which
`reflect.Assumptions` pin the table entry. -/
axiom reflect.rtype.String.implOk [_root_.Perennial.reflect.Assumptions] :
  reflect.rtype.String.implSpec (GF := GF) (hG := hG) _root_.Perennial.reflect.rtype.String.impl

/-- **A model of `reflect.rtype.String.impl`**: the body that returns `""` has the spec, in every
semantics instance. -/
theorem reflect.rtype.String.implOk_witness :
    reflect.rtype.String.implSpec (GF := GF) (hG := hG) (λ: "t", λ: <>, #(go!"") : val) := by
  intro T
  wp_start
  iapply HΦ
  itrivial

end proof

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.reflect.Assumptions]

/-- `reflect.rtype.String.spec` from the axiom on the body `reflect.Assumptions` pin the entry to. -/
theorem reflect.rtype.String.wp_proof : reflect.rtype.String.spec (GF := GF) (hG := hG) := by
  intro T
  wp_start
  wp_apply (reflect.rtype.String.implOk T) $$ [$Hpkg]
  iintro %s -
  iapply HΦ
  itrivial

end link

end EtcdGrove
end Perennial

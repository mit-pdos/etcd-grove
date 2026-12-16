/-
**`k8s.io/apimachinery/pkg/util/validation`'s names-only functions and methods over `opaque` bodies**
(etcd-grove#94 N9b, 2026-12-15; coordinator-E's batch plan 7742304004). Each function the proofs call but
goose does not translate, whose axiom named the table entry (`X.wp_proof`), is goose `trusted`
(`Code/k8s_io/apimachinery/pkg/util/validation.toml`): its body is an `opaque X.impl` (`TrustedCode/k8s_io/apimachinery/pkg/util/validation.lean`), the same
in every semantics instance, to which the package's `Assumptions` pin the entry (`FuncUnfold`/`MethodUnfold`).
`X.implSpec impl` is `X.spec` with the body `impl` in place of the entry, the axiom `X.implOk` is
`X.implSpec X.impl`, and `X.wp_proof : X.spec` is a theorem from it. Witnesses: `ImplOkWitness.lean`
where one exists (`notes/axiom-review/pinN9b-k8s.md`).
-/
module

public import Spec.k8s_io.apimachinery.pkg.util.validation.IsDNS1123Subdomain
public import Spec.k8s_io.apimachinery.pkg.util.validation.IsDomainPrefixedKey

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace validation

open Iris Iris.BI

section stmts
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.k8s_io.apimachinery.pkg.util.validation.field.Assumptions]

omit package_sem in
/-- `IsDNS1123Subdomain.spec` of the body `impl` in place of the table entry (etcd-grove#94 N9b). -/
abbrev IsDNS1123Subdomain.implSpec (impl : val) : Prop :=
  ∀ (v : GoString),
  {{ (True : IProp GF) }}
    (App (Val impl)
      (Val #v))
  {{ (s : GoSlice), RET #s; ∃ msgs : List GoString, s ↦* msgs }}

/-- `IsDomainPrefixedKey.spec` of the body `impl` in place of the table entry (etcd-grove#94 N9b). -/
abbrev IsDomainPrefixedKey.implSpec (impl : val) : Prop :=
  ∀ (fp : Loc) (key : GoString),
  {{ (True : IProp GF) }}
    (App (App (Val impl)
      (Val #fp)) (Val #key))
  {{ (s : GoSlice), RET #s; ∃ errs : List Loc, s ↦* errs ∗ [∗list] e ∈ errs, field.errorOk e }}

end stmts

section axioms
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.k8s_io.apimachinery.pkg.util.validation.field.Assumptions]

omit package_sem in
include sem in
/-- The trust boundary of `IsDNS1123Subdomain` (until etcd-grove#94 N9b the axiom `IsDNS1123Subdomain.wp_proof`, over the table entry);
see its spec (`Spec/k8s_io/apimachinery/pkg/util/validation/IsDNS1123Subdomain.lean`) and its proof file. -/
axiom IsDNS1123Subdomain.implOk [_root_.Perennial.k8s_io.apimachinery.pkg.util.validation.Assumptions] : IsDNS1123Subdomain.implSpec (GF := GF) (hG := hG) k8s_io.apimachinery.pkg.util.validation.IsDNS1123Subdomain.impl

include sem in
/-- The trust boundary of `IsDomainPrefixedKey` (until etcd-grove#94 N9b the axiom `IsDomainPrefixedKey.wp_proof`, over the table entry);
see its spec (`Spec/k8s_io/apimachinery/pkg/util/validation/IsDomainPrefixedKey.lean`) and its proof file. -/
axiom IsDomainPrefixedKey.implOk [_root_.Perennial.k8s_io.apimachinery.pkg.util.validation.Assumptions]
    [_root_.Perennial.k8s_io.apimachinery.pkg.util.validation.field.Assumptions] : IsDomainPrefixedKey.implSpec (GF := GF) (hG := hG) k8s_io.apimachinery.pkg.util.validation.IsDomainPrefixedKey.impl

end axioms

end validation
end EtcdGrove
end Perennial

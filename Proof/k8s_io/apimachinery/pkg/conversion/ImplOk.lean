/-
**`k8s.io/apimachinery/pkg/conversion`'s names-only functions and methods over `opaque` bodies**
(etcd-grove#94 N9b, 2026-12-15; coordinator-E's batch plan 7742304004). Each function the proofs call but
goose does not translate, whose axiom named the table entry (`X.wp_proof`), is goose `trusted`
(`Code/k8s_io/apimachinery/pkg/conversion.toml`): its body is an `opaque X.impl` (`TrustedCode/k8s_io/apimachinery/pkg/conversion.lean`), the same
in every semantics instance, to which the package's `Assumptions` pin the entry (`FuncUnfold`/`MethodUnfold`).
`X.implSpec impl` is `X.spec` with the body `impl` in place of the entry, the axiom `X.implOk` is
`X.implSpec X.impl`, and `X.wp_proof : X.spec` is a theorem from it. Witnesses: `ImplOkWitness.lean`
(`notes/axiom-review/pinN9b-k8s.md`).
-/
module

public import Spec.k8s_io.apimachinery.pkg.conversion.EnforcePtr

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI reflectM

section stmts
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [reflect.Assumptions]

/-- `conversion.EnforcePtr.spec` of the body `impl` in place of the table entry (etcd-grove#94 N9b). -/
abbrev conversion.EnforcePtr.implSpec (impl : val) : Prop :=
  ∀ (T : go.GoType) (p : Loc), go.layoutModelled T = false →
  (∃ k : Nat, go.kindOf (_root_.Perennial.underlying T) = some k) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apimachinery.pkg.conversion ∗ ⌜p ≠ null⌝ }}
    (App (Val impl)
      (Val #(interface.mkOk (go.GoType.PointerType T) #p : GoInterface)))
  {{ (v : _root_.Perennial.reflect.Value) (err : GoInterface), RET (PairV #v #err);
      ⌜err = GoInterface.nil ∧ reflElem v T p⌝ }}

end stmts

section axioms
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [reflect.Assumptions]

include sem in
/-- The trust boundary of `conversion.EnforcePtr` (until etcd-grove#94 N9b the axiom `conversion.EnforcePtr.wp_proof`, over the table entry);
see its spec (`Spec/k8s_io/apimachinery/pkg/conversion/EnforcePtr.lean`) and its proof file. It takes the reflection
extension (`[HasExt reflectExt]`): the real body's `reflect.ValueOf` and `Value.Elem` run on it. Witness:
`conversion.EnforcePtr.implOk_witness` (`ImplOkWitness.lean`). -/
axiom conversion.EnforcePtr.implOk [_root_.Perennial.k8s_io.apimachinery.pkg.conversion.Assumptions] [HasExt reflectExt]
    [_root_.Perennial.reflect.Assumptions] : conversion.EnforcePtr.implSpec (GF := GF) (hG := hG) k8s_io.apimachinery.pkg.conversion.EnforcePtr.impl

end axioms

end EtcdGrove
end Perennial

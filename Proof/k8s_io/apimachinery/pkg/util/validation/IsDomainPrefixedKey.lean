/-
`validation.IsDomainPrefixedKey(fldPath, key)` (apimachinery, names only): **the trust boundary**.
The axiom (see its docstring for why it is faithful). Lean-first (no Rocq counterpart).
-/
module

public import Spec.k8s_io.apimachinery.pkg.util.validation.IsDomainPrefixedKey
public import Proof.k8s_io.apimachinery.pkg.util.validation.ImplOkWitness

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace validation

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode 

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [pkg_sem_own : _root_.Perennial.k8s_io.apimachinery.pkg.util.validation.Assumptions]
variable [package_sem : _root_.Perennial.k8s_io.apimachinery.pkg.util.validation.field.Assumptions]

/- **The trust boundary.** `IsDomainPrefixedKey(fldPath, key)` (`validation.go`) checks `key` against a regular
expression and DNS-1123 rules and returns a new `field.ErrorList` (a slice of `*field.Error`) of
the violations, `nil` if none; it builds the errors with `fldPath.String()`, which reads the path
the caller made with `field.NewPath` (read-only, a fresh path). No panic for any key. Each error is
`field.Required(fldPath, "")` or `field.Invalid(fldPath, key, msg)`: a fresh `*field.Error` of type
`FieldValueRequired`/`FieldValueInvalid` whose bad value is a string (`""`, `key`), which nothing
writes after (`field.errorOk`, read-only: the caller gets no write permission). -/
/-- `IsDomainPrefixedKey.spec` from its trust-boundary axiom `IsDomainPrefixedKey.implOk` (`ImplOk.lean`) on the body the
`Assumptions` pin the entry to (etcd-grove#94 N9b, 2026-12-15; until then this was the axiom). -/
theorem IsDomainPrefixedKey.wp_proof : IsDomainPrefixedKey.spec (GF := GF) (hG := hG) := by
  unfold IsDomainPrefixedKey.spec
  simp only [func_unfold]
  exact IsDomainPrefixedKey.implOk

end proof

end validation
end EtcdGrove
end Perennial

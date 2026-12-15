/-
`validation.IsDNS1123Subdomain(value)` (apimachinery, names only): **the trust boundary**. The
axiom (see its docstring for why it is faithful). Lean-first (no Rocq counterpart).
-/
module

public import Spec.k8s_io.apimachinery.pkg.util.validation.IsDNS1123Subdomain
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
variable [package_sem : _root_.Perennial.k8s_io.apimachinery.pkg.util.validation.Assumptions]

/- **The trust boundary.** `IsDNS1123Subdomain(value)` (`validation.go`) returns a new slice of error messages
(`nil` if `value` is a DNS-1123 subdomain): a length check and a precompiled regular expression
(`dns1123SubdomainRegexp`, a package variable that its initializer sets and nothing writes). No
panic for any string. -/
/-- `IsDNS1123Subdomain.spec` from its trust-boundary axiom `IsDNS1123Subdomain.implOk` (`ImplOk.lean`) on the body the
`Assumptions` pin the entry to (etcd-grove#94 N9b, 2026-12-15; until then this was the axiom). -/
theorem IsDNS1123Subdomain.wp_proof : IsDNS1123Subdomain.spec (GF := GF) (hG := hG) := by
  unfold IsDNS1123Subdomain.spec
  simp only [func_unfold]
  exact IsDNS1123Subdomain.implOk

end proof

end validation
end EtcdGrove
end Perennial

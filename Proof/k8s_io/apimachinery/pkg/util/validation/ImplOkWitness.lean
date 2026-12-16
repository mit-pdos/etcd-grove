/-
**Witnesses of `k8s.io/apimachinery/pkg/util/validation`'s `implOk` axioms** (etcd-grove#94 N9b, 2026-12-15): `X.implSpec` of a concrete
model body, proved in every semantics instance with Lean's three axioms only, so that reading the opaque
`X.impl` as the model turns the axiom into a theorem (coordinator-E 7742304004, 7742502006).
`IsDNS1123Subdomain`, `IsDomainPrefixedKey`: the models return `nil` (no violation), which the real functions return for a valid name or key.
-/
module

public import Proof.k8s_io.apimachinery.pkg.util.validation.ImplOk

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace validation

open Iris Iris.BI Iris.ProofMode

section witnesses
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.k8s_io.apimachinery.pkg.util.validation.field.Assumptions]

omit package_sem in
/-- `IsDNS1123Subdomain`'s model: no messages (a `nil` slice). -/
theorem IsDNS1123Subdomain.implOk_witness :
    IsDNS1123Subdomain.implSpec (GF := GF) (hG := hG) (λ: "v", #slice.nil : val) := by
  intro v
  wp_start
  iapply HΦ
  iexists []
  iapply ownSlice_nil

/-- `IsDomainPrefixedKey`'s model: no errors (a `nil` `ErrorList`). -/
theorem IsDomainPrefixedKey.implOk_witness :
    IsDomainPrefixedKey.implSpec (GF := GF) (hG := hG) (λ: "fp", λ: "key", #slice.nil : val) := by
  intro fp key
  wp_start
  iapply HΦ
  iexists []
  isplitl
  · iapply ownSlice_nil
  · iapply BigSepL.bigSepL_nil.2; iempintro

end witnesses

end validation
end EtcdGrove
end Perennial

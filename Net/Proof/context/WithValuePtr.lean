/-
`context.WithValue` on a pointer-typed key (`Net/Spec/context/WithValuePtr.lean`,
`context.WithValue.specPtr`): a corollary of Perennial's `context.WithValue.spec` (pointer types are
comparable, `reflect.comparableN_pointer`).
-/
module

public import Net.Spec.context.WithValuePtr
public import Perennial.Proof.context.Link

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : context.Assumptions]

/-- `context.WithValue` meets `context.WithValue.specPtr` (the spec file's header: what Go does):
Perennial's `context.WithValue.spec` (`WithValue` translated with its body, over the trusted model of
`reflectlite.rtype.Comparable`) at a pointer key, comparable at fuel 1. Until 2026-12-02 a
trust-boundary axiom (Perennial translated `WithValue` names-only; `notes/perennial-changes.md`,
"`context.WithValue` translated with its body"). -/
theorem context.WithValue.wp_proofPtr [HasExt reflectExt] :
    context.WithValue.specPtr (GF := GF) (hG := hG) := fun parent kt k v =>
  context.wp_WithValue parent ⟨go.GoType.PointerType kt, #k⟩ v 1 (reflect.comparableN_pointer 0 kt)

end proof

end Perennial

/-
Proof of `Spec/go_opentelemetry_io/otel/attribute/Key__String.lean` over the real code (2026-12-24).
-/
module

public import Spec.go_opentelemetry_io.otel.attribute.Key__String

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
variable [package_sem : go_opentelemetry_io.otel.«attribute».Assumptions]

theorem «attribute».Key.String.wp_proof : «attribute».Key.String.spec (GF := GF) (hG := hG) := by
  intro k v
  wp_start
  haveI : go.NotInterface go.string := ⟨trivial⟩
  repeat (first | wp_auto | (wp_method_call; wp_call) | (wp_func_call; wp_call))
  iapply HΦ
  ipureintro
  exact ⟨rfl, rfl⟩

end proof

end EtcdGrove
end Perennial

/-
Proof of `Spec/slices/Contains.lean`: `Index(s, v) >= 0`. Lean-first.
-/
module

public import Spec.slices.Contains
public import Spec.slices.Index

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
variable [package_sem : _root_.Perennial.slices.Assumptions]
theorem slices.Contains.wp_proof (wp_Index : slices.Index.spec (GF := GF) (hG := hG)) :
    slices.Contains.spec (GF := GF) (hG := hG) := by
  intro S _ s dq xs v
  wp_start as Hs
  wp_auto
  wp_apply wp_Index s dq xs v $$ Hs as %i ⟨Hs, %Hi⟩
  iapply HΦ
  iframe
  ipureintro
  rw [decide_eq_true_iff]
  rcases Hi with ⟨rfl, hv⟩ | ⟨h0, hi, -⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h hv⟩
  · exact ⟨fun _ => List.mem_of_getElem? hi, fun _ => h0⟩

end proof

end EtcdGrove
end Perennial

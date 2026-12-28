/-
**`slices.Compact.spec` (`Spec/slices/Compact.lean`) from Perennial's proof over the translated `slices`** (p2-mainlibs, 2026-12-28;
mit-pdos/perennial#779, in the pin): `slices.wp_Compact_eq` (`Perennial/Proof/slices/Results.lean`) at `[]string`, whose
`compactBy` of equality is `slices.compact` (`slices.compact_eq_compactBy`) and whose zero string is `""`. Linking tier (it applies a
`Link`'s result).
-/
module

public import Spec.slices.Compact
public import Perennial.Proof.slices.Results

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

theorem slices.compact_cons (x : GoString) :
    ∀ l : List GoString, slices.compact (x :: l) = x :: _root_.Perennial.slices.compactAfter (fun a b => decide (a = b)) x l
  | [] => rfl
  | y :: l => by
    have ih := slices.compact_cons y l
    unfold slices.compact
    rw [ih]
    by_cases h : x = y
    · subst h; simp [_root_.Perennial.slices.compactAfter]
    · have h' : ¬ y = x := fun e => h e.symm
      simp [_root_.Perennial.slices.compactAfter, h, h']

/-- `slices.compact` is Perennial's `compactBy` of equality. -/
theorem slices.compact_eq_compactBy :
    ∀ xs : List GoString, slices.compact xs = _root_.Perennial.slices.compactBy (fun a b => decide (a = b)) xs
  | [] => rfl
  | x :: l => by rw [slices.compact_cons]; rfl

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.slices.Assumptions]

/-- `slices.Compact.spec`, from Perennial's `slices.wp_Compact_eq` (see the file header). -/
theorem slices.Compact.spec_holds : slices.Compact.spec (GF := GF) (hG := hG) := by
  intro S _ s xs
  rw [slices.compact_eq_compactBy]
  exact _root_.Perennial.slices.wp_Compact_eq (GF := GF) (hG := hG) (Et := go.string) (S := S) s xs

end linked

end EtcdGrove
end Perennial

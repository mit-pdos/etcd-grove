/-
Facts of `slices.compact` (`Spec/slices/Compact.lean`), what `slices.Compact` makes of a list of strings: the same members,
no more elements, and strictly increasing if the list was sorted. Lean-first.
-/
module

public import Spec.slices.Compact
public import Perennial.Golang.Theory.SliceBounds

@[expose] public section

namespace Perennial
namespace EtcdGrove

/-- The same members. -/
theorem slices.mem_compact (p : GoString) : ∀ xs : List GoString, p ∈ slices.compact xs ↔ p ∈ xs
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | x :: y :: l => by
    have ih := slices.mem_compact p (y :: l)
    unfold slices.compact
    split
    · rename_i h; subst h; rw [ih]; simp
    · rw [List.mem_cons, ih, List.mem_cons (a := p) (b := x)]

theorem slices.compact_length_le : ∀ xs : List GoString, (slices.compact xs).length ≤ xs.length
  | [] => Nat.le_refl _
  | [_] => Nat.le_refl _
  | x :: y :: l => by
    have ih := slices.compact_length_le (y :: l)
    unfold slices.compact
    split
    · exact Nat.le_succ_of_le ih
    · simpa using ih

/-- A sorted list compacted is strictly increasing. -/
theorem slices.compact_pairwise : ∀ xs : List GoString, xs.Pairwise (fun a b => ¬ go.GoStringLt b a) →
    (slices.compact xs).Pairwise go.GoStringLt
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: l, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    have ih := slices.compact_pairwise (y :: l) h2
    unfold slices.compact
    split
    · exact ih
    · rename_i hne
      refine List.pairwise_cons.2 ⟨fun z hz => ?_, ih⟩
      rw [slices.mem_compact] at hz
      have hxy : go.GoStringLt x y := by
        rcases Classical.em (go.GoStringLt x y) with h' | h'
        · exact h'
        · exact absurd (go.goStringLt_eq_of_not_lt h' (h1 y (List.mem_cons_self ..))) hne
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hxy
      rcases Classical.em (go.GoStringLt x z) with h' | h'
      · exact h'
      · have e := go.goStringLt_eq_of_not_lt h' (h1 z (List.mem_cons_of_mem _ hz))
        subst e
        exact absurd hxy ((List.pairwise_cons.1 h2).1 x hz)

end EtcdGrove
end Perennial

/-
Ported from dsverify-lab examples/gryff/proof/GryffProof/H1/SortPure.lean (run gryff-bump-1, lab master 915f964; notes/dsv-gryff.md).

Unit H1b: the insertion sort of the lab's trusted `sort.Slice` model (`Harness/Code/sort_extra.lean`)
on `[]int32` with `less = (<)`, as pure invariants: its result is `mergeSort` by `sle`. Here only
`srt_perm_eq` is used (`H1/Sort.lean`: `slices.Sort`'s result is `mergeSort`'s).
-/
module

public import Gryff.Proof.gryff.Model.Types

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.gryff.replica2.sortp

open Perennial.gryff.model (sle slt)

/-- Sorted by `sle`. -/
def Srt (l : List w32) : Prop := l.Pairwise (fun a b => sle a b = true)

theorem sle_trans (a b c : w32) (h1 : sle a b = true) (h2 : sle b c = true) : sle a c = true := by
  simp only [sle, decide_eq_true_eq] at *; omega

theorem sle_total (a b : w32) : (sle a b || sle b a) = true := by
  simp only [sle, Bool.or_eq_true, decide_eq_true_eq]; omega

theorem sle_antisymm (a b : w32) (h1 : sle a b = true) (h2 : sle b a = true) : a = b := by
  simp only [sle, sint.Z, decide_eq_true_eq] at h1 h2
  exact BitVec.eq_of_toInt_eq (by omega)

/-- A sorted permutation is `mergeSort`'s. -/
theorem srt_perm_eq (xs ys : List w32) (hs : Srt ys) (hp : ys.Perm xs) :
    ys = xs.mergeSort (fun a b => sle a b) := by
  apply List.Perm.eq_of_pairwise (le := fun a b => sle a b = true)
  · intro a b _ _ h1 h2; exact sle_antisymm a b h1 h2
  · exact hs
  · exact List.pairwise_mergeSort (fun a b c => sle_trans a b c) sle_total xs
  · exact hp.trans (List.mergeSort_perm xs _).symm

end Perennial.gryff.replica2.sortp

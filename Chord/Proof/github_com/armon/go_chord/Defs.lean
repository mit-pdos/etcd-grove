/- Lean-first (no Rocq counterpart).

**go-chord's internal vocabulary** (the go-chord prover's; not part of the frozen interface): what
its internal specs (`Chord/Spec/github_com/armon/go_chord/*`, beyond the six cross-package ones) are
written in, besides `Api.lean`'s slot bodies.

* `errOk e`: the error `e` is `nil` or one that `fmt` may format under `%s` (its `Error()` has a
  spec and needs nothing): what `fmt.Errorf("... %s", err)` and `mergeErrors` need of the errors
  go-chord passes on (persistent).
* `vnPrefix ok ps`: a list of vnode pointers that is non-nils, each `ok`, then nils (an answer of
  `FindSuccessors` before `Lookup` trims it).
-/
module

public import Chord.Proof.github_com.armon.go_chord.Api
public import Perennial.Proof.fmt.Args

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Net

namespace github_com.armon.go_chord

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- **The error `e` can be formatted** by `%s` (persistent): `nil`, or a value whose `Error()`
`fmt` may call (`fmt.argOk`). -/
def errOk (e : GoInterface) : IProp GF := fmt.argOk e

instance errOk_persistent (e : GoInterface) : Persistent (errOk (GF := GF) e) := by
  unfold errOk; infer_instance

theorem errOk_nil : ⊢ errOk (GF := GF) interface.nil := by
  unfold errOk fmt.argOk; itrivial

/-- **Vnode pointers, non-nils (each `ok`) then nils** (persistent). -/
def vnPrefix (ok : VnodeV → Prop) (ps : List Loc) : IProp GF :=
  iprop(∃ a b : List Loc, ⌜ps = a ++ b ∧ (∀ p ∈ a, p ≠ null) ∧ ∀ p ∈ b, p = null⌝ ∗
    [∗list] p ∈ a, vnodePtr ok p)

instance vnPrefix_persistent (ok : VnodeV → Prop) (ps : List Loc) :
    Persistent (vnPrefix (GF := GF) ok ps) := by
  unfold vnPrefix; infer_instance

end defs

/-! ### The shape of a `vnPrefix` list, trimmed from its end -/

/-- Dropping a nil last element of non-nils-then-nils leaves non-nils-then-nils, with the same
non-nils. -/
theorem nilsuffix_dropLast {qs a b : List Loc} {q : Loc} (h : qs = a ++ b)
    (ha : ∀ p ∈ a, p ≠ null) (hb : ∀ p ∈ b, p = null) (hq : qs[qs.length - 1]? = some q)
    (hqn : q = null) : ∃ b', qs.dropLast = a ++ b' ∧ ∀ p ∈ b', p = null := by
  by_cases hbe : b = []
  · subst hbe
    simp only [List.append_nil] at h
    subst h
    have hmem : q ∈ qs := List.mem_of_getElem? hq
    exact absurd hqn (ha q hmem)
  · refine ⟨b.dropLast, ?_, ?_⟩
    · rw [h, List.dropLast_append_of_ne_nil hbe]
    · intro p hp
      exact hb p (List.dropLast_subset b hp)

/-- A non-nil last element of non-nils-then-nils: there are no nils. -/
theorem nilsuffix_last_nonnull {qs a b : List Loc} {q : Loc} (h : qs = a ++ b)
    (hb : ∀ p ∈ b, p = null) (hq : qs[qs.length - 1]? = some q) (hqn : q ≠ null) : b = [] := by
  by_cases hbe : b = []
  · exact hbe
  exfalso
  apply hqn
  apply hb
  subst h
  have hlen : (a ++ b).length - 1 = a.length + (b.length - 1) := by
    have : b.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hbe
    simp only [List.length_append]; omega
  rw [hlen, List.getElem?_append_right (by omega)] at hq
  simp only [Nat.add_sub_cancel_left] at hq
  exact List.mem_of_getElem? hq

end github_com.armon.go_chord

end Perennial

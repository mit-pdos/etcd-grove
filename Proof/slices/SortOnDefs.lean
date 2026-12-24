/-
**A comparison function that is right only on some elements** (real start-up, 2026-12-24; Lean-first).

Perennial's `slices.SortFunc.spec` takes `cmpImplements R cmp`: `cmp x y` returns for *all* `x y` of the
element's type. A comparison of pointers by what they point to (Go's `sortFlags`: `[]*Flag` by `Name`) has no
such spec: on a nil or foreign pointer it panics. `cmpImplementsOn P R cmp` asks it for elements that satisfy
`P` only, and `SortFunc.specOn` (`Spec/slices/SortFuncOn.lean`) sorts any slice whose elements satisfy `P`.

The proofs (`Proof/slices/*CmpFuncOn.lean`) are Perennial's, with the elements compared shown to satisfy `P`.
The general form belongs in Perennial (`notes/perennial-changes.md`); these files go once it is there.
-/
module

public import Perennial.Proof.slices.PdqSortBasics

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace slices

theorem onPerm {E : Type} {P : E → Prop} {xs xs' : List E} (HP : ∀ x ∈ xs, P x) (h : xs ≡ₚ xs') :
    ∀ x ∈ xs', P x := fun _ hx => HP _ (h.mem_iff.2 hx)

theorem onLookup {E : Type} {P : E → Prop} {xs xs' : List E} {i : Nat} {x : E} (HP : ∀ x ∈ xs, P x)
    (h : xs ≡ₚ xs') (hx : xs'[i]? = some x) : P x := onPerm HP h _ (List.mem_of_getElem? hx)

/-- Closes "every element satisfies `P`" for a list whose elements do, or a permutation of one. (The hypotheses are
found by `assumption`.) -/
macro "sort_on" : tactic => `(tactic| first
  | assumption
  | exact onPerm (by assumption) (by assumption))

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable {E : Type}
variable (P : E → Prop) (R : E → E → Prop)

/-- The comparison function implements `R` on the elements that satisfy `P`. -/
def cmpImplementsOn (cmp_code : GoFunc) : IProp GF :=
  iprop(∀ (x y : E),
    {{ ⌜P x ∧ P y⌝ }}
      (App (App (Val #cmp_code) (Val #x)) (Val #y))
    {{ (r : w64), RET #r; ⌜sint.Z r < 0 ↔ R x y⌝ }})

instance cmpImplementsOn_persistent (cmp_code : GoFunc) :
    Persistent (cmpImplementsOn (GF := GF) P R cmp_code) := by
  unfold cmpImplementsOn; infer_instance

theorem cmpImplementsOn_elim (cmp_code : GoFunc) :
    cmpImplementsOn (GF := GF) P R cmp_code ⊢ iprop(∀ (x y : E),
      {{ ⌜P x ∧ P y⌝ }}
        (App (App (Val #cmp_code) (Val #x)) (Val #y))
      {{ (r : w64), RET #r; ⌜sint.Z r < 0 ↔ R x y⌝ }}) := by
  unfold cmpImplementsOn; exact .rfl

end proof

end slices

end Perennial

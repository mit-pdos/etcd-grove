/-
`sort.Sort` over a `sort.Interface` whose `Less` answers anything (the lease-read plan, S2,
2026-10-31; `notes/lease-read-plan.md`). Lean-first.

**The sorter, any `Less`** (`sorterAnySpec x R`): as `sorterSpec` (`Spec/sort/Sort.lean`), but
`Less(i, j)` returns some boolean, not one a fixed order determines: `lease.leasesByExpiry`'s
compares `Remaining()`, read off the clock. **`sort.Sort(x)`** then leaves the sorter holding a
permutation of its list, with no order. Perennial proves `sort.Sort` only for a `Less` that agrees
with a strict weak order (`sort.isSorter`); Go's `pdqsort` and its helpers (`zsortinterface.go`)
bound every index they pass to `Less` and `Swap` by the slice's bounds, never by `Less`'s answers,
so a `Less` that answers anything keeps the calls in range: `sort.Sort.wp_anyLess`, a trust-boundary
axiom here until Perennial proves it (`notes/perennial-changes.md`).

**The one spec, `sort.«Sort».gapLessSpec`** (#90; `notes/sort-gapless.md` §3,
`notes/sort-gap-proof.md`), over an optional premise `G : Option (sort.GapLess GF E)`: at `none` it
is `anyLessSpec` (defined as that instance); at `some g`, each `Less(i, j)` call, given the clock
bound `g.clk t`, reads the clock at `t ≤ u ≤ v`, gives `g.clk v` back, and is right up to ties when
`true` (`g.key a ≤ g.key b`), wrong by at most `v − u` when `false`. The sort threads the clock bound from
call to call, so the calls' intervals are disjoint and inside `[T0, T1]`, `T0` the bound at the start
and `T1` the one it returns; the output is then near-sorted within `T1 − T0`
(`sortGap.nearSorted`: no element's key exceeds a later one's by more). The bound is the sum of the
gaps along a chain of distinct calls, not one call's gap, and it cannot be lowered.

**Ties** (`notes/sort-gapless.md` §6, the ledger's entry of 2026-12-08): a `true` answer need only
be right up to ties (`≤`), so elements of one key may be compared arbitrarily. That covers the
lessor's two classes: leases with a monotonic reading keyed by their expiry, those without one (the
wall clock compares them) by one constant above all of those; the output then has every lease of the
second class after every lease of the first. The strict form (`<`, the spec as first proved) is an
instance: `sort.«Sort».gapLessStrictSpec`, by `sort.«Sort».gapLessStrictSpec_of`.
-/
module

public import Spec.sort.Sort
public import Proof.sort.NearOrder

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

/-- The optional premise: the clock (`clk t`: it has reached `t`; for the lease, the machine's
monotonic clock), the key `Less` compares up to the gap (the lease's expiry), and `T0`, the caller's
bound at the start. -/
structure sort.GapLess (GF : BundledGFunctors) (E : Type) where
  clk : Int → IProp GF
  key : E → Int
  T0 : Int

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.sort.Assumptions]

/-- **The `sort.Interface` `x` holds a list** by `R` (persistent), its `Less` answering anything:
`Len` and `Swap` as `sorterSpec`'s, `Less(i, j)` (indices of the list) some boolean. -/
def sorterAnySpec {E : Type} (x : GoInterfaceOk) (R : List E → IProp GF) : IProp GF :=
  iprop(
    □ (∀ l : List E,
      {{ R l }} (App (Val #(methods x.ty go!"Len" x.v)) (Val #()))
      {{ RET #(W64 l.length); R l }}) ∗
    □ (∀ (l : List E) (i j : w64) (a b : E),
      ⌜0 ≤ sint.Z i ∧ 0 ≤ sint.Z j ∧ l[sint.nat i]? = some a ∧ l[sint.nat j]? = some b⌝ -∗
      {{ R l }} (App (App (Val #(methods x.ty go!"Less" x.v)) (Val #i)) (Val #j))
      {{ (r : Bool), RET #r; R l }}) ∗
    □ (∀ (l : List E) (i j : w64) (a b : E),
      ⌜0 ≤ sint.Z i ∧ 0 ≤ sint.Z j ∧ l[sint.nat i]? = some a ∧ l[sint.nat j]? = some b⌝ -∗
      {{ R l }} (App (App (Val #(methods x.ty go!"Swap" x.v)) (Val #i)) (Val #j))
      {{ RET #(); R ((l.set (sint.nat i) b).set (sint.nat j) a) }}))

instance sorterAnySpec_persistent {E : Type} (x : GoInterfaceOk) (R : List E → IProp GF) :
    Persistent (sorterAnySpec x R) := by
  unfold sorterAnySpec; infer_instance

/-- The sorter. `none`: `sorterAnySpec` (`Less` answers anything). `some g`: `Len`, `Swap` as
there, and `Less(i, j)` on `a`, `b`, given `g.clk t`, reads the clock at `t ≤ u ≤ v`, returns
`g.clk v`, and is right up to ties when true, wrong by at most `v − u` when false. -/
@[reducible] def sorterGapSpec {E : Type} (x : GoInterfaceOk) (R : List E → IProp GF) :
    Option (sort.GapLess GF E) → IProp GF
  | none => sorterAnySpec x R
  | some g => iprop(
      □ (∀ l : List E, {{ R l }} (App (Val #(methods x.ty go!"Len" x.v)) (Val #()))
          {{ RET #(W64 l.length); R l }}) ∗
      □ (∀ (l : List E) (i j : w64) (a b : E) (t : Int),
          ⌜0 ≤ sint.Z i ∧ 0 ≤ sint.Z j ∧ l[sint.nat i]? = some a ∧ l[sint.nat j]? = some b⌝ -∗
          {{ R l ∗ g.clk t }} (App (App (Val #(methods x.ty go!"Less" x.v)) (Val #i)) (Val #j))
          {{ (r : Bool), RET #r; R l ∗ ∃ u v : Int, g.clk v ∗
              ⌜t ≤ u ∧ u ≤ v ∧ (r = true → g.key a ≤ g.key b) ∧
                (r = false → g.key b ≤ g.key a + (v - u))⌝ }}) ∗
      □ (∀ (l : List E) (i j : w64) (a b : E),
          ⌜0 ≤ sint.Z i ∧ 0 ≤ sint.Z j ∧ l[sint.nat i]? = some a ∧ l[sint.nat j]? = some b⌝ -∗
          {{ R l }} (App (App (Val #(methods x.ty go!"Swap" x.v)) (Val #i)) (Val #j))
          {{ RET #(); R ((l.set (sint.nat i) b).set (sint.nat j) a) }}))

/-- What the caller gives at the start: the length bound, and with the premise the clock at `T0`. -/
@[reducible] def sortGapStart {E : Type} : Option (sort.GapLess GF E) → List E → IProp GF
  | none, l => iprop(⌜l.length ≤ 2 ^ 62⌝)
  | some g, l => iprop(⌜l.length ≤ 2 ^ 62⌝ ∗ g.clk g.T0)

/-- What it gets back: a permutation, and with the premise the clock at `T1 ≥ T0` and the output
near-sorted within `T1 − T0`. -/
@[reducible] def sortGapOut {E : Type} : Option (sort.GapLess GF E) → List E → List E → IProp GF
  | none, l, l' => iprop(⌜l.Perm l'⌝)
  | some g, l, l' => iprop(⌜l.Perm l'⌝ ∗
      ∃ T1 : Int, g.clk T1 ∗ ⌜g.T0 ≤ T1 ∧ sortGap.nearSorted g.key (T1 - g.T0) l'⌝)

abbrev sort.«Sort».gapLessSpecAt (E : Type) (x : GoInterfaceOk) (R : List E → IProp GF)
    (l : List E) (G : Option (sort.GapLess GF E)) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.sort ∗ sorterGapSpec x R G ∗ R l ∗ sortGapStart G l }}
    (App (Val (@! sort.«Sort»)) (Val #(GoInterface.ok x)))
  {{ (l' : List E), RET #(); R l' ∗ sortGapOut G l l' }}

/-- **`sort.Sort`, with or without the premise on `Less`.** -/
abbrev sort.«Sort».gapLessSpec : Prop :=
  ∀ (E : Type) (x : GoInterfaceOk) (R : List E → IProp GF) (l : List E)
    (G : Option (sort.GapLess GF E)), sort.«Sort».gapLessSpecAt E x R l G

/-- **`sort.Sort(x)` for any `Less`**: a list of at most `2^62` elements (as `sort.Sort.spec`)
ends a permutation of itself. The one spec's instance without the premise. -/
abbrev sort.«Sort».anyLessSpec : Prop :=
  ∀ (E : Type) (x : GoInterfaceOk) (R : List E → IProp GF) (l : List E),
    sort.«Sort».gapLessSpecAt E x R l none

/-- The sorter as the spec was first proved: a `true` answer strictly right (`g.key a < g.key b`). -/
@[reducible] def sorterGapStrictSpec {E : Type} (x : GoInterfaceOk) (R : List E → IProp GF) :
    Option (sort.GapLess GF E) → IProp GF
  | none => sorterAnySpec x R
  | some g => iprop(
      □ (∀ l : List E, {{ R l }} (App (Val #(methods x.ty go!"Len" x.v)) (Val #()))
          {{ RET #(W64 l.length); R l }}) ∗
      □ (∀ (l : List E) (i j : w64) (a b : E) (t : Int),
          ⌜0 ≤ sint.Z i ∧ 0 ≤ sint.Z j ∧ l[sint.nat i]? = some a ∧ l[sint.nat j]? = some b⌝ -∗
          {{ R l ∗ g.clk t }} (App (App (Val #(methods x.ty go!"Less" x.v)) (Val #i)) (Val #j))
          {{ (r : Bool), RET #r; R l ∗ ∃ u v : Int, g.clk v ∗
              ⌜t ≤ u ∧ u ≤ v ∧ (r = true → g.key a < g.key b) ∧
                (r = false → g.key b ≤ g.key a + (v - u))⌝ }}) ∗
      □ (∀ (l : List E) (i j : w64) (a b : E),
          ⌜0 ≤ sint.Z i ∧ 0 ≤ sint.Z j ∧ l[sint.nat i]? = some a ∧ l[sint.nat j]? = some b⌝ -∗
          {{ R l }} (App (App (Val #(methods x.ty go!"Swap" x.v)) (Val #i)) (Val #j))
          {{ RET #(); R ((l.set (sint.nat i) b).set (sint.nat j) a) }}))

/-- A strict sorter is one. -/
theorem sorterGapStrictSpec_gap {E : Type} (x : GoInterfaceOk) (R : List E → IProp GF) :
    ∀ G : Option (sort.GapLess GF E), sorterGapStrictSpec x R G ⊢ sorterGapSpec x R G
  | none => by iintro H; iexact H
  | some g => by
    iintro ⟨#HLen, #HLess, #HSwap⟩
    isplitr
    · iexact HLen
    isplitr
    · iintro !> %l %i %j %a %b %t %Hb %Φ !> Hpre HΦ
      iapply HLess $$ %l %i %j %a %b %t [] Hpre
      · ipureintro; exact Hb
      inext
      iintro %r ⟨Hl, %u, %v, Hc, %Hp⟩
      iapply HΦ
      isplitl [Hl]
      · iexact Hl
      iexists u
      iexists v
      isplitl [Hc]
      · iexact Hc
      ipureintro
      obtain ⟨h1, h2, h3, h4⟩ := Hp
      exact ⟨h1, h2, fun hr => Int.le_of_lt (h3 hr), h4⟩
    · iexact HSwap

/-- **The spec as first proved** (a `true` answer strictly right): an instance of `gapLessSpec`. -/
abbrev sort.«Sort».gapLessStrictSpec : Prop :=
  ∀ (E : Type) (x : GoInterfaceOk) (R : List E → IProp GF) (l : List E)
    (G : Option (sort.GapLess GF E)),
    {{ isPkgInit (PROP := IProp GF) pkg_id.sort ∗ sorterGapStrictSpec x R G ∗ R l ∗
        sortGapStart G l }}
      (App (Val (@! sort.«Sort»)) (Val #(GoInterface.ok x)))
    {{ (l' : List E), RET #(); R l' ∗ sortGapOut G l l' }}

theorem sort.«Sort».gapLessStrictSpec_of (h : sort.«Sort».gapLessSpec (GF := GF) (hG := hG)) :
    sort.«Sort».gapLessStrictSpec (GF := GF) (hG := hG) := fun E x R l G => by
  iintro %Φ ⟨Hi, Hs, Hl, Hst⟩ HΦ
  iapply (h E x R l G) $$ [Hi Hs Hl Hst] HΦ
  isplitl [Hi]
  · iexact Hi
  isplitl [Hs]
  · iapply sorterGapStrictSpec_gap; iexact Hs
  isplitl [Hl]
  · iexact Hl
  iexact Hst

end spec

end EtcdGrove
end Perennial

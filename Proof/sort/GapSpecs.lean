/-
The specs of `sort.Sort`'s helpers for the near-order proof (#90, `notes/sort-gap-proof.md`). They
move to `Spec/sort/` with the generalized `sort.Sort` spec when the whole proof lands; until then
they are defs here, so `Spec/sort/` is unchanged.

- **Order-free helpers, range form** (`<f>.rangeSpec`): as `<f>.anyLessSpec`
  (`Spec/sort/<f>AnyLess.lean`), any `Less`, but the post says the list was permuted inside
  `[a, b)` (`sortGap.SwapsOn`), the rest unchanged, so relations across the range survive.
- **Ordered helpers** (`<f>.gapSpec`): over the clock-reading sorter `sortGap.sorterGap`, from the
  clock at `t0`, ending at `t1 ≥ t0`, permuted inside their range, with their order fact within the
  slack `t1 − t0` of their own calls (`notes/sort-gap-proof.md`, "The accounting scheme").
-/
module

public import Spec.sort.SortAnyLess
public import Proof.sort.GapSorter
public import Proof.sort.HeapNear

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open sortGap

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.sort.Assumptions]

/-- `reverseRange(data, a, b)`, any `Less`: permutes `[a, b)`. -/
abbrev sort.reverseRange.rangeSpec : Prop :=
  ∀ (E : Type) (x : GoInterfaceOk) (R : List E → IProp GF) (l : List E) (a b : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sort ∗ sorterAnySpec x R ∗ R l ∗
      ⌜0 ≤ sint.Z a ∧ sint.Z a ≤ sint.Z b ∧ sint.Z b ≤ l.length ∧ l.length ≤ 2 ^ 62⌝ }}
    (App (App (App (Val (@! sort.reverseRange)) (Val #(GoInterface.ok x))) (Val #a)) (Val #b))
  {{ (l' : List E), RET #(); R l' ∗ ⌜SwapsOn (sint.nat a) (sint.nat b) l l'⌝ }}

/-- `breakPatterns(data, a, b)`, any `Less`: permutes `[a, b)`. -/
abbrev sort.breakPatterns.rangeSpec : Prop :=
  ∀ (E : Type) (x : GoInterfaceOk) (R : List E → IProp GF) (l : List E) (a b : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sort ∗ sorterAnySpec x R ∗ R l ∗
      ⌜0 ≤ sint.Z a ∧ sint.Z a < sint.Z b ∧ sint.Z b ≤ l.length ∧ l.length ≤ 2 ^ 62⌝ }}
    (App (App (App (Val (@! sort.breakPatterns)) (Val #(GoInterface.ok x))) (Val #a)) (Val #b))
  {{ (l' : List E), RET #(); R l' ∗ ⌜SwapsOn (sint.nat a) (sint.nat b) l l'⌝ }}

/-- `insertionSort(data, a, b)` with a clock-reading `Less`: `[a, b)` permuted and near-sorted
within the slack of its calls. -/
abbrev sort.insertionSort.gapSpec : Prop :=
  ∀ (E : Type) (x : GoInterfaceOk) (R : List E → IProp GF) (clk : Int → IProp GF)
    (key : E → Int) (l : List E) (a b : w64) (t0 : Int),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sort ∗ sorterGap x R clk key ∗ R l ∗ clk t0 ∗
      ⌜0 ≤ sint.Z a ∧ sint.Z a ≤ sint.Z b ∧ sint.Z b ≤ l.length ∧ l.length ≤ 2 ^ 62⌝ }}
    (App (App (App (Val (@! sort.insertionSort)) (Val #(GoInterface.ok x))) (Val #a)) (Val #b))
  {{ (l' : List E) (t1 : Int), RET #(); R l' ∗ clk t1 ∗
      ⌜t0 ≤ t1 ∧ SwapsOn (sint.nat a) (sint.nat b) l l' ∧
        nearOn key (t1 - t0) (sint.nat a) (sint.nat b) l'⌝ }}

/-- `partition(data, a, b, pivot)` with a clock-reading `Less`: `[a, b)` permuted, the pivot
`P = l[pivot]` at the returned `mid`, `[a, mid)` strictly below it, `(mid, b)` within the slack of
its calls above it. -/
abbrev sort.partition.gapSpec : Prop :=
  ∀ (E : Type) (x : GoInterfaceOk) (R : List E → IProp GF) (clk : Int → IProp GF)
    (key : E → Int) (l : List E) (a b pivot : w64) (t0 : Int),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sort ∗ sorterGap x R clk key ∗ R l ∗ clk t0 ∗
      ⌜0 ≤ sint.Z a ∧ sint.Z a < sint.Z b ∧ sint.Z b ≤ l.length ∧ l.length ≤ 2 ^ 62 ∧
        sint.Z a ≤ sint.Z pivot ∧ sint.Z pivot < sint.Z b⌝ }}
    (App (App (App (App (Val (@! sort.partition)) (Val #(GoInterface.ok x))) (Val #a)) (Val #b))
      (Val #pivot))
  {{ (l' : List E) (bl : Bool) (r : w64) (t1 : Int), RET (PairV #r #bl);
      R l' ∗ clk t1 ∗
      ⌜t0 ≤ t1 ∧ SwapsOn (sint.nat a) (sint.nat b) l l' ∧
        sint.Z a ≤ sint.Z r ∧ sint.Z r < sint.Z b ∧
        ∀ P, l[sint.nat pivot]? = some P →
          l'[sint.nat r]? = some P ∧
          (∀ q z, sint.nat a ≤ q → q < sint.nat r → l'[q]? = some z → key z < key P) ∧
          (∀ q z, sint.nat r < q → q < sint.nat b → l'[q]? = some z →
            key P ≤ key z + (t1 - t0))⌝ }}

/-- `partitionEqual(data, a, b, pivot)` with a clock-reading `Less`: `[a, b)` permuted; with
`P = l[pivot]`, `[a, r)` at most the slack of its calls above `P`, `[r, b)` strictly above it. -/
abbrev sort.partitionEqual.gapSpec : Prop :=
  ∀ (E : Type) (x : GoInterfaceOk) (R : List E → IProp GF) (clk : Int → IProp GF)
    (key : E → Int) (l : List E) (a b pivot : w64) (t0 : Int),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sort ∗ sorterGap x R clk key ∗ R l ∗ clk t0 ∗
      ⌜0 ≤ sint.Z a ∧ sint.Z a < sint.Z b ∧ sint.Z b ≤ l.length ∧ l.length ≤ 2 ^ 62 ∧
        sint.Z a ≤ sint.Z pivot ∧ sint.Z pivot < sint.Z b⌝ }}
    (App (App (App (App (Val (@! sort.partitionEqual)) (Val #(GoInterface.ok x))) (Val #a))
      (Val #b)) (Val #pivot))
  {{ (l' : List E) (r : w64) (t1 : Int), RET #r;
      R l' ∗ clk t1 ∗
      ⌜t0 ≤ t1 ∧ SwapsOn (sint.nat a) (sint.nat b) l l' ∧
        sint.Z a < sint.Z r ∧ sint.Z r ≤ sint.Z b ∧
        ∀ P, l[sint.nat pivot]? = some P →
          (∀ q z, sint.nat a ≤ q → q < sint.nat r → l'[q]? = some z →
            key z ≤ key P + (t1 - t0)) ∧
          (∀ q z, sint.nat r ≤ q → q < sint.nat b → l'[q]? = some z → key P < key z)⌝ }}

/-- `partialInsertionSort(data, a, b)` with a clock-reading `Less`, **global**: its left shift may
cross below `a`. From `pdqsort`'s invariant (`undoneW`: every pair but those inside one unsorted
range of `(a, b) :: U` within `t0 − T0`), the same at `t1`, the list permuted inside `[0, b)`, and,
if it returns `true`, `[a, b)` near-sorted. -/
abbrev sort.partialInsertionSort.gapSpec : Prop :=
  ∀ (E : Type) (x : GoInterfaceOk) (R : List E → IProp GF) (clk : Int → IProp GF)
    (key : E → Int) (l : List E) (a b : w64) (U : List (Nat × Nat)) (t0 T0 : Int),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sort ∗ sorterGap x R clk key ∗ R l ∗ clk t0 ∗
      ⌜0 ≤ sint.Z a ∧ sint.Z a < sint.Z b ∧ sint.Z b ≤ l.length ∧ l.length ≤ 2 ^ 62 ∧
        T0 ≤ t0 ∧ UDisjoint ((sint.nat a, sint.nat b) :: U) ∧
        nearW key (undoneW ((sint.nat a, sint.nat b) :: U)) (t0 - T0) l⌝ }}
    (App (App (App (Val (@! sort.partialInsertionSort)) (Val #(GoInterface.ok x))) (Val #a))
      (Val #b))
  {{ (l' : List E) (bl : Bool) (t1 : Int), RET #bl; R l' ∗ clk t1 ∗
      ⌜t0 ≤ t1 ∧ SwapsOn 0 (sint.nat b) l l' ∧
        nearW key (undoneW ((sint.nat a, sint.nat b) :: U)) (t1 - T0) l' ∧
        (bl = true → nearOn key (t1 - T0) (sint.nat a) (sint.nat b) l')⌝ }}

/-- `pdqsort(data, a, b, limit)` with a clock-reading `Less`, **global**: from the invariant with
`[a, b)` one of the unsorted ranges (`(a, b) :: U`, `U`'s ranges disjoint and apart from it), the
invariant at `t1` with `[a, b)` sorted (`U` left). -/
abbrev sort.pdqsort.gapSpec : Prop :=
  ∀ (E : Type) (x : GoInterfaceOk) (R : List E → IProp GF) (clk : Int → IProp GF)
    (key : E → Int) (l : List E) (a b limit : w64) (U : List (Nat × Nat)) (t0 T0 : Int),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sort ∗ sorterGap x R clk key ∗ R l ∗ clk t0 ∗
      ⌜0 ≤ sint.Z a ∧ sint.Z a ≤ sint.Z b ∧ sint.Z b ≤ l.length ∧ l.length ≤ 2 ^ 62 ∧
        T0 ≤ t0 ∧ UDisjoint U ∧ USep (sint.nat a) (sint.nat b) U ∧
        nearW key (undoneW ((sint.nat a, sint.nat b) :: U)) (t0 - T0) l⌝ }}
    (App (App (App (App (Val (@! sort.pdqsort)) (Val #(GoInterface.ok x))) (Val #a)) (Val #b))
      (Val #limit))
  {{ (l' : List E) (t1 : Int), RET #(); R l' ∗ clk t1 ∗
      ⌜t0 ≤ t1 ∧ l.Perm l' ∧ nearW key (undoneW U) (t1 - T0) l'⌝ }}

/-- `siftDown(data, lo, hi, first)` with a clock-reading `Less`: from a heap within `t0 − T` on
`[lo, hi)` (offsets from `first`) but for the root `lo`, a heap within `t1 − T` (`T`: the caller's
base, `≤ t0`), permuting `[first+lo, first+hi)`. -/
abbrev sort.siftDown.gapSpec : Prop :=
  ∀ (E : Type) (x : GoInterfaceOk) (R : List E → IProp GF) (clk : Int → IProp GF)
    (key : E → Int) (l : List E) (lo hi first : w64) (t0 T : Int),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sort ∗ sorterGap x R clk key ∗ R l ∗ clk t0 ∗
      ⌜0 ≤ sint.Z lo ∧ sint.Z lo ≤ sint.Z hi ∧ sint.Z lo < 2 ^ 62 ∧ 0 ≤ sint.Z first ∧
        sint.Z first + sint.Z hi ≤ l.length ∧ l.length ≤ 2 ^ 62 ∧ T ≤ t0 ∧
        heapOn key (t0 - T) (sint.nat first) (sint.nat lo) (sint.nat hi) (· = sint.nat lo) l⌝ }}
    (App (App (App (App (Val (@! sort.siftDown)) (Val #(GoInterface.ok x))) (Val #lo)) (Val #hi))
      (Val #first))
  {{ (l' : List E) (t1 : Int), RET #(); R l' ∗ clk t1 ∗
      ⌜t0 ≤ t1 ∧ SwapsOn (sint.nat first + sint.nat lo) (sint.nat first + sint.nat hi) l l' ∧
        heapOn key (t1 - T) (sint.nat first) (sint.nat lo) (sint.nat hi) (fun _ => False) l'⌝ }}

/-- `heapSort(data, a, b)` with a clock-reading `Less`: `[a, b)` permuted and near-sorted within
the slack of its calls. -/
abbrev sort.heapSort.gapSpec : Prop :=
  ∀ (E : Type) (x : GoInterfaceOk) (R : List E → IProp GF) (clk : Int → IProp GF)
    (key : E → Int) (l : List E) (a b : w64) (t0 : Int),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sort ∗ sorterGap x R clk key ∗ R l ∗ clk t0 ∗
      ⌜0 ≤ sint.Z a ∧ sint.Z a < sint.Z b ∧ sint.Z b ≤ l.length ∧ l.length ≤ 2 ^ 62⌝ }}
    (App (App (App (Val (@! sort.heapSort)) (Val #(GoInterface.ok x))) (Val #a)) (Val #b))
  {{ (l' : List E) (t1 : Int), RET #(); R l' ∗ clk t1 ∗
      ⌜t0 ≤ t1 ∧ SwapsOn (sint.nat a) (sint.nat b) l l' ∧
        nearOn key (t1 - t0) (sint.nat a) (sint.nat b) l'⌝ }}

end spec

end EtcdGrove
end Perennial

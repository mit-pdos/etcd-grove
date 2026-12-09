/-
`(*time.Duration).Seconds`: the trust boundary, as `Duration.Seconds` (`Duration__Seconds.lean`).
Goose calls a value method on an addressable variable through the pointer's method set
(`totalDur.Seconds()` in `watch.go`'s `sendLoop`); Perennial translates `time` without
`Duration.Seconds`, so its pointer wrapper is not translated either. Lean-first (no Rocq
counterpart; the watch slice's unit W-S).
-/
module

public import Perennial.Proof.time

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `(&d).Seconds()` of a duration variable `l ↦ d`: some `float64` (as `Duration.Seconds`); it
returns, the variable unchanged. -/
abbrev time.Duration.Seconds_ptr.spec : Prop :=
  ∀ (l : Loc) (d : _root_.Perennial.time.Duration),
  {{ isPkgInit (PROP := IProp GF) pkg_id.time ∗ l ↦ d }}
    (App (Val (l @!! go.GoType.PointerType _root_.Perennial.time.Duration.ty @!! go!"Seconds"))
      (Val #()))
  {{ (f : w64), RET #f; l ↦ d }}

/-- **`(&d).Seconds()` with its value** (r40, 2026-12-09: for `NewServer`'s `int64(math.Ceil(minTTL.Seconds()))`):
`Seconds_ptr.spec` with Perennial's `Duration.Seconds.spec` post, a finite `float64` within one of the whole
seconds `d / 10^9` (toward `d`'s sign), exactly them when `d` is whole. Proved as `Seconds_ptr.spec` is, over
Perennial's proof. -/
abbrev time.Duration.Seconds_ptr.specV : Prop :=
  ∀ (l : Loc) (d : _root_.Perennial.time.Duration),
  {{ isPkgInit (PROP := IProp GF) pkg_id.time ∗ l ↦ d }}
    (App (Val (l @!! go.GoType.PointerType _root_.Perennial.time.Duration.ty @!! go!"Seconds"))
      (Val #()))
  {{ (f : w64), RET #f; l ↦ d ∗ ⌜∃ s m, ieee754.binary64.decode f = .finite s m ∧
        (0 ≤ sint.Z d → (((sint.Z d).tdiv 1000000000 : Int) : Rat) ≤ ieee754.signed s m ∧
          ieee754.signed s m ≤ (((sint.Z d).tdiv 1000000000 : Int) : Rat) + 1) ∧
        (sint.Z d < 0 → (((sint.Z d).tdiv 1000000000 : Int) : Rat) - 1 ≤ ieee754.signed s m ∧
          ieee754.signed s m ≤ (((sint.Z d).tdiv 1000000000 : Int) : Rat)) ∧
        ((sint.Z d).tmod 1000000000 = 0 →
          ieee754.signed s m = (((sint.Z d).tdiv 1000000000 : Int) : Rat))⌝ }}

end spec

end EtcdGrove
end Perennial

/-
`(*time.Duration).Seconds`: the trust boundary, as `Duration.Seconds` (`Duration__Seconds.lean`).
Goose calls a value method on an addressable variable through the pointer's method set
(`totalDur.Seconds()` in `watch.go`'s `sendLoop`); Perennial translates `time` without
`Duration.Seconds`, so its pointer wrapper is not translated either. Lean-first (no Rocq
counterpart; the watch slice's unit W-S).
-/
module

public import Perennial.Proof.time
public import Perennial.Golang.Theory.FloatInt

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

/-- `(&d).Seconds()` of a duration variable `l ↦ d`: the variable unchanged, and a finite `float64`
within one of the whole seconds `d / Second` (Perennial's `time.Duration.Seconds.spec`, its text: in
`[sec, sec + 1]` if `d ≥ 0`, in `[sec - 1, sec]` if `d < 0`, exactly `sec` at a whole number of seconds,
strictly above `sec` off whole seconds below `2^53` ns).
(2026-12-09, coordinator-E #84 7553499780: until then some `float64`; `NewServer` bounds the lessor's
minimum TTL `int64(math.Ceil(minTTL.Seconds()))` with it. #90 pg58, ledger 2026-12-11 pg58 (1): the fourth
conjunct back, by which that minimum is the configuration's exact ceiling, `lease.minTTLsecs_eq`.) -/
abbrev time.Duration.Seconds_ptr.spec : Prop :=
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
          ieee754.signed s m = (((sint.Z d).tdiv 1000000000 : Int) : Rat)) ∧
        (0 ≤ sint.Z d → sint.Z d < 2 ^ 53 → (sint.Z d).tmod 1000000000 ≠ 0 →
          (((sint.Z d).tdiv 1000000000 : Int) : Rat) < ieee754.signed s m)⌝ }}

end spec

end EtcdGrove
end Perennial

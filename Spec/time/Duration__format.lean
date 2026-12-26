/-
`time.Duration.format(buf)` (`time/time.go:957`, go1.27.3): the text of a duration (`time.durationString`) at the end of `buf`. Perennial's
spec of it says that it writes some bytes (`Perennial/Spec/time/Duration__format.lean`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.time.ParseDuration

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.time.Assumptions]

/-- The text `d.String()` of any duration of `z` nanoseconds: `time.durationText` of its size, after a `-` when it is negative. -/
def time.durationString (z : Int) : GoString :=
  if z < 0 then W8 45 :: time.durationText z.natAbs else time.durationText z.natAbs

/-- `d.format(buf)` writes the text of `d` at the end of the 32 bytes at `buf` (owned as the slice of the whole array) and returns the
index of its first byte. -/
abbrev time.Duration.format.spec : Prop :=
  ∀ (d : _root_.Perennial.time.Duration) (buf : Loc) (xs : List w8), xs.length = 32 →
    {{ (slice.mk buf (W64 32) (W64 32) ↦* xs : IProp GF) }}
      (App (Val (d @!! _root_.Perennial.time.Duration.ty @!! go!"format")) (Val #buf))
    {{ (w : w64) (ys : List w8), RET #w; slice.mk buf (W64 32) (W64 32) ↦* ys ∗
        ⌜ys.length = 32 ∧ 0 ≤ sint.Z w ∧ sint.Z w ≤ 32 ∧ ys.drop (sint.nat w) = time.durationString (sint.Z d)⌝ }}

end spec

end EtcdGrove
end Perennial

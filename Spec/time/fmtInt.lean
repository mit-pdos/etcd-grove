/-
`time.fmtInt(buf, v)` (`time/time.go:1047`, go1.27.3): the digits of `v`. Perennial's spec of it says how many bytes are written, not
which (`Perennial/Spec/time/fmtInt.lean`). Lean-first (no Rocq counterpart).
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

/-- `fmtInt(buf, v)` writes the decimal form of `v` at the end of `buf`, which has room for it, and returns the index of its first byte. -/
abbrev time.fmtInt.spec : Prop :=
  ∀ (a : GoSlice) (xs : List w8) (v : w64), (time.natText (uint.nat v)).length ≤ xs.length →
    {{ (a ↦* xs : IProp GF) }}
      (App (App (Val (@! _root_.Perennial.time.fmtInt)) (Val #a)) (Val #v))
    {{ (w : w64) (ys : List w8), RET #w; a ↦* ys ∗
        ⌜ys.length = xs.length ∧ sint.Z w = xs.length - (time.natText (uint.nat v)).length ∧
          ys.drop (sint.nat w) = time.natText (uint.nat v)⌝ }}

end spec

end EtcdGrove
end Perennial

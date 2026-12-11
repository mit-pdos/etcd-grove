/-
`math/bits.LeadingZeros64(x)` (go1.27.3 `math/bits/bits.go`): "LeadingZeros64 returns the number of leading
zero bits in x; the result is 64 for x == 0." Its body is `64 - Len64(x)`. Perennial has no spec of it (it
translates its body); `Div64`'s proof calls it (`Proof/math/bits/Div64.lean`). Lean-first.
-/
module

public import Perennial.Proof.math.bits.Base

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
variable [package_sem : math.bits.Assumptions]

/-- **`LeadingZeros64(x)`**: the number `n ≤ 64` of leading zero bits of `x`: `x` shifted left by `n` stays
below `2 ^ 64`, and has its top bit set unless `x = 0`. -/
abbrev math.bits.LeadingZeros64.spec : Prop :=
  ∀ (x : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.bits }}
      (App (Val (@! _root_.Perennial.math.bits.LeadingZeros64)) (Val #x))
    {{ (n : w64), RET #n; ⌜uint.Z n ≤ 64 ∧ uint.Z x * 2 ^ uint.nat n < 2 ^ 64 ∧
        (x ≠ 0 → 2 ^ 63 ≤ uint.Z x * 2 ^ uint.nat n)⌝ }}

end spec

end EtcdGrove
end Perennial

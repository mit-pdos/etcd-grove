/-
`math/bits.Div64(hi, lo, y)` (go1.27.3 `math/bits/bits.go`): "Div64 returns the quotient and remainder of
(hi, lo) divided by y: quo = (hi, lo)/y, rem = (hi, lo)%y with the dividend bits' upper half in parameter
hi and the lower half in parameter lo. Div64 panics for y == 0 (division by zero) or y <= hi (quotient
overflow)." Perennial has no spec of it (it translates its body); proved here over that body,
`Proof/math/bits/Div64.lean` (etcd-grove#90, S5 stage B: `ServerConfig.LeaseLocalAckWindow`; an interim axiom
until 2026-12-07). Lean-first.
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

/-- **`Div64(hi, lo, y)`** with `hi < y` (so `y ≠ 0`: the cases that do not panic): the quotient and the
remainder of the 128-bit `hi·2^64 + lo` by `y` (the quotient fits in 64 bits since `hi < y`). -/
abbrev math.bits.Div64.spec : Prop :=
  ∀ (hi lo y : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.bits ∗ ⌜uint.Z hi < uint.Z y⌝ }}
      (App (App (App (Val (@! _root_.Perennial.math.bits.Div64)) (Val #hi)) (Val #lo)) (Val #y))
    {{ RET (PairV #(W64 ((uint.Z hi * 2 ^ 64 + uint.Z lo) / uint.Z y))
        #(W64 ((uint.Z hi * 2 ^ 64 + uint.Z lo) % uint.Z y))); True }}

end spec

end EtcdGrove
end Perennial

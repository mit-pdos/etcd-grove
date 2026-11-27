/-
The trust boundary: `math.Min` (names only in Perennial 9065982fa, whose `math.toml` does not list
it; on amd64 its body is the assembly `archMin`).
-/
module

public import Spec.math.Min

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **Trust boundary**: `math.Min(x, y)` returns (some `float64`), from any thread, in any state.
Its source (go1.27.3, `src/math/dim.go`): `func Min(x, y float64) float64 { if haveArchMin { return
archMin(x, y) }; return min(x, y) }`, with `haveArchMin = true` on amd64 (`dim_asm.go`) and `archMin`
in `dim_amd64.s`: compare-and-branch on the bit patterns for `-Inf`, `NaN` and `±0`, then `MINSD`,
storing the result and `RET` (no call, no memory but its arguments and result); the portable `min`
is a `switch` over `IsInf`, `IsNaN`, `Signbit` and a comparison. Neither panics nor touches state a
caller holds. The spec claims less than the documentation ("Min returns the smaller of x or y", with
its special cases): no relation of the result to `x` and `y`, which is all its callers need. -/
axiom math.Min.wp_proof : math.Min.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial

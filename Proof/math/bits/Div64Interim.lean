/-
**Interim** (etcd-grove#90, S5 stage B): `math.bits.Div64.spec` as an axiom. It states Go's documented
behaviour (`math/bits/bits.go`, go1.27.3: the quotient and remainder of `(hi, lo)` by `y`, panicking only for
`y == 0` or `y <= hi`, which the precondition `hi < y` excludes). Provable over Perennial's translation of
`Div64` (`Perennial/Code/math/bits.lean`: the long division by 32-bit digits); the general fix is a spec of
`Div64` in Perennial, `notes/perennial-changes.md` (2026-12-06).
-/
module

public import Spec.math.bits.Div64

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.bits.Assumptions]

/-- Interim, replaced by a proof of `Div64` in Perennial. -/
axiom math.bits.Div64.interim_wp_proof : math.bits.Div64.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial

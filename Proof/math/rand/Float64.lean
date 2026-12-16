/-
The trust boundary: `rand.Float64` (names only in Perennial 47ec64a9d, which translates and proves
only `math/rand`'s integer functions: `Int63n`, `Intn`, ...).

(etcd-grove#94 pinP, 2026-12-16) The axiom is `rand.Float64.implOk`, of Perennial's `opaque` body
`math.rand.Float64.impl`, with the witness `rand.Float64.implOk_witness`; `rand.Float64.wp_proof` is a
theorem from it.
-/
module

public import Spec.math.rand.Float64

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `rand.Float64.spec` (`Spec/math/rand/Float64.lean`) of a body `impl` in place of the table entry. -/
abbrev rand.Float64.implSpec (impl : val) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.math.rand }}
    (App (Val impl) (Val #()))
  {{ (x : w64), RET #x; True }}

include sem in
/-- **Trust boundary**: `rand.Float64()` returns (some `float64`), from any thread, in any state.
Go's documentation (`math/rand`, go1.27.3): "Float64 returns, as a float64, a pseudo-random number
in the half-open interval [0.0,1.0) from the default Source", and "Top-level functions, such as Float64 and Int, are safe for
concurrent use by multiple goroutines" (the package doc). Its source (`src/math/rand/rand.go`):
`func Float64() float64 { return globalRand().Float64() }`; `globalRand` loads (or installs, by a
`CompareAndSwap`) the global `*Rand` (a `runtimeSource` over `runtime.rand`, or a `lockedSource`
under `GODEBUG=randautoseed=0`), and `(*Rand).Float64` computes `float64(r.Int63()) / (1 << 63)`,
drawing again in the (probability 2⁻⁵³) case that it rounds to `1`: no panic, no state a caller
holds. The spec claims less than the documentation (no range), which is all the callers need. 

(etcd-grove#94 pinP, 2026-12-16) Stated of the `opaque` body `math.rand.Float64.impl` (Perennial's
`TrustedCode/math/rand.lean`, goose `trusted`), to which `math/rand`'s `Assumptions` pin the table entry
(`Float64_unfold`); until then the axiom `rand.Float64.wp_proof` over the entry itself, which an instance
could bind to another body. -/
axiom rand.Float64.implOk [_root_.Perennial.math.rand.Assumptions] :
  rand.Float64.implSpec (GF := GF) (hG := hG) _root_.Perennial.math.rand.Float64.impl

/-- **A model of `math.rand.Float64.impl`**: the body that returns `0.0` (the `float64` whose bits are
`0`, in Go's range `[0.0, 1.0)`) has `rand.Float64.implSpec`, in every semantics instance, so interpreting
the `opaque` as it turns `rand.Float64.implOk` into this theorem. -/
theorem rand.Float64.implOk_witness :
    rand.Float64.implSpec (GF := GF) (hG := hG) (λ: <>, #(W64 0) : val) := by
  wp_start
  try wp_auto
  iapply HΦ
  itrivial

end proof

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.math.rand.Assumptions]

/-- `rand.Float64.spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem rand.Float64.wp_proof : rand.Float64.spec (GF := GF) (hG := hG) := by
  unfold rand.Float64.spec
  simp only [func_unfold]
  exact rand.Float64.implOk

end link

end EtcdGrove
end Perennial

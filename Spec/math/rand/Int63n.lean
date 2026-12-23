/-
`rand.Int63n`, of Go's `math/rand`: Perennial's spec of it (`Perennial/Spec/math/rand/Int63n.lean`) under this repository's name.
Proved in `Proof/math/rand/Int63n.lean`. Lean-first (no Rocq counterpart); the watch slice's unit W-S (2026-10-14:
`GetProgressReportInterval`'s jitter). (2026-12-23) It asks for `math/rand`'s initialization, whose state the body reads.
-/
module

public import Proof.math.rand.Base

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

/-- `rand.Int63n(n)` of a positive `n`, once `math/rand` is initialized: a number in `[0, n)` (Go panics for `n <= 0`). -/
abbrev rand.Int63n.spec : Prop :=
  ∀ n : w64,
  {{ isPkgInit (PROP := IProp GF) pkg_id.math.rand ∗ ⌜0 < sint.Z n⌝ }}
    (App (Val (@! _root_.Perennial.math.rand.Int63n)) (Val #n))
  {{ (x : w64), RET #x; ⌜0 ≤ sint.Z x ∧ sint.Z x < sint.Z n⌝ }}

end spec

end EtcdGrove
end Perennial

/-
**Interim** (etcd-grove#90, S5 stage B): `time.Time.Add.monoSpec` as an axiom. What it assumes beyond
Perennial's current model of `Time.Add` (which returns any `Time`): Go's `Add` (`time/time.go`, go1.27.3)
keeps a monotonic reading only as `t.ext + int64(d)` when that does not wrap, and never sets the flag
(`addSec` and `stripMono` only clear it). Provable over Perennial's translation (`Time.Add`, `addSec`,
`stripMono`: bit reasoning on `wall`); the general fix is a stronger `time.Time.Add.spec` in Perennial,
`notes/perennial-changes.md` (2026-12-06).
-/
module

public import Spec.time.Time__AddMono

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
variable [package_sem : time.Assumptions]

/-- Interim, replaced by a proof of the stronger `Time.Add` spec in Perennial. -/
axiom time.Time.Add.interim_mono_wp_proof : time.Time.Add.monoSpec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial

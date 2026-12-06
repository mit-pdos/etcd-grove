/-
**Interim** (etcd-grove#90, S5 stage A): `time.Until.atomicSpec` as an axiom. S2 gives all of it but
the drift step, which S3 gives (`notes/lease-timing-s5.md` §10-§11). What it assumes, beyond
Perennial's current model of `time.Until` (any duration): the assumptions of
`time.Now.interim_atomic_wp_proof` (`NowAtomicInterim.lean`: the ghost names, the reading and its
real time, S3's drift step), and that `Until(t)` reads the clock once (`runtimeNano()` when `t`
carries a monotonic reading, `Now()` otherwise) and for a `t` with a monotonic reading returns
`subMono(t.ext, runtimeNano() − startNano)` (S2's). That is Go's code (`time/time.go`'s `Until`)
when the goroutine is not in a `testing/synctest` bubble (`runtimeIsBubbled()`, an arbitrary
boolean in Perennial's model): in a bubble Go computes `t.Sub(Now())`. No code under proof runs in
a bubble.
-/
module

public import Spec.time.UntilAtomic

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

/-- Interim, replaced by S2's transferred spec (`notes/lease-timing-s5.md` §10): S2 gives the
reading, S3 the drift step. -/
axiom time.Until.interim_atomic_wp_proof : time.Until.atomicSpec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial

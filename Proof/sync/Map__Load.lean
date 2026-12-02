/-
The proof of `Spec/sync/Map__Load.lean`: a trust-boundary axiom (quepaxa-plain plan §9 axiom
15, 2026-12-01; needs the trust-base reviewer's approval): Perennial translates no
`sync.Map` method (`notes/perennial-changes.md`, "`sync.Map`"). Retired when Perennial specifies
`sync.Map` over its model.
-/
module

public import Spec.sync.Map__Load

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **Trust boundary**. Go's `sync.Map` (go1.27.3 `sync/map.go`, over
`internal/sync/hashtriemap.go`'s `HashTrieMap[any, any]`) is "like a Go map[any]any but is safe for concurrent use by
multiple goroutines without additional locking or coordination" (its documentation), each operation taking effect at
one point between its call and its return ("Map arranges that a write operation 'synchronizes before'
any read operation that observes the effect of the write"): the logically atomic update at
`syncMapOwn`. A string key is comparable and hashable, so the hashing that panics on an unhashable key
(`hash of unhashable type`) never does; the value is stored, never compared (only `CompareAndSwap`
and `CompareAndDelete` compare values). `HashTrieMap`'s own panics (`ran out of hash bits`) are
invariant violations, unreachable without `unsafe`, cgo or a data race on the map's memory (a
full-hash collision goes to an entry's overflow list, `expand`), and the map's memory is owned by
`syncMapOwn` alone once it is in use (`syncMap_own_zero` consumes the points-to). `Load(k)` returns the value stored at the
key `any(k)` and `true`, or `nil, false` if there is none; it changes nothing. Go test
`examples/stdlib/syncmap` (`TestSequential` against a Go map; `TestConcurrent` under `-race`). -/
axiom sync.Map.Load.wp_proof : sync.Map.Load.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial

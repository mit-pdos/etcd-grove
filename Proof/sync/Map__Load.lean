/-
Trust boundary: `(*sync.Map).Load` (an axiom; see `Spec/sync/Map__Load.lean` and
`Proof/sync/MapDefs.lean`). pr-nocrash/etcd-20915, 2026-11-27.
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
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **Trust boundary**: `Load` (`sync/map.go`: `m.m.Load(key)`, `internal/sync.HashTrieMap.Load`) hashes the key with
the map's hash function, which panics only on an incomparable dynamic type (an integer is
comparable), and returns the value a `Store` of an equal key left (none if a `Delete` came after, or
none ever), with `true`, or `nil` and `false`: every value a `Store` left satisfies `P` (`Store`'s
premise; the map was empty when `mapOk` was made, `mapOk_alloc`).
What would discharge it: a model of `sync.Map` in Perennial. -/
axiom sync.Map.Load.wp_proof : sync.Map.Load.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial

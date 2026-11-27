/-
Trust boundary: `(*sync.Map).Load` (an axiom; see `Spec/sync/Map__Load.lean`). pr-nocrash
etcd#22261, 2026-11-27.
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

/-- **Trust boundary**: Go's `(*sync.Map).Load` (`sync/hashtriemap.go`, `internal/sync.HashTrieMap.Load`) returns the value last stored for an equal key (or one stored concurrently), with `true`, or `nil, false` when there is none: every value it returns was given to a `Store`, which took `□ P` of it, so `□ P` holds of it; it hashes its key with the key's type's hash function, which a type with underlying `uint64` has (`mapKeyOk`). It is safe to call concurrently with the other methods. What would discharge it: a model of `sync.Map` (`Proof/sync/MapDefs.lean`). -/
axiom sync.Map.Load.wp_proof : sync.Map.Load.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial

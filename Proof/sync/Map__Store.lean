/-
Trust boundary: `(*sync.Map).Store` (an axiom; see `Spec/sync/Map__Store.lean`). pr-nocrash
etcd#22261, 2026-11-27.
-/
module

public import Spec.sync.Map__Store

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

/-- **Trust boundary**: Go's `(*sync.Map).Store` (`internal/sync.HashTrieMap.Store`, a `Swap`) records `v` for `k` atomically and returns, concurrently with the other methods; it takes `□ P v`, the invariant of the values `Load` returns. It hashes `k` (`mapKeyOk`: hashable). What would discharge it: a model of `sync.Map` (`Proof/sync/MapDefs.lean`). -/
axiom sync.Map.Store.wp_proof : sync.Map.Store.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial

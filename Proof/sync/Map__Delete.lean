/-
Trust boundary: `(*sync.Map).Delete` (an axiom; see `Spec/sync/Map__Delete.lean`). pr-nocrash
etcd#22261, 2026-11-27.
-/
module

public import Spec.sync.Map__Delete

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

/-- **Trust boundary**: Go's `(*sync.Map).Delete` (`internal/sync.HashTrieMap.Delete`, a `LoadAndDelete`) removes `k`'s value, if any, atomically and returns, concurrently with the other methods: the values left still satisfy `P`. It hashes `k` (`mapKeyOk`: hashable). What would discharge it: a model of `sync.Map` (`Proof/sync/MapDefs.lean`). -/
axiom sync.Map.Delete.wp_proof : sync.Map.Delete.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial

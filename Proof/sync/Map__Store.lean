/-
Trust boundary: `(*sync.Map).Store` (an axiom; see `Spec/sync/Map__Store.lean` and
`Proof/sync/MapDefs.lean`). pr-nocrash/etcd-20915, 2026-11-27.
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

/-- **Trust boundary**: `Store` (`m.m.Store(key, value)`, `HashTrieMap.Swap`) hashes the key (an integer: no panic) and
records the value at it, which satisfies `P` (the premise), so every entry still does.
What would discharge it: a model of `sync.Map` in Perennial. -/
axiom sync.Map.Store.wp_proof : sync.Map.Store.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial

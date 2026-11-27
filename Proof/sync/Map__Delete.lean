/-
Trust boundary: `(*sync.Map).Delete` (an axiom; see `Spec/sync/Map__Delete.lean` and
`Proof/sync/MapDefs.lean`). pr-nocrash/etcd-20915, 2026-11-27.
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

/-- **Trust boundary**: `Delete` (`m.m.Delete(key)`, `HashTrieMap.LoadAndDelete`) hashes the key (an integer: no panic)
and removes its entry, if any: the remaining entries still satisfy `P`.
What would discharge it: a model of `sync.Map` in Perennial. -/
axiom sync.Map.Delete.wp_proof : sync.Map.Delete.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial

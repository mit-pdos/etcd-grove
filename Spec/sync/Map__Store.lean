/-
`(*sync.Map).Store(key, value)` (names only in Perennial; pr-nocrash etcd#22261, 2026-11-27). The
trust boundary (an axiom in `Proof/sync/Map__Store.lean`), over `sync.isMap`
(`Proof/sync/MapDefs.lean`).
-/
module

public import Proof.sync.MapDefs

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

/-- `m.Store(k, v)` on a map of values satisfying `P`, of a hashable key and a value satisfying
`P`: returns (the map then holds `v` for `k`, which the predicate does not track). -/
abbrev sync.Map.Store.spec : Prop :=
  ∀ (l : Loc) (P : GoInterface → IProp GF) (k v : GoInterface),
  sync.mapKeyOk k →
  {{ sync.isMap l P ∗ □ P v }}
    (App (App (Val (l @!! go.GoType.PointerType _root_.Perennial.sync.Map.ty @!! go!"Store"))
      (Val #k)) (Val #v))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial

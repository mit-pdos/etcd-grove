/-
`(*sync.Map).Delete(key)` (names only in Perennial; pr-nocrash etcd#22261, 2026-11-27). The trust
boundary (an axiom in `Proof/sync/Map__Delete.lean`), over `sync.isMap` (`Proof/sync/MapDefs.lean`).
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

/-- `m.Delete(k)` on a map of values satisfying `P`, of a hashable key: returns (the map then holds
no value for `k`, which the predicate does not track). -/
abbrev sync.Map.Delete.spec : Prop :=
  ∀ (l : Loc) (P : GoInterface → IProp GF) (k : GoInterface),
  sync.mapKeyOk k →
  {{ sync.isMap l P }}
    (App (Val (l @!! go.GoType.PointerType _root_.Perennial.sync.Map.ty @!! go!"Delete")) (Val #k))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial

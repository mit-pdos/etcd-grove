/-
`(*sync.Map).Load(key)` (names only in Perennial; pr-nocrash etcd#22261, 2026-11-27). The trust
boundary (an axiom in `Proof/sync/Map__Load.lean`), over `sync.isMap` (`Proof/sync/MapDefs.lean`).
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

/-- `m.Load(k)` on a map of values satisfying `P`, of a hashable key: the value stored for `k` and
`true`, the value satisfying `P` (`Store` took it); or `nil, false` (no value for `k`). -/
abbrev sync.Map.Load.spec : Prop :=
  ∀ (l : Loc) (P : GoInterface → IProp GF) (k : GoInterface),
  sync.mapKeyOk k →
  {{ sync.isMap l P }}
    (App (Val (l @!! go.GoType.PointerType _root_.Perennial.sync.Map.ty @!! go!"Load")) (Val #k))
  {{ (v : GoInterface) (ok : Bool), RET (PairV #v #ok);
      if ok then □ P v else ⌜v = GoInterface.nil⌝ }}

end spec

end EtcdGrove
end Perennial

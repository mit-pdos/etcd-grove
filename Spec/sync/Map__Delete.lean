/-
`(*sync.Map).Delete` (names only in Perennial; pr-nocrash/etcd-20915, 2026-11-27): see
`Proof/sync/MapDefs.lean`. The trust boundary (an axiom in `Proof/sync/Map__Delete.lean`).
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

/-- `m.Delete(k)` of a key of an integer type (`underlying t = uint64`): returns. -/
abbrev sync.Map.Delete.spec : Prop :=
  ∀ (l : Loc) (P : GoInterface → GoInterface → IProp GF) (t : go.GoType) (w : w64),
  underlying t = go.uint64 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ sync.mapOk l P }}
    (App (Val (l @!! go.GoType.PointerType _root_.Perennial.sync.Map.ty @!! go!"Delete"))
      (Val #(interface.mkOk t #w)))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial

/-
`(*sync.Map).Load` (names only in Perennial; pr-nocrash/etcd-20915, 2026-11-27): see
`Proof/sync/MapDefs.lean`. The trust boundary (an axiom in `Proof/sync/Map__Load.lean`).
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

/-- `m.Load(k)` of a key of an integer type (`underlying t = uint64`: comparable, so hashing it
does not panic): `(v, true)` of a value `v` held at `k`, which satisfies `P`, or `(nil, false)`. -/
abbrev sync.Map.Load.spec : Prop :=
  ∀ (l : Loc) (P : GoInterface → GoInterface → IProp GF) (t : go.GoType) (w : w64),
  underlying t = go.uint64 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ sync.mapOk l P }}
    (App (Val (l @!! go.GoType.PointerType _root_.Perennial.sync.Map.ty @!! go!"Load"))
      (Val #(interface.mkOk t #w)))
  {{ (v : GoInterface) (ok : Bool), RET (PairV #v #ok);
      if ok then □ P (interface.mkOk t #w) v else ⌜v = GoInterface.nil⌝ }}

end spec

end EtcdGrove
end Perennial

/-
`(*clientv3.Cmp).WithKeyBytes(b)` (`client/v3/compare.go`, translated for `client/v3/namespace`, #100:
`prefixCmps` sets the prefixed key of a fresh clone). Lean-first (no Rocq counterpart); see
`InvCmp.lean`. Stated on the owned `*pb.Compare` (a `Cmp.Clone`'s, `compareOwnFresh_unfold`), as
`Cmp.WithRange`'s proof writes its clone's `RangeEnd`; the caller refreezes it (`compareFrozenAt_struct`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvCmp

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `cmp.WithKeyBytes(b)`: the comparison's `Key` field set to the slice `b`. -/
abbrev Cmp.WithKeyBytes.spec : Prop :=
  ∀ (cmpp : Loc) (c : go_etcd_io.etcd.client.v3.Cmp) (v : etcdserverpb.Compare) (b : GoSlice),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ cmpp ↦ c ∗ c.c' ↦ v }}
    (App (Val (cmpp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.Cmp.ty @!! go!"WithKeyBytes")) (Val #b))
  {{ RET #(); cmpp ↦ c ∗ c.c' ↦ ({ v with Key' := b } : etcdserverpb.Compare) }}

end spec

end EtcdGrove
end Perennial

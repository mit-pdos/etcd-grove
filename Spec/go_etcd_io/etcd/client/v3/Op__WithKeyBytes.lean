/-
`(*clientv3.Op).WithKeyBytes(b)` (`client/v3/op.go`, translated for `client/v3/namespace`, #100: it prefixes
the keys of the `Op`s it forwards). Lean-first (no Rocq counterpart); see `InvOp.lean`. Converges to
`SpecPlan/Spec/go_etcd_io/etcd/client/v3/Op__WithKeyBytes.lean` (its `OpM` is this tree's `OpFull`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvOp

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
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `op.WithKeyBytes(b)`: the key set to the caller's bytes `b` (read-only, holding `k`). -/
abbrev Op.WithKeyBytes.spec : Prop :=
  ∀ (opp : Loc) (op : go_etcd_io.etcd.client.v3.Op) (o : OpFull) (b : GoSlice) (k : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ opp ↦ op ∗ opFullAt op o ∗ b ↦*□ k }}
    (App (Val (opp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.Op.ty @!! go!"WithKeyBytes")) (Val #b))
  {{ RET #(); opp ↦ ({ op with key' := b } : go_etcd_io.etcd.client.v3.Op) ∗
      opFullAt { op with key' := b } { o with key := k } }}

end spec

end EtcdGrove
end Perennial

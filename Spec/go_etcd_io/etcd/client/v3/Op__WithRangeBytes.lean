/-
`(*clientv3.Op).WithRangeBytes(b)` (`client/v3/op.go`, translated for `client/v3/namespace`, #100: it prefixes
the keys of the `Op`s it forwards). Lean-first (no Rocq counterpart); see `InvOp.lean`. Converges to
`SpecPlan/Spec/go_etcd_io/etcd/client/v3/Op__WithRangeBytes.lean` (its `OpM` is this tree's `OpFull`).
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

/-- `op.WithRangeBytes(b)`: the range end set to the caller's bytes `b` (read-only, holding `k`); a nil `b`
sets no range end (`rangeEndSet` false, as `end` is nil again). -/
abbrev Op.WithRangeBytes.spec : Prop :=
  ∀ (opp : Loc) (op : go_etcd_io.etcd.client.v3.Op) (o : OpFull) (b : GoSlice) (k : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ opp ↦ op ∗ opFullAt op o ∗ b ↦*□ k }}
    (App (Val (opp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.Op.ty @!! go!"WithRangeBytes")) (Val #b))
  {{ RET #(); opp ↦ ({ op with end' := b } : go_etcd_io.etcd.client.v3.Op) ∗
      opFullAt { op with end' := b } { o with base := { o.base with rangeEnd := k }, rangeEndSet := decide (b ≠ slice.nil) } }}

end spec

end EtcdGrove
end Perennial

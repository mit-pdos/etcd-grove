/-
`(clientv3.Op).Txn` (`client/v3/op.go`).

Users: leasing (`leasing/txn.go`,
`leasing/util.go`: the comparisons and branches of a transaction it forwards).

Proof sketch: `opAt_unfold`.

Changes: from `specs-ref/Spec/go_etcd_io/etcd/client/v3/Op__Txn.lean`: restated over this branch's vocabulary (the `OpM` model, `opAt`, `optsAt`); otherwise unchanged.

Margin: none.
-/
module

public import SpecPlan.Spec.go_etcd_io.etcd.client.v3.Api

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace ClientV3

open Iris Iris.BI EtcdModel EtcdWire
open Classical

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `op.Txn()`: the comparisons, the `Then` and the `Else` operations (read-only). -/
def Op.Txn.spec : Prop :=
  ∀ (op : go_etcd_io.etcd.client.v3.Op) (o : OpM),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ opAt op o }}
    (App (Val (op @!! go_etcd_io.etcd.client.v3.Op.ty @!! go!"Txn")) (Val #()))
  {{ (cs ts es : GoSlice), RET (PairV (PairV #cs #ts) #es); cmpsAt cs o.cmps ∗ opsAt ts o.thenOps ∗ opsAt es o.elseOps }}

end spec

end ClientV3
end EtcdGrove
end Perennial

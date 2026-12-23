/-
`etcdserverpb.RequestOp.GetRequestTxn()` (`api/etcdserverpb/rpc.pb.go`, translated for the
quota's `storage.BackendQuota.Cost`; etcdstorage, 2026-11-20). Lean-first (no Rocq counterpart); see the txn
package's `Requests.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.Requests
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequest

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
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- `op.GetRequestTxn()` of a `*pb.RequestOp` denoting the wire operation `op` (`txn.requestOpIsW`: no
wire fact, kvscw P5): its transaction request (`txn.txnRequestIsW`: not `nil`, with its fields) if it is a
nested transaction, else `nil`. (#89 step 2, 2026-12-10: over the wire operation, `requestOpIsW`; until
then over the model's, `txn.requestOpIs0`, with `txn.txnFieldsIs0`.) -/
abbrev RequestOp.GetRequestTxn.spec : Prop :=
  ∀ (p : Loc) (op : txn.TxnOpW),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ txn.requestOpIsW p op }}
    (App (Val (p @!! go.GoType.PointerType etcdserverpb.RequestOp.ty @!! go!"GetRequestTxn"))
      (Val #()))
  {{ (r : Loc), RET #r;
      match op with
      | .txn cs ts es => txn.txnRequestIsW r { cmps := cs, thenOps := ts, elseOps := es }
      | _ => ⌜r = null⌝ }}

/-- **On a frozen operation holding exactly the content `c`** (`EtcdPb.reqOpRoC`, the codec's form, whose puts are
not `txn.putRequestIs`): the same answer, its nested transaction frozen (`EtcdPb.txnReqRoC`). -/
abbrev RequestOp.GetRequestTxn.specFrozen : Prop :=
  ∀ (p : Loc) (c : EtcdPb.ReqOpC),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ EtcdPb.reqOpRoC p c }}
    (App (Val (p @!! go.GoType.PointerType etcdserverpb.RequestOp.ty @!! go!"GetRequestTxn"))
      (Val #()))
  {{ (r : Loc), RET #r;
      match c.req with
      | some (.txn t) => EtcdPb.txnReqRoC r t
      | _ => ⌜r = null⌝ }}

end spec

end EtcdGrove
end Perennial

/-
`etcdserverpb.RequestOp.GetRequestPut()` (`api/etcdserverpb/rpc.pb.go`, translated for the
quota's `storage.BackendQuota.Cost`; etcdstorage, 2026-11-20). Lean-first (no Rocq counterpart); see the txn
package's `Requests.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.Requests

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

/-- `op.GetRequestPut()` of a `*pb.RequestOp` denoting the wire operation `op` (`txn.requestOpIsW`: its
put's whole request, no wire fact; the quota's `Cost` reads a request before `checkTxnRequest` has, kvscw P5):
its put request if it is a put, else `nil`. (#89 step 2, 2026-12-10: over `requestOpIsW`, so that the
answer is the request the operation holds, whose value `Cost` counts; until then over `txn.requestOpIs0`,
the model's operation, with some request of that model.) -/
abbrev RequestOp.GetRequestPut.spec : Prop :=
  ∀ (p : Loc) (op : txn.TxnOpW),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ txn.requestOpIsW p op }}
    (App (Val (p @!! go.GoType.PointerType etcdserverpb.RequestOp.ty @!! go!"GetRequestPut"))
      (Val #()))
  {{ (r : Loc), RET #r;
      match op with
      | .put o => txn.putRequestIs r o
      | _ => ⌜r = null⌝ }}

end spec

end EtcdGrove
end Perennial

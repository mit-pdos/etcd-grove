/-
`etcdserverpb.RequestOp.GetRequestPut()` (`api/etcdserverpb/rpc.pb.go`, translated for the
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

/-- **On a frozen operation holding exactly the content `c`** (`EtcdPb.reqOpRoC`, the codec's form; its put then is
`EtcdPb.putReqRoC`, which owns the size cache in protobuf's invariant, so not `txn.putRequestIs`): the same answer. -/
abbrev RequestOp.GetRequestPut.specFrozen : Prop :=
  ∀ (p : Loc) (c : EtcdPb.ReqOpC),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ EtcdPb.reqOpRoC p c }}
    (App (Val (p @!! go.GoType.PointerType etcdserverpb.RequestOp.ty @!! go!"GetRequestPut"))
      (Val #()))
  {{ (r : Loc), RET #r;
      match c.req with
      | some (.put q) => EtcdPb.putReqRoC r q
      | _ => ⌜r = null⌝ }}

/-- `p.GetRequestPut()` of a non-nil `*RequestOp` whose `Request` oneof holds a
`*RequestOp_RequestPut` `w`: `w.RequestPut` (read-only). -/
abbrev RequestOp.GetRequestPut.specField : Prop :=
  ∀ (p w rr : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ ⌜p ≠ null⌝ ∗
      structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
        interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestPut.ty) #w ∗
      structFieldRef etcdserverpb.RequestOp_RequestPut go!"RequestPut" w ↦□ rr }}
    (App (Val (p @!! go.GoType.PointerType etcdserverpb.RequestOp.ty @!! go!"GetRequestPut"))
      (Val #()))
  {{ RET #rr; True }}

end spec

end EtcdGrove
end Perennial

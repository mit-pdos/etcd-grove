/-
## `(*EtcdServer).Txn(ctx, r)`

**Users.** The gRPC KV handler (`api/v3rpc/key.go:130`, after `checkTxnRequest` at the server's
`--max-txn-ops`, which bounds the nesting: `txnChecked`, and the depth, `irr-depth.md`), the
grpc-proxy's adapter. Snippets: `examples/specreq/etcdserverreq/kv.go` (`ReqTxnReadOnly`,
`ReqTxnCAS`).

**Proof sketch.** `txn.IsTxnReadonly(r)` (3b: `t.readonly`). Read-only: as `Range.spec` (the
registry's ticket; the read index unless `txn.IsTxnSerializable(r)`, 3b: `t.serializable`; then
`doSerialize` with `chk` = `apply.CheckTxnAuth` (3a: the permission of `RequestOp.txn`'s
`perms` and `leases` at the auth store's state; it takes and gives back `txnReqOwn r dq' t` at a
share `dq'` the proof splits off this one's `dq` and rejoins, the range ends' `endsOk` inside it) and
`get` = `txn.Txn(...)` (3b: `TxnRun` at the member's store; a read-only run commits nothing); the
deferred `txn.WarnOfExpensiveReadOnlyTxnRequest` (3b) at the request's share, its depth premise
`txnMsgDepth t < Proto.depthMax` from `t.readonly` (only ranges: `txnMsgDepth t ≤ 3`). A write: as `Put.spec` (`raftRequest` at `.req
(.txn t)`, its depth premise from this one's; the type assertion `resp.(*pb.TxnResponse)`).

**Changes.** The old spec (`specs-ref`'s `EtcdServer__Txn.lean`: `txnPermit`, a depth premise of a
writing transaction) restated as `Put` and `Range`: one spec for both modes, the update persistent
exactly for a read (`□?`), the depth premise kept (`irr-depth.md`: the receiver's need, not v3rpc's
budget), `txnChecked` the gRPC layer's validation (2a's).
Integration X (superseded at the re-review, below): the scope premise `EtcdServerPb.endsDecoded` (its
range ends `nil` or non-empty, `nonissues/etcd-auth-empty-range-end-point-check.md`; I5's request;
2a's handler has it from grpc's decoder; a caller that
builds its range request, by 3h's `endsOk_range_intro`).

**Margin.** As `Range` and `Put` (the depth and `txnChecked` premises are `irrWf`'s). A compare-only transaction is linearizable, through the
read index (the fork's fix of `issues/etcd-txn-empty-serializable.md`: W0's model has it).

Changes: verify-round, second pass (grpc-v3rpc's request): `endsDecoded` is now a share of the request message with the pure `endsOk` fact; 2a's handler gets it by `endsDecoded_of_canon` (`Proto.norm c = c` of a decoded message), a builder by `endsDecoded_range_intro`.

Changes: recheck (RR3, RR4): `CheckTxnAuth` takes no separate `endsDecoded` share any more (3h
retired it), so the read path gives back `txnReqOwn r dq t` whole; the read-only warning's depth
bound comes from `t.readonly`, so the depth premise stays a write's only.

Changes: re-review (R-A6 N2): no separate `endsDecoded` share: the request's owned predicate (W0's `rangeReqOwn`/`txnReqOwn`) already carries `endsOk` of its content (3h's `*ReqOwn_msgAt`), and a share beside full ownership asked for more than the message (`kvServer.RangeStream` writes `r.Limit`, `r.Revision`, `r.Key`). `Proto.decodedAt`, `endsDecoded_of_decoded` and `endsDecoded_range_intro` no longer exist: 3h's `endsOk_canon` and `endsOk_range_intro`.
-/
module

public import SpecPlan.Spec.go_etcd_io.etcd.server.v3.etcdserver.ApiReq

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdServer

open Iris Iris.BI EtcdModel EtcdWire

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`s.Txn(ctx, r)`**: the transaction `t`: read-only, as `Range` (persistent update, the linearizable or serializable read); a write, as `Put` (through raft). -/
def EtcdServer.Txn.spec : Prop :=
  ∀ (s : Loc) (γ : Cluster) (q : Qp) (ctx : GoInterface) (p tls : Principal) (r : Loc) (dq : DFrac) (t : TxnReq),
  SrvCallTriple (App (App (Val (s @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty @!! go!"Txn")) (Val #ctx)) (Val #r))
    iprop(isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ isServer s γ ∗ srvGate s q ∗
        Context.ctxOk ctx ∗ reqCtxOk ctx ∗ reqPrin ctx p tls ∗ threadTok ∗ txnReqOwn r dq t ∗
        ⌜txnChecked t⌝ ∗ ⌜(Req.txn t).isRead = false → txnMsgDepth t + 1 ≤ 10000⌝)
    iprop(srvGate s q ∗ threadTok ∗ txnReqOwn r dq t) γ p tls (.txn t) (Req.txn t).isRead (ClientV3.txnReply)

end spec
end EtcdServer
end EtcdGrove
end Perennial

/-
`(*clientv3.kv).Do(ctx, op)` (`client/v3/kv.go`, translated for unit C1, the client meets the server). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.KVService
public import Proof.go_etcd_io.etcd.client.v3.DoTxn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 client

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **What `kv.Do` needs of its `Op`** `o` on a `*kv` of etcd's KV `γ` (D44): a range (any sort
option, checked against `etcdserverpb`'s enumerations, `sortNamesOk` if there
is one) with the caller's persistent atomic read of `γ`'s state or, `Q` trivial, none; a put with
no lease or a delete (any range end since N1b-4, `WithFromKey`'s included), with the caller's atomic update of `γ`'s state by it (`kvOpStep`), persistent if the
client's writes may be delivered more than once (`□?dup`), all of the request the server reads (`rangeWireOf o`, `putWireOf o`, `deleteWireOf o`); a transaction
(`OpTxn`, `Op.toTxnRequest`) is `kv.Do.spec`'s other arm (`opTxnIs`, `txnCommitPre`; #101 item 8, ledger 2026-12-21). (FIT (A) step 2, #81, S-4) A put within the cluster's workload `wl` (`KVOp.inWO`); (#81 7457510385)
a delete too. -/
def doRunOk (γ : KVNames) (wl : Option KVWl) (dup : Bool) (o : OpFull) (Q : KVState → IProp GF) : IProp GF :=
  iprop((⌜o.t = W64 1⌝ ∗ sortNamesIf o.base.sortSet ∗
      □ (⌜Q = fun _ => iprop(True)⌝ ∨ (⌜(rangeWireOf o).base.serializable = false⌝ ∗
        AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γ σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>))) ∨
    (⌜o.t = W64 2 ∧ (putWireOf o).leaseID = W64 0 ∧ KVOp.inWO wl (.put (putWireOf o))⌝ ∗
      □?dup (AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γ (kvOpStep (.put (putWireOf o)) σ) ∗ ⌜kvRoom σ⌝, COMM Q σ }>)) ∨
    (⌜o.t = W64 3 ∧ KVOp.inWO wl (.deleteRange (deleteWireOf o))⌝ ∗
      □?dup (AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γ (kvOpStep (.deleteRange (deleteWireOf o)) σ) ∗ ⌜kvRoom σ⌝, COMM Q σ }>)))

/-- `kv.Do(ctx, op)` on a `*kv` of etcd's KV `γ` (`isKv`, D44), for an `Op` `op` modelled by `op_m`
that is a range, a put or a delete (`doRunOk`): the request `op.toRangeRequest()`,
`&pb.PutRequest{...}` or `&pb.DeleteRangeRequest{...}` through the retry client's `Range`, `Put`
or `DeleteRange`, with the client's call options; `doOut` with the reply's fields as functions of
the state the update fired at (`rangeStOk`, `putStOk`, `delStOk`: since 2026-12-06 the put not refused
there). A failed put of a client that sends a write once (`dup = false`; kvscw, #84, 2026-12-06), unless the
error is the context's (`ctxErrIs`), has a description, never a transaction's refusal's (duplicate-key's,
too-many-operations'; kvscw, 2026-12-06), and at key-not-found's (`ErrKeyNotFound`, the
apply's refusal of a flagged put of a missing key) the update fired at a state where the put is
refused (`putRefusedAt`). The request fits a gRPC message (`opSizeOk`; 2026-10-30, `grpcInvokerOk`).
(FIT (A) step 2, #81, S-4) `isKvW kv γ wl dup`: members registered at the workload `wl` (`isKv` at `none`, `isKv_W`).
The update's commit is told the revision's room (`kvRoom σ`; 2026-11-05, H-rr1).
(#101 item 8, ledger 2026-12-21; shared with item 11) A transaction (`op_m.t = 4`, `OpTxn`): the `Op` the tree of the
transaction `W` (`opTxnIs`), the caller's part of `txn.Commit.spec` at `txnWireOf W` (`txnCommitPre`): the request
`op.toTxnRequest()` through the retry client's `Txn`, `txn.Commit.specO`'s result (`doTxnOut`, the reply owned) in the
`txn` field, the other fields nil. -/
abbrev kv.Do.spec : Prop :=
  ∀ (kv : Loc) (γ : KVNames) (wl : Option KVWl) (dup : Bool) (ctx : GoInterfaceOk)
    (ctx_desc : context.ContextDesc (IProp GF)) (op : go_etcd_io.etcd.client.v3.Op) (op_m : OpFull)
    (W : TxnModel) (Q : KVState → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (isKvW kv γ wl dup ∗
      ctxOk ctx ctx_desc ∗ ctxErrClient ctx ctx_desc ∗ opFullAt op op_m ∗
      (if op_m.t = W64 4 then opTxnIs op op_m W ∗ txnCommitPre γ wl dup (txnWireOf W) Q
       else doRunOk γ wl dup op_m Q ∗ ⌜opSizeOk op_m⌝)) }}
    (App (App (Val (kv @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!! go!"Do"))
      (Val #(GoInterface.ok ctx))) (Val #op))
  {{ (r : go_etcd_io.etcd.client.v3.OpResponse) (err : GoInterface), RET (PairV #r #err); levelTok 0 ∗ (if op_m.t = W64 4 then
      ⌜r.get' = null ∧ r.put' = null ∧ r.del' = null⌝ ∗ doTxnOut γ dup (txnWireOf W) Q r.txn' err
    else ((go_etcd_io.etcd.cache.v3.ctxErrIs err ∨
        (⌜op_m.t = W64 2 ∧ dup = false ∧ err ≠ GoInterface.nil⌝ -∗
          ∃ d : GoString, go_etcd_io.etcd.cache.v3.descIs err d ∗
            ⌜d ≠ go_etcd_io.etcd.cache.v3.dupKeyDesc ∧ d ≠ go_etcd_io.etcd.cache.v3.tooManyOpsDesc⌝ ∗
            (⌜d = go_etcd_io.etcd.cache.v3.keyNotFoundDesc⌝ -∗
              ∃ σ : KVState, Q σ ∗ ⌜putRefusedAt (putWireOf op_m) σ⌝))) ∗
      doOut op_m (putStOk γ (putWireOf op_m) Q) (rangeStOk γ (rangeWireOf op_m) Q)
        (delStOk (deleteWireOf op_m) Q) r err)) }}

end spec

end EtcdGrove
end Perennial

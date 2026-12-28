/-
**The `*kv`'s calls at the members** (D44, 2026-10-25): the statements of the members' lemmas of
`kv.Do`, `kv.Put`, `kv.Get`, `kv.Delete` and `txn.Commit` (`*.specM`; proved in the functions'
`Proof` files as `*.wp_members`, linked in `LinkMembers.lean`): over a `*kv` of the members `ms`
(`isKV`: each member's etcd KV specs registered at its address), the caller's side at each
member (its floor, committed index and update: `floorsAt`, `knownAt`, `putUpd`, ...), the reply
some member's (`putAns`, ...: `putReplied`, ... at that member). The results about the server's own
model use them (`ServerKV*.lean`: a member's reply's certificates and tokens); the functions' specs
(`kv.Put.spec`, ...: one KV, `isKv`, in registry form) are proved from the generic statements
(`*.specG`) at the view specs instead (stage A, 2026-11-27). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.KVService
public import Proof.go_etcd_io.etcd.client.v3.TxnModelDepth
public import Proof.go_etcd_io.etcd.client.v3.DoTxn
public import Proof.go_etcd_io.etcd.client.v3.Forward.Outcome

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

/-- **What `kv.Do` needs of its `Op`** `o` on a `*kv` of the members `ms` (D44): a range (any
sort option, checked against `etcdserverpb`'s enumerations, `sortNamesOk` if there is one: the
vertical slice's unit V2) by a reader that knows the members' committed indices at least `c` and
the floor `F` (`knownAt`), with its read update at the members (`rangeUpd`, persistent); a put
with no lease or a delete whose range end is not `[0]` (unit V2; what etcd's specs cover), with
the floor `F` and the caller's update at the members (`putUpd`, `delUpd`: persistent, or ordinary
over refusal-free members, D29), all of the request the server reads (`rangeWireOf o`,
`putWireOf o`, `deleteWireOf o`); a transaction (`OpTxn`, `Op.toTxnRequest`) is not specified
here (`kv.Txn`'s builder sends one: `txn.Commit`). -/
def doRunM (api : Loc) (ms : List (SrvAt GF)) (o : OpFull) (c : w64) (F : mvcc.Log)
    (Q : KVState → IProp GF) : IProp GF :=
  iprop((⌜o.t = W64 1⌝ ∗ sortNamesIf o.base.sortSet ∗ knownAt ms c F ∗
      □ rangeUpd ms (rangeWireOf o) Q) ∨
    (⌜o.t = W64 2 ∧ (putWireOf o).leaseID = W64 0⌝ ∗ floorsAt ms F ∗
      kvReqPre api (ms.map SrvAt.addr) (putUpd ms (putWireOf o) Q)) ∨
    (⌜o.t = W64 3⌝ ∗ floorsAt ms F ∗
      kvReqPre api (ms.map SrvAt.addr) (delUpd ms (deleteWireOf o) Q)))

/-- `kv.Do(ctx, op)` on a `*kv` of the members `ms` (`isKV`, D44), for an `Op` `op` modelled by
`o` that is a range, a put or a delete (`doRunM`): the request `op.toRangeRequest()`,
`&pb.PutRequest{...}` or `&pb.DeleteRangeRequest{...}` through the retry client's `Range`, `Put`
or `DeleteRange`, with the client's call options; `doOut` with some member's reply (`rangeAns`,
`putAns`, `delAns`). The request fits a gRPC message (`opSizeOk`; 2026-10-30, `grpcInvokerOk`). -/
abbrev kv.Do.specM : Prop :=
  ∀ (api : Loc) (ms : List (SrvAt GF)) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (opv : go_etcd_io.etcd.client.v3.Op) (o : OpFull) (c : w64) (F : mvcc.Log)
    (Q : KVState → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (isKV api ms ∗
      ctxOk ci cd ∗ ctxErrClient ci cd ∗ opFullAt opv o ∗ doRunM api ms o c F Q ∗
      ⌜opSizeOk o⌝) }}
    (App (App (Val (api @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!! go!"Do"))
      (Val #(GoInterface.ok ci))) (Val #opv))
  {{ (r : go_etcd_io.etcd.client.v3.OpResponse) (err : GoInterface), RET (PairV #r #err); levelTok 0 ∗ (doOut o (putAns ms F (putWireOf o) Q) (rangeAns ms c F (rangeWireOf o) Q)
        (delAns ms F (deleteWireOf o) Q) r err) }}

/-- `kv.Put(ctx, key, val, opts...)` on a `*kv` of the members `ms` (`isKV`, D44): `kv.Do` of
`OpPut(key, val, opts...)` (options with transformers `gs` that do not make `OpPut` panic nor
change the operation's type), a put with no lease (etcd's `Put` spec covers no other), with the
floor `F` and the caller's update at the members (`putUpd`; persistent, or ordinary over
refusal-free members: a write sent at most once, D29); the error through `ContextError`:
`putCallOut` with some member's `putReplied` for the put the server reads (`putWireOf`). The request
fits a gRPC message (`opSizeOk`; 2026-10-30, `grpcInvokerOk`). -/
abbrev kv.Put.specM : Prop :=
  ∀ (api : Loc) (ms : List (SrvAt GF)) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (key val : GoString) (sl : GoSlice) (gs : List (OpFull → OpFull)) (Q : KVState → IProp GF)
    (F : mvcc.Log),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (isKV api ms ∗
      ctxOk ci cd ∗ ctxErrClient ci cd ∗ optsAt sl gs ∗
      ⌜¬ (opPutModel key val gs).putPanics ∧ (opPutModel key val gs).t = W64 2 ∧
        (putWireOf (opPutModel key val gs)).leaseID = W64 0⌝ ∗
      floorsAt ms F ∗
      kvReqPre api (ms.map SrvAt.addr) (putUpd ms (putWireOf (opPutModel key val gs)) Q) ∗
      ⌜opSizeOk (opPutModel key val gs)⌝) }}
    (App (App (App (App (Val (api @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!!
        go!"Put")) (Val #(GoInterface.ok ci))) (Val #key)) (Val #val)) (Val #sl))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (putCallOut (putAns ms F (putWireOf (opPutModel key val gs)) Q) resp err) }}

/-- `kv.Get(ctx, key, opts...)` on a `*kv` of the members `ms` (`isKV`, D44): `OpGet(key,
opts...)` (options that do not panic, keep the range type, and may need a resource `R`, given
back: `optsAtRes`; any sort option, checked against `etcdserverpb`'s enumerations,
`sortNamesOk`: the vertical slice's unit V2), then `kv.Do`, by a reader that knows the members'
committed indices at least `c` and the floor `F` (`knownAt`), with its read update at the members
(`rangeUpd`, persistent: a read may be answered by any member, and again); the error through
`ContextError`: `rangeCallOut` with some member's `rangeReplyOk` for the range the server reads
(`rangeWireOf`), and with a valid sort option what the error tells (`rangeErrOut`; k8s 7e-1). The
request fits a gRPC message (`opSizeOk`; 2026-10-30, `grpcInvokerOk`). -/
abbrev kv.Get.specM : Prop :=
  ∀ (api : Loc) (ms : List (SrvAt GF)) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (key : GoString) (sl : GoSlice) (gs : List (OpFull → OpFull)) (R : IProp GF) (c : w64)
    (F : mvcc.Log) (Q : KVState → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (isKV api ms ∗
      ctxOk ci cd ∗ ctxErrClient ci cd ∗ optsAtRes sl gs R ∗ R ∗
      sortNamesIf (opGetModel key gs).base.sortSet ∗
      ⌜¬ opGetPanics gs ∧ (opGetModel key gs).t = W64 1⌝ ∗
      knownAt ms c F ∗ □ rangeUpd ms (rangeWireOf (opGetModel key gs)) Q ∗
      ⌜opSizeOk (opGetModel key gs)⌝) }}
    (App (App (App (Val (api @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!!
        go!"Get")) (Val #(GoInterface.ok ci))) (Val #key)) (Val #sl))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (R ∗ rangeCallOut (rangeAns ms c F (rangeWireOf (opGetModel key gs)) Q) resp err ∗
      (⌜sortValid (opGetModel key gs) = true⌝ →
        rangeErrOut ms c F (rangeWireOf (opGetModel key gs)) Q err)) }}

/-- `kv.Delete(ctx, key, opts...)` on a `*kv` of the members `ms` (`isKV`, D44): `kv.Do` of
`OpDelete(key, opts...)` (options with transformers `gs` that do not make `OpDelete` panic nor
change the operation's type), a delete whose range end is not `[0]` (etcd's `DeleteRange` spec
covers no other: `WithFromKey`'s), with the floor `F` and the caller's update at the members
(`delUpd`; persistent, or ordinary over refusal-free members, D29); the error through
`ContextError`: `deleteCallOut` with some member's `deleteReplied` for the delete the server reads
(`deleteWireOf`). The request fits a gRPC message (`opSizeOk`; 2026-10-30, `grpcInvokerOk`). -/
abbrev kv.Delete.specM : Prop :=
  ∀ (api : Loc) (ms : List (SrvAt GF)) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (key : GoString) (sl : GoSlice) (gs : List (OpFull → OpFull)) (Q : KVState → IProp GF)
    (F : mvcc.Log),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (isKV api ms ∗
      ctxOk ci cd ∗ ctxErrClient ci cd ∗ optsAt sl gs ∗
      ⌜¬ opDeletePanics key gs ∧ (opDeleteModel key gs).t = W64 3⌝ ∗
      floorsAt ms F ∗
      kvReqPre api (ms.map SrvAt.addr) (delUpd ms (deleteWireOf (opDeleteModel key gs)) Q) ∗
      ⌜opSizeOk (opDeleteModel key gs)⌝) }}
    (App (App (App (Val (api @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!!
        go!"Delete")) (Val #(GoInterface.ok ci))) (Val #key)) (Val #sl))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (deleteCallOut (delAns ms F (deleteWireOf (opDeleteModel key gs)) Q) resp err) }}

/-- `t.Commit()` on a builder at `b` over a `*kv` of the members `ms` (its registrations
`kvRegs`, D44): the request `&pb.TxnRequest{Compare: cmps, Success: sus, Failure: fas}` (the
transaction `txnWireOf b.model` on the wire, within protobuf's
recursion limit, `txnDepthOk`; until 2026-12-06 of plain
operations, `notes/txn-nested.md`, Q2 lifted)
through the `*kv`'s retry client's `Txn`, with the client's call options, by a caller that knows
the members' committed indices at least `c` and the floor `F` (`knownAt`), with its update at
the members (`txnUpd`; persistent, or ordinary over refusal-free members, D29): the call's answer
(`txnCallOut` with some member's `txnReplied`; the error through `ContextError`, a client error).
The builder is spent (its slices are now the request's). The request fits a gRPC message
(`txnSizeOk`; 2026-10-30, `grpcInvokerOk`). -/
abbrev txn.Commit.specM : Prop :=
  ∀ (tp : Loc) (ms : List (SrvAt GF)) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (b : TxnBuild) (c : w64) (F : mvcc.Log) (Q : KVState → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (txnObjAt tp (ms.map SrvAt.addr) ci cd b ∗ kvRegs ms ∗
      ⌜txnDepthOk (txnWireOf b.model)⌝ ∗ knownAt ms c F ∗
      txnReqPre tp (ms.map SrvAt.addr) (txnUpd ms (txnWireOf b.model) Q) ∗
      ⌜txnSizeOk (txnWireOf b.model)⌝) }}
    (App (Val (tp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.txn.ty @!! go!"Commit"))
      (Val #()))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (txnCallOut (txnAns ms c F (txnWireOf b.model) Q) resp err) }}

/-- `txn.Commit.specM` over the members' registrations within the workload `wl` (`kvRegsW`; FIT (A) step 2,
#81), for a transaction whose writes are within `wl` if it writes (kvscw's merge, 2026-12-06: the
transaction's premise `txn.Commit.specM`'s, nested, Q2 lifted). -/
abbrev txn.Commit.specMW : Prop :=
  ∀ (tp : Loc) (ms : List (SrvAt GF)) (wl : Option KVWl) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (b : TxnBuild) (c : w64) (F : mvcc.Log) (Q : KVState → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (txnObjAt tp (ms.map SrvAt.addr) ci cd b ∗ kvRegsW wl ms ∗
      ⌜txnDepthOk (txnWireOf b.model) ∧
        (txn.txnReadonly (txnWireOf b.model) = false → KVOp.inWO wl (.txn (txnWireOf b.model)))⌝ ∗
      knownAt ms c F ∗
      txnReqPre tp (ms.map SrvAt.addr) (txnUpd ms (txnWireOf b.model) Q) ∗
      ⌜txnSizeOk (txnWireOf b.model)⌝) }}
    (App (Val (tp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.txn.ty @!! go!"Commit"))
      (Val #()))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (txnCallOut (txnAns ms c F (txnWireOf b.model) Q) resp err) }}

/-- **What `kv.Do` needs of its `Op`, for specs `Sp`, `Sr`, `Sd` registered at the connection**
(the transport's terms, as the retry client's specs take them; `kv.Do.wp_proof` instantiates
them with the members' specs, `kvPutSpec`, ...): a range, the method registered with `Sr` and the
caller's `□ ▷ Sr (rangeWireOf o) Qr`; a put or a delete, `Sp`'s or `Sd`'s request precondition
(`kvReqPre`). Since 2026-10-28 (the auth plan's E3zc) the specs are metadata-indexed
(`GrpcSpecMd`; a plain one is `GrpcSpec.md`), each precondition at every metadata an attempt of the
call on the `*kv`'s connection `conn` with a context of outgoing metadata `om` may deliver
(`attemptPre`; errdesc stage 1, 2026-11-20: until then indexed by the context); a range's
with the caller's error outcome `Ψr` (k8s 7e-1; none by default), a put's with `Ψp` (kvscw, #84,
2026-12-06; none by default). -/
def doRunGen (api conn : Loc) (addr : List GoString) (om : GrpcMd) (o : OpFull)
    (Sp : GrpcSpecMd (GF := GF) pbPutRequestU pbPutResponse) (Qp : PutRespM → IProp GF)
    (Sr : GrpcSpecMd (GF := GF) pbRangeRequestU pbRangeResponse) (Qr : RangeRespM → IProp GF)
    (Sd : GrpcSpecMd (GF := GF) pbDeleteRangeRequestU pbDeleteRangeResponse)
    (Qd : DelRespM → IProp GF) (Ψr : GoString → IProp GF := fun _ => iprop(True))
    (Ψp : GoString → IProp GF := fun _ => iprop(True))
    (Ψd : GoString → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop((⌜o.t = W64 1⌝ ∗ sortNamesIf o.base.sortSet ∗
      isGrpcRpcsMd addr go!"/etcdserverpb.KV/Range" Sr ∗
      □ ▷ attemptPre conn om Sr (rangeWireOf o) Qr Ψr) ∨
    (⌜o.t = W64 2⌝ ∗ isGrpcRpcsMd addr go!"/etcdserverpb.KV/Put" Sp ∗
      kvReqPre api addr (attemptPre conn om Sp (putWireOf o) Qp Ψp)) ∨
    (⌜o.t = W64 3⌝ ∗ isGrpcRpcsMd addr go!"/etcdserverpb.KV/DeleteRange" Sd ∗
      kvReqPre api addr (attemptPre conn om Sd (deleteWireOf o) Qd Ψd)))

/-- **What `kv.Do` needs of a transaction, for a spec `St` registered for `Txn` at the connection** (#101
item 8, 2026-12-21; `txn.Commit.specG`'s, the request `op.toTxnRequest()` of the `Op`'s transaction `W`,
`opTxnIs`): the method registered with `St`, the caller's request precondition at every attempt's metadata for the
wire transaction `txnWireOf W` (`kvReqPre`, as a put's), with its answer `Qt` and error outcome `Ψt`; the request
fits a gRPC message and protobuf-go's recursion limit. -/
def doRunTxnGen (api conn : Loc) (addr : List GoString) (om : GrpcMd) (W : TxnModel)
    (St : GrpcSpecMd (GF := GF) pbTxnRequestU pbTxnResponse) (Qt : TxnRespM → IProp GF)
    (Ψt : GoString → IProp GF) : IProp GF :=
  iprop(isGrpcRpcsMd addr go!"/etcdserverpb.KV/Txn" St ∗
    kvReqPre api addr (attemptPre conn om St (txnWireOf W) Qt Ψt) ∗
    ⌜txnSizeOk (txnWireOf W) ∧ txnModelDepth (txnWireOf W) ≤ EtcdPb.pbRecursionLimit⌝)

/-- The `OpResponse` field selected by a non-transaction operation carries
the requested reply view. The other result fields are nil. -/
def doOutFor (fwd : Bool) (o : OpFull) (Qp : PutRespM → IProp GF) (Qr : RangeRespM → IProp GF)
    (Qd : DelRespM → IProp GF) (r : go_etcd_io.etcd.client.v3.OpResponse) (err : GoInterface) :
    IProp GF :=
  iprop(⌜doOthersNil o r⌝ ∗
    (if o.t = W64 1 then rangeCallOutFor fwd Qr r.get' err
    else if o.t = W64 2 then putCallOutFor fwd Qp r.put' err
    else deleteCallOutFor fwd Qd r.del' err))

/-- `kv.Do` preserves the requested response view on each successful
retry call. Both views use the same metadata and error guarantees. -/
abbrev kv.Do.specGFor (fwd : Bool) : Prop :=
    ∀ (api conn : Loc) (addr : List GoString) (ci : GoInterfaceOk)
      (om : GrpcMd) (cd : context.ContextDesc (IProp GF)) (opv : go_etcd_io.etcd.client.v3.Op) (o : OpFull)
      (Sp : GrpcSpecMd (GF := GF) pbPutRequestU pbPutResponse) (Qp : PutRespM → IProp GF)
      (Sr : GrpcSpecMd (GF := GF) pbRangeRequestU pbRangeResponse) (Qr : RangeRespM → IProp GF)
      (Sd : GrpcSpecMd (GF := GF) pbDeleteRangeRequestU pbDeleteRangeResponse)
      (Qd : DelRespM → IProp GF) (Ψr Ψp : GoString → IProp GF)
      (St : GrpcSpecMd (GF := GF) pbTxnRequestU pbTxnResponse) (Qt : TxnRespM → IProp GF)
      (Ψt : GoString → IProp GF) (W : TxnModel) (Ψd : GoString → IProp GF),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (kvObjAtC api conn addr ∗
        metadata.outMD ci om ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗ opFullAt opv o ∗
        (if o.t = W64 4 then opTxnIs opv o W ∗ doRunTxnGen api conn addr om W St Qt Ψt
         else doRunGen api conn addr om o Sp Qp Sr Qr Sd Qd Ψr Ψp Ψd ∗ ⌜opSizeOk o⌝)) }}
      (App (App (Val (api @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!! go!"Do"))
        (Val #(GoInterface.ok ci))) (Val #opv))
    {{ (r : go_etcd_io.etcd.client.v3.OpResponse) (err : GoInterface), RET (PairV #r #err); levelTok 0 ∗ (if o.t = W64 4 then
        ⌜r.get' = null ∧ r.put' = null ∧ r.del' = null⌝ ∗
        (⌜err ≠ GoInterface.nil⌝ -∗
          (ifcErrOut go!"/etcdserverpb.KV/Txn" addr Ψt err ∨ go_etcd_io.etcd.cache.v3.ctxErrIs err)) ∗
        txnCallOutFor fwd Qt r.txn' err
      else ((go_etcd_io.etcd.cache.v3.ctxErrIs err ∨
          ((⌜o.t = W64 1 ∧ err ≠ GoInterface.nil ∧ sortValid o = true⌝ -∗
            ifcErrOutA go!"/etcdserverpb.KV/Range" addr Ψr err) ∗
          (⌜o.t = W64 2 ∧ err ≠ GoInterface.nil⌝ -∗ ifcErrOutA go!"/etcdserverpb.KV/Put" addr Ψp err) ∗
          (⌜o.t = W64 3 ∧ err ≠ GoInterface.nil⌝ -∗
            ifcErrOutA go!"/etcdserverpb.KV/DeleteRange" addr Ψd err))) ∗
        doOutFor fwd o Qp Qr Qd r err)) }}

/-- **`kv.Do(ctx, op)` for any specs registered at the connection** (`doRunGen`, the transport's
terms; the auth plan's E3zc: what the members' calls in either auth mode instantiate,
`kv.Do.wp_members` at the plain specs): `doOut`, and a failed range with a valid sort option, or a
failed put (kvscw, #84, 2026-12-06), the caller's error outcome (`ifcErrOutA`; k8s 7e-1), unless the error is the context's (`ctxErrIs`;
incomingof Part B, 2026-11-18: stated outside the condition, so that `kv.Get` can fix the context
message at its own `ContextError` call). The request fits a gRPC message (`opSizeOk`;
2026-10-30, `grpcInvokerOk`). (#101 item 8, 2026-12-21) A transaction (`o.t = 4`): the `Op` the tree of
`W` (`opTxnIs`), `doRunTxnGen` at the spec `St`; `txnCallOut Qt` of the reply in the `txn` field (the other fields
nil), an error with the caller's error outcome `Ψt` or the context's (`txn.Commit.specG`'s). -/
abbrev kv.Do.specG : Prop :=
    ∀ (api conn : Loc) (addr : List GoString) (ci : GoInterfaceOk)
      (om : GrpcMd) (cd : context.ContextDesc (IProp GF)) (opv : go_etcd_io.etcd.client.v3.Op) (o : OpFull)
      (Sp : GrpcSpecMd (GF := GF) pbPutRequestU pbPutResponse) (Qp : PutRespM → IProp GF)
      (Sr : GrpcSpecMd (GF := GF) pbRangeRequestU pbRangeResponse) (Qr : RangeRespM → IProp GF)
      (Sd : GrpcSpecMd (GF := GF) pbDeleteRangeRequestU pbDeleteRangeResponse)
      (Qd : DelRespM → IProp GF) (Ψr Ψp : GoString → IProp GF)
      (St : GrpcSpecMd (GF := GF) pbTxnRequestU pbTxnResponse) (Qt : TxnRespM → IProp GF)
      (Ψt : GoString → IProp GF) (W : TxnModel) (Ψd : GoString → IProp GF),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (kvObjAtC api conn addr ∗
        metadata.outMD ci om ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗ opFullAt opv o ∗
        (if o.t = W64 4 then opTxnIs opv o W ∗ doRunTxnGen api conn addr om W St Qt Ψt
         else doRunGen api conn addr om o Sp Qp Sr Qr Sd Qd Ψr Ψp Ψd ∗ ⌜opSizeOk o⌝)) }}
      (App (App (Val (api @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!! go!"Do"))
        (Val #(GoInterface.ok ci))) (Val #opv))
    {{ (r : go_etcd_io.etcd.client.v3.OpResponse) (err : GoInterface), RET (PairV #r #err); levelTok 0 ∗ (if o.t = W64 4 then
        ⌜r.get' = null ∧ r.put' = null ∧ r.del' = null⌝ ∗
        (⌜err ≠ GoInterface.nil⌝ -∗
          (ifcErrOut go!"/etcdserverpb.KV/Txn" addr Ψt err ∨ go_etcd_io.etcd.cache.v3.ctxErrIs err)) ∗
        txnCallOut Qt r.txn' err
      else ((go_etcd_io.etcd.cache.v3.ctxErrIs err ∨
          ((⌜o.t = W64 1 ∧ err ≠ GoInterface.nil ∧ sortValid o = true⌝ -∗
            ifcErrOutA go!"/etcdserverpb.KV/Range" addr Ψr err) ∗
          (⌜o.t = W64 2 ∧ err ≠ GoInterface.nil⌝ -∗ ifcErrOutA go!"/etcdserverpb.KV/Put" addr Ψp err) ∗
          (⌜o.t = W64 3 ∧ err ≠ GoInterface.nil⌝ -∗
            ifcErrOutA go!"/etcdserverpb.KV/DeleteRange" addr Ψd err))) ∗
        doOut o Qp Qr Qd r err)) }}

/-- **`kv.Put(ctx, key, val, opts...)` for any spec registered for `Put` at the connection** (the
auth plan's E3zc; `kv.Put.specM`'s, in the transport's terms: the caller's request precondition at
every attempt's metadata, `attemptPre`, its answer `Qp`): `putCallOut Qp`, an error with the caller's
error outcome `Ψp` (`ifcErrOutA`; kvscw, #84, 2026-12-06: a refusal's description, as `kv.Get.specG`'s),
or the context's error (`ctxErrIs`: its message a context message, no handler's). The request fits a gRPC message (`opSizeOk`; 2026-10-30, `grpcInvokerOk`). -/
abbrev kv.Put.specG : Prop :=
  ∀ (api conn : Loc) (addr : List GoString) (ci : GoInterfaceOk)
    (om : GrpcMd) (cd : context.ContextDesc (IProp GF)) (key val : GoString) (sl : GoSlice)
    (gs : List (OpFull → OpFull)) (Sp : GrpcSpecMd (GF := GF) pbPutRequestU pbPutResponse)
    (Qp : PutRespM → IProp GF) (Ψp : GoString → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (kvObjAtC api conn addr ∗
      metadata.outMD ci om ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗ optsAt sl gs ∗
      ⌜¬ (opPutModel key val gs).putPanics ∧ (opPutModel key val gs).t = W64 2⌝ ∗
      isGrpcRpcsMd addr go!"/etcdserverpb.KV/Put" Sp ∗
      kvReqPre api addr
        (attemptPre conn om Sp (putWireOf (opPutModel key val gs)) Qp Ψp) ∗
      ⌜opSizeOk (opPutModel key val gs)⌝) }}
    (App (App (App (App (Val (api @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!!
        go!"Put")) (Val #(GoInterface.ok ci))) (Val #key)) (Val #val)) (Val #sl))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ ((⌜err ≠ GoInterface.nil⌝ -∗
        (ifcErrOutA go!"/etcdserverpb.KV/Put" addr Ψp err ∨ go_etcd_io.etcd.cache.v3.ctxErrIs err)) ∗
      putCallOut Qp resp err) }}

/-- **`kv.Get(ctx, key, opts...)` for any spec registered for `Range` at the connection** (the
auth plan's E3zc; `kv.Get.specM`'s, in the transport's terms): `R` back, `rangeCallOut Qr`, an error
of a valid sort option with the caller's error outcome `Ψr` (`ifcErrOutA`; k8s 7e-1), or the context's
error (incomingof Part B). The request fits a gRPC message (`opSizeOk`; 2026-10-30, `grpcInvokerOk`). -/
abbrev kv.Get.specG : Prop :=
  ∀ (api conn : Loc) (addr : List GoString) (ci : GoInterfaceOk)
    (om : GrpcMd) (cd : context.ContextDesc (IProp GF)) (key : GoString) (sl : GoSlice)
    (gs : List (OpFull → OpFull)) (R : IProp GF)
    (Sr : GrpcSpecMd (GF := GF) pbRangeRequestU pbRangeResponse) (Qr : RangeRespM → IProp GF)
    (Ψr : GoString → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (kvObjAtC api conn addr ∗
      metadata.outMD ci om ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗ optsAtRes sl gs R ∗ R ∗
      sortNamesIf (opGetModel key gs).base.sortSet ∗
      ⌜¬ opGetPanics gs ∧ (opGetModel key gs).t = W64 1⌝ ∗
      isGrpcRpcsMd addr go!"/etcdserverpb.KV/Range" Sr ∗
      □ ▷ attemptPre conn om Sr (rangeWireOf (opGetModel key gs)) Qr Ψr ∗
      ⌜opSizeOk (opGetModel key gs)⌝) }}
    (App (App (App (Val (api @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!!
        go!"Get")) (Val #(GoInterface.ok ci))) (Val #key)) (Val #sl))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ ((⌜err ≠ GoInterface.nil ∧ sortValid (opGetModel key gs) = true⌝ -∗
        (ifcErrOutA go!"/etcdserverpb.KV/Range" addr Ψr err ∨
          ⌜∃ e : GoInterfaceOk, err = GoInterface.ok e ∧ go_etcd_io.etcd.cache.v3.ctxErrShape e⌝)) ∗
      R ∗ rangeCallOut Qr resp err) }}

/-- Preserve the context error message for callers that must classify failed reads. -/
abbrev kv.Get.specGC : Prop :=
  ∀ (api conn : Loc) (addr : List GoString) (ci : GoInterfaceOk)
    (om : GrpcMd) (cd : context.ContextDesc (IProp GF)) (key : GoString) (sl : GoSlice)
    (gs : List (OpFull → OpFull)) (R : IProp GF)
    (Sr : GrpcSpecMd (GF := GF) pbRangeRequestU pbRangeResponse) (Qr : RangeRespM → IProp GF)
    (Ψr : GoString → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (kvObjAtC api conn addr ∗
      metadata.outMD ci om ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗ optsAtRes sl gs R ∗ R ∗
      sortNamesIf (opGetModel key gs).base.sortSet ∗
      ⌜¬ opGetPanics gs ∧ (opGetModel key gs).t = W64 1⌝ ∗
      isGrpcRpcsMd addr go!"/etcdserverpb.KV/Range" Sr ∗
      □ ▷ attemptPre conn om Sr (rangeWireOf (opGetModel key gs)) Qr Ψr ∗
      ⌜opSizeOk (opGetModel key gs)⌝) }}
    (App (App (App (Val (api @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!!
        go!"Get")) (Val #(GoInterface.ok ci))) (Val #key)) (Val #sl))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ ((⌜err ≠ GoInterface.nil ∧ sortValid (opGetModel key gs) = true⌝ -∗
        (ifcErrOutA go!"/etcdserverpb.KV/Range" addr Ψr err ∨
          go_etcd_io.etcd.cache.v3.ctxErrIs err)) ∗
      R ∗ rangeCallOut Qr resp err) }}

/-- **`kv.Delete(ctx, key, opts...)` for any spec registered for `DeleteRange` at the connection**
(the auth plan's E3zc; `kv.Delete.specM`'s, in the transport's terms): `deleteCallOut Qd`. The
request fits a gRPC message (`opSizeOk`; 2026-10-30, `grpcInvokerOk`). -/
abbrev kv.Delete.specG : Prop :=
  ∀ (api conn : Loc) (addr : List GoString) (ci : GoInterfaceOk)
    (om : GrpcMd) (cd : context.ContextDesc (IProp GF)) (key : GoString) (sl : GoSlice)
    (gs : List (OpFull → OpFull))
    (Sd : GrpcSpecMd (GF := GF) pbDeleteRangeRequestU pbDeleteRangeResponse)
    (Qd : DelRespM → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (kvObjAtC api conn addr ∗
      metadata.outMD ci om ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗ optsAt sl gs ∗
      ⌜¬ opDeletePanics key gs ∧ (opDeleteModel key gs).t = W64 3⌝ ∗
      isGrpcRpcsMd addr go!"/etcdserverpb.KV/DeleteRange" Sd ∗
      kvReqPre api addr
        (attemptPre conn om Sd (deleteWireOf (opDeleteModel key gs)) Qd) ∗
      ⌜opSizeOk (opDeleteModel key gs)⌝) }}
    (App (App (App (Val (api @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!!
        go!"Delete")) (Val #(GoInterface.ok ci))) (Val #key)) (Val #sl))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (deleteCallOut Qd resp err) }}

/-- **`kv.Delete.specG` with the caller's error outcome** (2026-12-24): an error carries `Ψd` at its description
(`ifcErrOutA`, as `kv.Put.specG`'s), or is the context's (`ctxErrIs`). What a caller that must know which errors
a delete does not give takes (`kv.Delete.specNS`: never out of space). -/
abbrev kv.Delete.specGE : Prop :=
  ∀ (api conn : Loc) (addr : List GoString) (ci : GoInterfaceOk)
    (om : GrpcMd) (cd : context.ContextDesc (IProp GF)) (key : GoString) (sl : GoSlice)
    (gs : List (OpFull → OpFull))
    (Sd : GrpcSpecMd (GF := GF) pbDeleteRangeRequestU pbDeleteRangeResponse)
    (Qd : DelRespM → IProp GF) (Ψd : GoString → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (kvObjAtC api conn addr ∗
      metadata.outMD ci om ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗ optsAt sl gs ∗
      ⌜¬ opDeletePanics key gs ∧ (opDeleteModel key gs).t = W64 3⌝ ∗
      isGrpcRpcsMd addr go!"/etcdserverpb.KV/DeleteRange" Sd ∗
      kvReqPre api addr
        (attemptPre conn om Sd (deleteWireOf (opDeleteModel key gs)) Qd Ψd) ∗
      ⌜opSizeOk (opDeleteModel key gs)⌝) }}
    (App (App (App (Val (api @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!!
        go!"Delete")) (Val #(GoInterface.ok ci))) (Val #key)) (Val #sl))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ ((⌜err ≠ GoInterface.nil⌝ -∗
        (ifcErrOutA go!"/etcdserverpb.KV/DeleteRange" addr Ψd err ∨ go_etcd_io.etcd.cache.v3.ctxErrIs err)) ∗
      deleteCallOut Qd resp err) }}

/-- `kv.Delete.specGE` at no error outcome. -/
theorem kv.Delete.specG_of (h : kv.Delete.specGE (GF := GF) (hG := hG)) :
    kv.Delete.specG (GF := GF) (hG := hG) := by
  intro api conn addr ci om cd key sl gs Sd Qd
  iintro %Φ Hpre HΦ
  iapply (h api conn addr ci om cd key sl gs Sd Qd (fun _ => iprop(True))) $$ Hpre
  inext
  iintro %resp %err ⟨Hlt, -, Hout⟩
  iapply HΦ
  iframe Hlt Hout

/-- **`t.Commit()` for any spec registered for `Txn` at the connection** (the auth plan's E3zc;
`txn.Commit.specM`'s, in the transport's terms: the builder's `*kv` `api` over `conn`, the caller's
request precondition at every attempt's metadata): `txnCallOut Q`. The request fits a gRPC message
(`txnSizeOk`; 2026-10-30, `grpcInvokerOk`), and is nested within protobuf-go's recursion limit
(2026-12-05, `kVClient.Txn.spec`'s premise: `txnDepthOk`).
An error carries the caller's error outcome `Ψe` (`ifcErrOut`; kvscw, #84, 2026-12-06: a refusal's
description, as `kv.Get.specG`'s), or is the context's (`ctxErrIs`). -/
abbrev txn.Commit.specG : Prop :=
    ∀ (tp api conn : Loc) (addr : List GoString) (ci : GoInterfaceOk)
      (om : GrpcMd) (cd : context.ContextDesc (IProp GF))
      (b : TxnBuild) (Spec : GrpcSpecMd (GF := GF) pbTxnRequestU pbTxnResponse)
      (Q : TxnRespM → IProp GF) (Ψe : GoString → IProp GF),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (txnObjAt tp addr ci cd b ∗
        metadata.outMD ci om ∗
        txnKvIs tp api ∗ kvObjAtC api conn addr ∗
        isGrpcRpcsMd addr go!"/etcdserverpb.KV/Txn" Spec ∗
        txnReqPre tp addr (attemptPre conn om Spec (txnWireOf b.model) Q Ψe) ∗
      ⌜txnSizeOk (txnWireOf b.model) ∧ txnModelDepth (txnWireOf b.model) ≤ EtcdPb.pbRecursionLimit⌝) }}
      (App (Val (tp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.txn.ty @!! go!"Commit"))
        (Val #()))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ ((⌜err ≠ GoInterface.nil⌝ -∗
          (ifcErrOut go!"/etcdserverpb.KV/Txn" addr Ψe err ∨ go_etcd_io.etcd.cache.v3.ctxErrIs err)) ∗
        txnCallOut Q resp err) }}

/-- **`kv.Compact(ctx, rev)` with no options, for any spec registered for `Compact` at the
connection** (`kv.Compact.spec`'s in the transport's terms; stage S1 of the defined `etcdSvc`,
2026-11-27): the request `⟨rev, false⟩` (not physical) through the retry client's `Compact`, the
caller's request precondition at every attempt's metadata, persistent (a compaction may be
delivered more than once). The caller chooses the reply view for `compactCallOutFor fwd Qc`.
Errors pass through `ContextError`. -/
abbrev kv.Compact.specGFor (fwd : Bool) : Prop :=
  ∀ (api conn : Loc) (addr : List GoString) (ci : GoInterfaceOk)
    (om : GrpcMd) (cd : context.ContextDesc (IProp GF)) (rev : w64)
    (Sc : GrpcSpecMd (GF := GF) pbCompactionRequestU pbCompactionResponse)
    (Qc : CompactRespM → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (kvObjAtC api conn addr ∗
      metadata.outMD ci om ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗
      isGrpcRpcsMd addr go!"/etcdserverpb.KV/Compact" Sc ∗
      □ ▷ attemptPre conn om Sc (⟨rev, false⟩ : CompactReqM) Qc) }}
    (App (App (App (Val (api @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!!
        go!"Compact")) (Val #(GoInterface.ok ci))) (Val #rev)) (Val #slice.nil))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ compactCallOutFor fwd Qc resp err }}

/-- **`kv.Compact.specGFor` with the caller's error outcome** (2026-12-24): as `kv.Delete.specGE`. -/
abbrev kv.Compact.specGEFor (fwd : Bool) : Prop :=
  ∀ (api conn : Loc) (addr : List GoString) (ci : GoInterfaceOk)
    (om : GrpcMd) (cd : context.ContextDesc (IProp GF)) (rev : w64)
    (Sc : GrpcSpecMd (GF := GF) pbCompactionRequestU pbCompactionResponse)
    (Qc : CompactRespM → IProp GF) (Ψc : GoString → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (kvObjAtC api conn addr ∗
      metadata.outMD ci om ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗
      isGrpcRpcsMd addr go!"/etcdserverpb.KV/Compact" Sc ∗
      □ ▷ attemptPre conn om Sc (⟨rev, false⟩ : CompactReqM) Qc Ψc) }}
    (App (App (App (Val (api @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!!
        go!"Compact")) (Val #(GoInterface.ok ci))) (Val #rev)) (Val #slice.nil))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (⌜err ≠ GoInterface.nil⌝ -∗
        (ifcErrOutA go!"/etcdserverpb.KV/Compact" addr Ψc err ∨ go_etcd_io.etcd.cache.v3.ctxErrIs err)) ∗
      compactCallOutFor fwd Qc resp err }}

/-- `kv.Compact.specGEFor` at no error outcome. -/
theorem kv.Compact.specGFor_of (fwd : Bool) (h : kv.Compact.specGEFor (GF := GF) (hG := hG) fwd) :
    kv.Compact.specGFor (GF := GF) (hG := hG) fwd := by
  intro api conn addr ci om cd rev Sc Qc
  iintro %Φ Hpre HΦ
  iapply (h api conn addr ci om cd rev Sc Qc (fun _ => iprop(True))) $$ Hpre
  inext
  iintro %resp %err ⟨Hlt, -, Hout⟩
  iapply HΦ
  iframe Hlt Hout

/-- The ordinary client keeps its original reply predicate. -/
abbrev kv.Compact.specG : Prop :=
  ∀ (api conn : Loc) (addr : List GoString) (ci : GoInterfaceOk)
    (om : GrpcMd) (cd : context.ContextDesc (IProp GF)) (rev : w64)
    (Sc : GrpcSpecMd (GF := GF) pbCompactionRequestU pbCompactionResponse)
    (Qc : CompactRespM → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (kvObjAtC api conn addr ∗
      metadata.outMD ci om ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗
      isGrpcRpcsMd addr go!"/etcdserverpb.KV/Compact" Sc ∗
      □ ▷ attemptPre conn om Sc (⟨rev, false⟩ : CompactReqM) Qc) }}
    (App (App (App (Val (api @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!!
        go!"Compact")) (Val #(GoInterface.ok ci))) (Val #rev)) (Val #slice.nil))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ compactCallOut Qc resp err }}

/-! ### A refusal's error at the caller (kvscw, #84)

`kv.Put.specG`'s and `txn.Commit.specG`'s error outcome, at an error equal to one of `rpctypes`'
`EtcdError` variables whose description is a handler's (`handlerDescs`): the caller's `Ψe` at it. -/

omit package_sem in
/-- A context error (`ctxErrIs`) is no `rpctypes` `EtcdError` variable's value: its type is not
`EtcdError` (`ctxErrShape`). -/
theorem ctxErrIs_not_etcdErrorVar (X d : GoString) (err : GoInterface) :
    (∃ x : go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError,
      globalAddr X ↦□ interface.mkOk go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty #x ∗
      ⌜x.desc' = d⌝ : IProp GF) ⊢
      (globalAddr X ↦□ err : IProp GF) -∗ go_etcd_io.etcd.cache.v3.ctxErrIs err -∗ False := by
  iintro ⟨%x, #Hx, -⟩ #He #Hc
  icombine He Hx gives %h
  subst h
  iunfold go_etcd_io.etcd.cache.v3.ctxErrIs at Hc
  icases Hc with ⟨%e, %m, %hc, -⟩
  obtain ⟨he, -, hs⟩ := hc
  simp only [interface.mkOk] at he
  injection he with he
  subst he
  exact absurd rfl hs.1

omit package_sem in
/-- **An error equal to an `rpctypes` variable `X` of description `d`** (`err == rpctypes.X`), with a
handler's description, out of a KV call's error outcome (`ifcErrOut`, or the context's error, as
`kv.Put.specG`'s and `txn.Commit.specG`'s): the caller's `Ψe d`, for a KV method no
endpoint refuses (`noRefusalFor`). A context error is no `EtcdError` (`ctxErrIs_not_etcdErrorVar`). -/
theorem callErr_of_etcdErrorVar [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.TypeAssumptions]
    (method : GoString) (addr : List GoString) (Ψe : GoString → IProp GF) (err : GoInterface)
    (X d : GoString) (hd : d ∈ handlerDescs) :
    (∃ x : go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError,
      globalAddr X ↦□ interface.mkOk go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty #x ∗
      ⌜x.desc' = d⌝ : IProp GF) ⊢
      (globalAddr X ↦□ err : IProp GF) -∗ ⌜kvMethod method⌝ -∗ noRefusalFor method addr -∗
      (ifcErrOut method addr Ψe err ∨ go_etcd_io.etcd.cache.v3.ctxErrIs err) -∗
      Ψe d := by
  iintro #Hv #He %hk #Hn H
  icases H with (H | #Hc)
  · iunfold ifcErrOut at H
    icases H with ⟨%m, #Hm, H⟩
    ihave %hm := go_etcd_io.etcd.cache.v3.descIs_of_etcdErrorVar X d m err $$ Hv He Hm
    subst hm
    iapply H $$ %hk Hn %hd
  · iexfalso
    iapply (ctxErrIs_not_etcdErrorVar X d err) $$ Hv He Hc

omit package_sem in
/-- **`err == rpctypes.ErrKeyNotFound`** after a KV call (`callErr_of_etcdErrorVar`): `Ψe keyNotFoundDesc`. -/
theorem callErr_keyNotFound [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.TypeAssumptions]
    (method : GoString) (addr : List GoString) (Ψe : GoString → IProp GF) (err : GoInterface) :
    go_etcd_io.etcd.cache.v3.rpctypesInit (GF := GF) ⊢
      (globalAddr go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrKeyNotFound ↦□ err : IProp GF) -∗
      ⌜kvMethod method⌝ -∗ noRefusalFor method addr -∗
      (ifcErrOut method addr Ψe err ∨ go_etcd_io.etcd.cache.v3.ctxErrIs err) -∗
      Ψe go_etcd_io.etcd.cache.v3.keyNotFoundDesc := by
  iintro Hri
  icases Hri with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #H, -, -⟩
  iapply (callErr_of_etcdErrorVar method addr Ψe err _ _ (by unfold handlerDescs; simp))
  unfold go_etcd_io.etcd.cache.v3.keyNotFoundDesc
  iexact H

omit package_sem in
/-- **`err == rpctypes.ErrDuplicateKey`** after a KV call (`callErr_of_etcdErrorVar`): `Ψe dupKeyDesc`. -/
theorem callErr_dupKey [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.TypeAssumptions]
    (method : GoString) (addr : List GoString) (Ψe : GoString → IProp GF) (err : GoInterface) :
    go_etcd_io.etcd.cache.v3.rpctypesInit (GF := GF) ⊢
      (globalAddr go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrDuplicateKey ↦□ err : IProp GF) -∗
      ⌜kvMethod method⌝ -∗ noRefusalFor method addr -∗
      (ifcErrOut method addr Ψe err ∨ go_etcd_io.etcd.cache.v3.ctxErrIs err) -∗
      Ψe go_etcd_io.etcd.cache.v3.dupKeyDesc := by
  iintro Hri
  icases Hri with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #H, -⟩
  iapply (callErr_of_etcdErrorVar method addr Ψe err _ _ (by unfold handlerDescs; simp))
  unfold go_etcd_io.etcd.cache.v3.dupKeyDesc
  iexact H

omit package_sem in
/-- **`err == rpctypes.ErrTooManyOps`** after a KV call (`callErr_of_etcdErrorVar`): `Ψe tooManyOpsDesc`. -/
theorem callErr_tooManyOps [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.TypeAssumptions]
    (method : GoString) (addr : List GoString) (Ψe : GoString → IProp GF) (err : GoInterface) :
    go_etcd_io.etcd.cache.v3.rpctypesInit (GF := GF) ⊢
      (globalAddr go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrTooManyOps ↦□ err : IProp GF) -∗
      ⌜kvMethod method⌝ -∗ noRefusalFor method addr -∗
      (ifcErrOut method addr Ψe err ∨ go_etcd_io.etcd.cache.v3.ctxErrIs err) -∗
      Ψe go_etcd_io.etcd.cache.v3.tooManyOpsDesc := by
  iintro Hri
  icases Hri with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #H, -⟩
  iapply (callErr_of_etcdErrorVar method addr Ψe err _ _ (by unfold handlerDescs; simp))
  unfold go_etcd_io.etcd.cache.v3.tooManyOpsDesc
  iexact H

/-! ### A refusal at the view's callers (kvscw, #84)

`kv.Put.spec`'s and `txn.Commit.spec`'s refusal outcome is `∃ d, descIs err d ∗ R d` (the error's
description, with what it tells); a caller that tests `err == rpctypes.X` gets `R` at `X`'s
description. -/

omit package_sem in
/-- **An error equal to an `rpctypes` variable `X` of description `D`**, out of a refusal outcome
`∃ d, descIs err d ∗ R d`: `R D`. -/
theorem refusalOut_of_etcdErrorVar [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.TypeAssumptions]
    (X D : GoString) (err : GoInterface) (R : GoString → IProp GF) :
    (∃ x : go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError,
      globalAddr X ↦□ interface.mkOk go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty #x ∗
      ⌜x.desc' = D⌝ : IProp GF) ⊢
      (globalAddr X ↦□ err : IProp GF) -∗
      (∃ d : GoString, go_etcd_io.etcd.cache.v3.descIs err d ∗ R d) -∗ R D := by
  iintro #Hv #He ⟨%d, #Hd, H⟩
  ihave %h := go_etcd_io.etcd.cache.v3.descIs_of_etcdErrorVar X D d err $$ Hv He Hd
  subst h
  iexact H

omit package_sem in
/-- **`err == rpctypes.ErrKeyNotFound`**, out of a refusal outcome: `R keyNotFoundDesc`. -/
theorem refusalOut_keyNotFound [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.TypeAssumptions]
    (err : GoInterface) (R : GoString → IProp GF) :
    go_etcd_io.etcd.cache.v3.rpctypesInit (GF := GF) ⊢
      (globalAddr go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrKeyNotFound ↦□ err : IProp GF) -∗
      (∃ d : GoString, go_etcd_io.etcd.cache.v3.descIs err d ∗ R d) -∗
      R go_etcd_io.etcd.cache.v3.keyNotFoundDesc := by
  iintro Hri
  icases Hri with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #H, -, -⟩
  iapply (refusalOut_of_etcdErrorVar _ _ err R)
  unfold go_etcd_io.etcd.cache.v3.keyNotFoundDesc
  iexact H

omit package_sem in
/-- **`err == rpctypes.ErrDuplicateKey`**, out of a refusal outcome: `R dupKeyDesc`. -/
theorem refusalOut_dupKey [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.TypeAssumptions]
    (err : GoInterface) (R : GoString → IProp GF) :
    go_etcd_io.etcd.cache.v3.rpctypesInit (GF := GF) ⊢
      (globalAddr go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrDuplicateKey ↦□ err : IProp GF) -∗
      (∃ d : GoString, go_etcd_io.etcd.cache.v3.descIs err d ∗ R d) -∗
      R go_etcd_io.etcd.cache.v3.dupKeyDesc := by
  iintro Hri
  icases Hri with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #H, -⟩
  iapply (refusalOut_of_etcdErrorVar _ _ err R)
  unfold go_etcd_io.etcd.cache.v3.dupKeyDesc
  iexact H

omit package_sem in
/-- **`err == rpctypes.ErrTooManyOps`**, out of a refusal outcome: `R tooManyOpsDesc`. -/
theorem refusalOut_tooManyOps [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.TypeAssumptions]
    (err : GoInterface) (R : GoString → IProp GF) :
    go_etcd_io.etcd.cache.v3.rpctypesInit (GF := GF) ⊢
      (globalAddr go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrTooManyOps ↦□ err : IProp GF) -∗
      (∃ d : GoString, go_etcd_io.etcd.cache.v3.descIs err d ∗ R d) -∗
      R go_etcd_io.etcd.cache.v3.tooManyOpsDesc := by
  iintro Hri
  icases Hri with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #H, -⟩
  iapply (refusalOut_of_etcdErrorVar _ _ err R)
  unfold go_etcd_io.etcd.cache.v3.tooManyOpsDesc
  iexact H

/-- **A context error's description is no handler's** (`ctxErrIs`, a client error). -/
theorem ctxErrIs_descOut (err : GoInterface) (hc : clientErr err) :
    go_etcd_io.etcd.cache.v3.ctxErrIs (GF := GF) err ⊢
      ∃ m : GoString, go_etcd_io.etcd.cache.v3.descIs err m ∗ ⌜m ∉ handlerDescs⌝ := by
  iintro #Hc
  iunfold go_etcd_io.etcd.cache.v3.ctxErrIs at Hc
  icases Hc with ⟨%e, %m, %H, #Hm⟩
  obtain ⟨he, hm, hs⟩ := H
  subst he
  iexists m
  isplitl []
  · iapply (ctxErr_descIs e m hc hs) $$ Hm
  ipureintro; exact ctxErrMsg_not_handler hm

end spec

end EtcdGrove
end Perennial

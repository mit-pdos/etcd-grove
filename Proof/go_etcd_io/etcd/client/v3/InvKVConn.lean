/-
**The client meets the server** (unit C1, 2026-10-14): the vocabulary of the client's KV path
over gRPC (`client/v3/kv.go`, `retry.go`, the generated stub `api/etcdserverpb/rpc_grpc.pb.go`)
and of its trust boundary, grpc's `ClientConn.Invoke` (`Spec/google_golang_org/grpc/
ClientConn__Invoke.lean`, generic since 2026-10-14). Lean-first (no Rocq counterpart); the design
is in `notes/decisions.md`, "The client meets the server (unit C1)" and "A generic gRPC
specification".

**The connection** (`isEtcdConn conn addr`, unit P3a; it was grpc's opaque `isGrpcConn conn
addr`): the client's connection `conn` reaches the gRPC server at `addr` (grpc's `grpcConn`,
`google_golang_org/grpc/InvGrpc.lean`), whose methods are registered with their specs
(`isGrpcRpcs addr name Spec`), with one unary interceptor that meets the retry interceptor's
contract (`etcdInterceptorOk`: what `Client.unaryClientInterceptor` returns,
`Client__unaryClientInterceptor.lean`) and no default call options: what `clientv3.New`'s
`dialSetupOpts` dials with, given no `Config.DialOptions` that add interceptors or call options
(an assumption about the unverified constructor and its configuration). The client's
calls are specified for any spec of the KV service's `Put` and `Range` (predicate transformers
over the messages' models, `GrpcSpec pbPutRequest pbPutResponse`, ...), and for any caller's
postcondition `Φ`; etcd's server's specs and handler proofs are in `client/v3/Results.lean`.

**Messages** (`ProtoMsg` instances: `pbPutRequest`, `pbRangeRequest`, `pbPutResponse`,
`pbRangeResponse`; `pbDeleteRangeRequest`, `pbDeleteRangeResponse` for the server's side): a request's model is the server's model of it (`putReqOp`, `rangeReqOp`:
`OpFull`), the sender's message the owned struct with its slices' contents, the decoded copy the
server's own predicate (`txn.putRequestIs`, `txn.rangeRequestIs`); a response's model is every
field the wire carries (`PutRespM`, `RangeRespM`: its header (`hdrFull`, the five fields), a put's
previous key-value (`txn.kvIs`, the six fields), a range's key-values (`txn.kvsIs`), `More`,
`Count`; a slice's contents, not whether it is `nil`): the sender's frozen (the instance's `roC`, `xSend`:
`putRespSend`, `rangeRespSend`, `delRespSend`, `compactRespSend`, `txnRespSend`; #81 S6R, 2026-12-05), the
receiver's choice of the ordinary decoded view or a fancy update to the same frozen
send predicate (#102, 2026-12-23). Compact returns a frozen view directly. The choice
is additive so that a mutable key field cannot coexist with a frozen alias.

**Call options** (`callOptOk`, `callOptsOk`): what the client passes in a call's `opts`: grpc's own
option values that hold only scalars (`StaticMethodCallOption`, `FailFastCallOption`,
`MaxSendMsgSizeCallOption`, `MaxRecvMsgSizeCallOption`: the stub's and `client.go`'s
`defaultCallOpts`), or a `retryOption` whose closure writes only the interceptor's own `options`'
`retryPolicy` (`retryApplyOk`: `withRepeatablePolicy`'s). None writes the caller's memory, which
`Invoke`'s frame needs (grpc's `Header`/`Trailer`/`Peer` options would).

**Context errors** (`ctxErrClient ci cd`): the context's `Err()` returns client errors
(`clientErr`, nil included), and keeps returning one once it has: Go's documented contract of
`Context.Err` (nil, then `Canceled` or `DeadlineExceeded` for good) and the method sets of those
errors (leaf errors, not `EtcdError`s), which the model does not have; a premise of
`ContextError` (whose result `kv.Put` passes to `errors.As` on a second `ContextError`).

**The objects**: `kvStubAt kc conn` (the generated `*kVClient` on `conn`), `retryKVAt rkv conn`
(a `*retryKVClient` over one), `kvObjAt api addr` (a `*kv` over one, with its call options),
`clientKVAt cl addr` (what `NewKV` reads of a `*Client`: its connection and call options, fixed
since `clientv3.New`, an assumption about the unverified constructor). The call options' slice is
full (`len = cap`, as `client.go` builds it): `retryKVClient.Range` appends to it, which, with
spare capacity, would write the slice's shared backing array from concurrent calls.

**The wire models** (`putWireOf o`, `rangeWireOf o`): the server's model of the request
`kv.Do` sends for the `Op` `o` (`txn.putOpOf`, `txn.rangeOpOf` of its fields; a range end is what
the wire carries, its contents: the server reads an empty one as `nil`, as the absent field it is).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LogResp
public import Proof.go_etcd_io.etcd.cache.v3.InvEtcdTxnOwn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.Requests
public import Proof.go_etcd_io.etcd.client.v3.TxnReqModelBase
public import Proof.go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdErrorVar
public import Proof.go_etcd_io.etcd.client.v3.ClientErr
public import Perennial.Proof.context
public import Proof.google_golang_org.grpc.InvGrpc
public import Proof.google_golang_org.grpc.InvDial
public import Proof.google_golang_org.grpc.InvGrpcStreamer
public import Proof.google_golang_org.grpc.metadata.Outgoing
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbCompactionResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnResponse

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3
open go_etcd_io.etcd.cache.v3 (statusErrOk statusErrOk_nil errCellOk errCellOk_nil)

/-! ## Messages -/

section model
variable [GooseExts]

/-- A `*pb.PutResponse` as the wire carries it: its header, its previous key-value. -/
structure PutRespM where
  hdr : HdrM
  prev : Option EtcdKv

/-- A `*pb.RangeResponse` as the wire carries it. -/
structure RangeRespM where
  hdr : HdrM
  kvs : List EtcdKv
  more : Bool
  count : w64

/-- A `*pb.DeleteRangeResponse` as the wire carries it: its header, `Deleted`, `PrevKvs`. -/
structure DelRespM where
  hdr : HdrM
  deleted : w64
  prevs : List EtcdKv

/-- **A `*pb.ResponseOp` as the wire carries it** (a transaction's operation's response, nested
transactions included; unit V2): its oneof's kind and the inner response's fields, the inner
header by its revision only (the server sets nothing else there: `txn.responseOpIs`). -/
inductive OpRespM where
  | range (rev : w64) (kvs : List EtcdKv) (more : Bool) (count : w64)
  | put (rev : w64) (prev : Option EtcdKv)
  | delete (rev : w64) (deleted : w64) (prevKvs : List EtcdKv)
  | txn (rev : w64) (succeeded : Bool) (resps : List OpRespM)

/-- A `*pb.TxnResponse` as the wire carries it: its header, `Succeeded`, its `Responses`. -/
structure TxnRespM where
  hdr : HdrM
  succeeded : Bool
  resps : List OpRespM

/-- **The server's model of the delete request `req`** (whose `Key` holds `k`, `RangeEnd` `e`):
the copy the gRPC server decodes (`txn.deleteRangeRequestIs`) denotes it, its range end the
contents `e` (as `rangeReqOp`'s). -/
def deleteReqOp (req : etcdserverpb.DeleteRangeRequest) (k e : GoString) : OpFull :=
  txn.deleteOpOf k e req.PrevKv'

/-- **The server's model of the put request `kv.Do` sends for the `Op` `o`** (`txn.putOpOf` of
the request's fields). -/
def putWireOf (o : OpFull) : OpFull :=
  txn.putOpOf o.key o.val o.leaseID o.base.prevKV o.ignoreValue o.ignoreLease

/-- The `int32` enumeration value of the sort order a range request carries for the `Op` `o`
(`pb.RangeRequest_SortOrder(op.sort.Order)`, the low 32 bits; `0` without a sort option). -/
def sortOrderWire (o : OpFull) : w32 := if o.base.sortSet then W32 (sint.Z o.sortOrder) else W32 0

/-- The sort target's (as `sortOrderWire`). -/
def sortTargetWire (o : OpFull) : w32 := if o.base.sortSet then W32 (sint.Z o.sortTarget) else W32 0

/-- **The server's model of the range request `kv.Do` sends for the `Op` `o`** (`txn.rangeOpOf`
of the request's fields; the sort's order and target `0` without a sort option, their `int32`
values with one: the vertical slice's unit V2). -/
def rangeWireOf (o : OpFull) : OpFull :=
  txn.rangeOpOf o.key o.base.rangeEnd o.base.rev o.base.limit (sortOrderWire o) (sortTargetWire o)
    o.base.serializable o.keysOnly o.base.countOnly o.base.minModRev o.base.maxModRev
    o.base.minCreateRev o.base.maxCreateRev

/-- **The server's model of the delete request `kv.Do` sends for the `Op` `o`**
(`txn.deleteOpOf` of the request's fields: the key, the range end's contents, `PrevKv`; unit
V2). -/
def deleteWireOf (o : OpFull) : OpFull := txn.deleteOpOf o.key o.base.rangeEnd o.base.prevKV

/-- **`IsSortOptionValid`**: no sort option, or the order's and target's `int32` values are
among `RangeRequest_SortOrder_name`'s (`0` to `2`) and `RangeRequest_SortTarget_name`'s (`0` to
`4`) keys. -/
def sortValid (o : OpFull) : Bool :=
  or (not o.base.sortSet)
    (and (decide (0 ≤ sint.Z (sortOrderWire o) ∧ sint.Z (sortOrderWire o) ≤ 2))
      (decide (0 ≤ sint.Z (sortTargetWire o) ∧ sint.Z (sortTargetWire o) ≤ 4)))

/-- **The server's model of a transaction operation the client sends** (unit V2): a get's and a
delete's request as the wire carries them (`rangeWireOf`, `deleteWireOf`), a put as it is
(`txnOpOf`'s puts are the server's `putTxnOp`), a nested transaction's operations likewise. -/
def opWire : TxnOp → TxnOp
  | .get o => .get (rangeWireOf o)
  | .delete o => .delete (deleteWireOf o)
  | .txn cs ts es => .txn cs (ts.attach.map fun ⟨t, _⟩ => opWire t) (es.attach.map fun ⟨t, _⟩ => opWire t)
  | op => op

/-- **The server's model of a transaction the client sends** (unit V2): its comparisons (their
range ends' contents, as the wire carries them: the server reads an absent one as `[]`), its
operations' wire models (`opWire`). -/
def txnWireOf (t : TxnModel) : TxnModel :=
  { cmps := t.cmps, thenOps := t.thenOps.map opWire, elseOps := t.elseOps.map opWire }

/-- **The server's model of the put request `req`** (whose `Key` holds `k`, `Value` `v`): the copy
the gRPC server decodes (`txn.putRequestIs`) denotes it. -/
def putReqOp (req : etcdserverpb.PutRequest) (k v : GoString) : OpFull :=
  txn.putOpOf k v req.Lease' req.PrevKv' req.IgnoreValue' req.IgnoreLease'

/-- **The server's model of the range request `req`** (whose `Key` holds `k`, `RangeEnd` `e`):
the copy the gRPC server decodes (`txn.rangeRequestIs`) denotes it, its range end the contents
`e` (an empty `RangeEnd` is not on the wire: the server's copy has `nil`, which
`txn.rangeEndOf` reads as `[]`). -/
def rangeReqOp (req : etcdserverpb.RangeRequest) (k e : GoString) : OpFull :=
  txn.rangeOpOf k e req.Revision' req.Limit' req.SortOrder' req.SortTarget' req.Serializable'
    req.KeysOnly' req.CountOnly' req.MinModRevision' req.MaxModRevision' req.MinCreateRevision'
    req.MaxCreateRevision'

/-- **The wire model of a plain operation `o`** (`Op.toRequestOp`'s request, as the server reads
it; unit V2): a get's (`rangeWireOf`), a put's (`putTxnOp` of `putWireOf`), a delete's
(`deleteWireOf`). -/
def leafWire (o : OpFull) : TxnOp :=
  if o.t = W64 1 then .get (rangeWireOf o)
  else if o.t = W64 2 then txn.putTxnOp (putWireOf o)
  else .delete (deleteWireOf o)

/-- A plain operation's wire model is the wire model (`opWire`) of its transaction operation
(`txnOpOf`). -/
theorem leafWire_txnOpOf (o : OpFull) (op : TxnOp) (h : txnOpOf o = some op) :
    leafWire o = opWire op := by
  unfold txnOpOf at h
  unfold leafWire
  by_cases h1 : o.t = W64 1
  · rw [if_pos h1] at h ⊢
    by_cases hr : o.base.rev = W64 0
    · rw [if_pos hr, Option.some.injEq] at h; subst h; simp [opWire]
    · rw [if_neg hr] at h; cases h
  · rw [if_neg h1] at h ⊢
    by_cases h2 : o.t = W64 2
    · rw [if_pos h2] at h ⊢
      simp only [txn.putTxnOp, putWireOf, txn.putOpOf, op_simps]
      by_cases hv : o.ignoreValue = true <;> by_cases hl : o.ignoreLease = true <;>
        (try simp only [Bool.not_eq_true] at hv) <;> (try simp only [Bool.not_eq_true] at hl) <;>
        simp only [hv, hl, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, true_and, false_and,
          and_false, and_true, Option.some.injEq] at h ⊢
      · by_cases hz : o.val = [] ∧ o.leaseID = W64 0
        · simp [hz] at h; subst h; simp [opWire]
        · simp only [hz, ↓reduceIte] at h; cases h
      · by_cases hz : o.val = []
        · simp [hz] at h; subst h; simp [opWire]
        · simp only [hz, ↓reduceIte] at h; cases h
      · by_cases hz : o.leaseID = W64 0
        · simp [hz] at h; subst h; simp [opWire]
        · simp only [hz, ↓reduceIte] at h; cases h
      · subst h; simp [opWire]
    · rw [if_neg h2] at h ⊢
      by_cases h3 : o.t = W64 3
      · rw [if_pos h3, Option.some.injEq] at h; subst h; simp [opWire]
      · rw [if_neg h3] at h; cases h

/-- `opWire` of a nested transaction, its branches by `List.map` (`opWire` is written with
`attach`; `notes/txn-nested.md`, L14). -/
theorem opWire_txn (cs : List CmpModel) (ts es : List TxnOp) :
    opWire (.txn cs ts es) = .txn cs (ts.map opWire) (es.map opWire) := by
  rw [opWire]
  simp only [TxnOp.txn.injEq, true_and]
  exact ⟨List.attach_map_val, List.attach_map_val⟩

/-! ### Operation trees on the wire (`notes/txn-nested.md`, N1) -/

mutual
/-- **The wire model of an operation tree** (`Op.toRequestOp`'s request, as the server reads it): a
leaf's `leafWire`, a nested transaction's comparisons and its branches' wire models. -/
def OpT.wire : OpT → TxnOp
  | .leaf o => leafWire o
  | .txn _ cs ts es => .txn cs (OpT.wireL ts) (OpT.wireL es)

/-- The wire models of a list of trees, in order. -/
def OpT.wireL : List OpT → List TxnOp
  | [] => []
  | t :: ts => t.wire :: OpT.wireL ts
end

mutual
/-- **`op.isWrite()` of an operation tree**: a leaf not a range; a nested transaction with a
writing operation in either branch. -/
def OpT.isWrite : OpT → Bool
  | .leaf o => decide (o.t ≠ W64 1)
  | .txn _ _ ts es => OpT.isWriteL ts || OpT.isWriteL es

/-- Whether some tree of the list writes. -/
def OpT.isWriteL : List OpT → Bool
  | [] => false
  | t :: ts => t.isWrite || OpT.isWriteL ts
end

-- `OpT.wire_txnOp`, `OpT.wireL_txnOps` (mutually recursive)
mutual
theorem OpT.wire_txnOp' : ∀ (t : OpT) (op : TxnOp), OpT.txnOp t = some op →
    OpT.wire t = opWire op
  | .leaf o, op, h => by
    simp only [OpT.txnOp] at h
    simp only [OpT.wire]
    exact leafWire_txnOpOf o op h
  | .txn _ cs ts es, op, h => by
    simp only [OpT.txnOp] at h
    cases ha : OpT.txnOps ts <;> cases hb : OpT.txnOps es <;> simp only [ha, hb] at h <;>
      try cases h
    rename_i a b
    rw [OpT.wire, opWire_txn, OpT.wireL_txnOps' ts a ha, OpT.wireL_txnOps' es b hb]

theorem OpT.wireL_txnOps' : ∀ (ts : List OpT) (ops : List TxnOp), OpT.txnOps ts = some ops →
    OpT.wireL ts = ops.map opWire
  | [], ops, h => by
    simp only [OpT.txnOps, Option.some.injEq] at h; subst h; rfl
  | t :: ts, ops, h => by
    simp only [OpT.txnOps] at h
    cases ha : t.txnOp <;> cases hb : OpT.txnOps ts <;> simp only [ha, hb] at h <;> try cases h
    rename_i a b
    simp only [OpT.wireL, List.map_cons, OpT.wire_txnOp' t a ha, OpT.wireL_txnOps' ts b hb]
end

/-- `OpT.isWriteL` is `List.any`. -/
theorem OpT.isWriteL_any : ∀ ts : List OpT, OpT.isWriteL ts = ts.any OpT.isWrite
  | [] => rfl
  | t :: ts => by simp [OpT.isWriteL, OpT.isWriteL_any ts]

/-- `OpT.wireL` is `List.map`. -/
theorem OpT.wireL_map : ∀ ts : List OpT, OpT.wireL ts = ts.map OpT.wire
  | [] => rfl
  | t :: ts => by simp [OpT.wireL, OpT.wireL_map ts]

/-- A leaf of a tree of the list is a leaf of the list. -/
theorem mem_leavesL {t : OpT} {o : OpFull} : ∀ {ts : List OpT}, t ∈ ts → o ∈ t.leaves →
    o ∈ OpT.leavesL ts
  | _ :: _, .head _, h => by simp [OpT.leavesL, h]
  | _ :: ts, .tail _ hm, h => by simp [OpT.leavesL, mem_leavesL hm h]

/-- **A tree's transaction operation's wire model is its wire model** (L5). -/
theorem OpT.wire_txnOp (t : OpT) (op : TxnOp) (h : OpT.txnOp t = some op) :
    OpT.wire t = opWire op := by
  exact OpT.wire_txnOp' t op h

/-- The lists' version of `OpT.wire_txnOp`. -/
theorem OpT.wireL_txnOps (ts : List OpT) (ops : List TxnOp) (h : OpT.txnOps ts = some ops) :
    OpT.wireL ts = ops.map opWire := by
  exact OpT.wireL_txnOps' ts ops h

/-- The builder's puts ignoring the value carry none (`txnOpOf`: etcd rejects such a put with a
value; 2026-10-30, `reqOpAt`'s put case). -/
theorem txnOpOf_put_val {o : OpFull} {op : TxnOp} (h : txnOpOf o = some op) :
    o.t = W64 2 → o.ignoreValue = true → o.val = [] := by
  intro h2 hv
  unfold txnOpOf at h
  have h1 : o.t ≠ W64 1 := by rw [h2]; decide
  rw [if_neg h1, if_pos h2] at h
  by_cases hz : o.val = []
  · exact hz
  · simp [hv, hz] at h

/-- The kind of a builder operation with a transaction operation (`txnOpOf`). -/
theorem txnOpOf_t123 {o : OpFull} {op : TxnOp} (h : txnOpOf o = some op) :
    o.t = W64 1 ∨ o.t = W64 2 ∨ o.t = W64 3 := by
  unfold txnOpOf at h
  by_cases h1 : o.t = W64 1
  · exact Or.inl h1
  · by_cases h2 : o.t = W64 2
    · exact Or.inr (Or.inl h2)
    · by_cases h3 : o.t = W64 3
      · exact Or.inr (Or.inr h3)
      · rw [if_neg h1, if_neg h2, if_neg h3] at h; cases h

-- `OpT.txnOp_leaves` and its lists' version (mutually recursive)
mutual
theorem OpT.txnOp_leaves' : ∀ (t : OpT) (op : TxnOp), OpT.txnOp t = some op →
    ∀ o ∈ t.leaves, (o.t = W64 1 ∨ o.t = W64 2 ∨ o.t = W64 3) ∧
      (o.t = W64 2 → o.ignoreValue = true → o.val = [])
  | .leaf o, op, h, x, hx => by
    simp only [OpT.leaves, List.mem_singleton] at hx
    subst hx
    simp only [OpT.txnOp] at h
    exact ⟨txnOpOf_t123 h, txnOpOf_put_val h⟩
  | .txn _ cs ts es, op, h, x, hx => by
    simp only [OpT.txnOp] at h
    cases ha : OpT.txnOps ts <;> cases hb : OpT.txnOps es <;> simp only [ha, hb] at h <;>
      try cases h
    simp only [OpT.leaves, List.mem_append] at hx
    rcases hx with hx | hx
    · exact OpT.txnOps_leaves' ts _ ha x hx
    · exact OpT.txnOps_leaves' es _ hb x hx

theorem OpT.txnOps_leaves' : ∀ (ts : List OpT) (ops : List TxnOp), OpT.txnOps ts = some ops →
    ∀ o ∈ OpT.leavesL ts, (o.t = W64 1 ∨ o.t = W64 2 ∨ o.t = W64 3) ∧
      (o.t = W64 2 → o.ignoreValue = true → o.val = [])
  | [], _, _, x, hx => by simp [OpT.leavesL] at hx
  | t :: ts, ops, h, x, hx => by
    simp only [OpT.txnOps] at h
    cases ha : t.txnOp <;> cases hb : OpT.txnOps ts <;> simp only [ha, hb] at h <;> try cases h
    simp only [OpT.leavesL, List.mem_append] at hx
    rcases hx with hx | hx
    · exact OpT.txnOp_leaves' t _ ha x hx
    · exact OpT.txnOps_leaves' ts _ hb x hx
end

/-- **A tree with a transaction operation has gets, puts and deletes as leaves** (L5: `Then`'s
premise gives `Op.toRequestOp`'s). -/
theorem OpT.txnOp_leaves (t : OpT) (op : TxnOp) (h : OpT.txnOp t = some op) :
    ∀ o ∈ t.leaves, (o.t = W64 1 ∨ o.t = W64 2 ∨ o.t = W64 3) ∧
      (o.t = W64 2 → o.ignoreValue = true → o.val = []) := by
  exact OpT.txnOp_leaves' t op h
/-! ## The encoded size of the client's requests (2026-10-30)

The bounds the request instances' `wireLen` are (`ProtoMsg.wireLen`: grpc marshals before it checks
a size, `grpcInvokerOk`), and the predicates the client's API asks of its callers
(`notes/decisions.md`, "The encoded-size bound at grpc's send side"). -/

theorem opSizeOk.wire_lt {o : OpFull} (h : opSizeOk o) : opWireLen o < grpcMsgMax := by
  unfold opSizeOk at h; unfold opWireLen wireSlack grpcMsgMax; omega

theorem txnSizeOk.wire_lt {t : TxnModel} (h : txnSizeOk t) : txnWireLen t < grpcMsgMax := by
  unfold txnSizeOk at h; unfold grpcMsgMax; omega

/-- A put's wire model keeps the key and the value, and has no range end. -/
theorem opSizeOk_putWireOf {o : OpFull} (h : opSizeOk o) : opSizeOk (putWireOf o) := by
  unfold opSizeOk at h ⊢
  simp only [putWireOf, txn.putOpOf, OpModel.zero, List.length_nil]
  omega

/-- A get's wire model keeps the key and the range end, and has no value. -/
theorem opSizeOk_rangeWireOf {o : OpFull} (h : opSizeOk o) : opSizeOk (rangeWireOf o) := by
  unfold opSizeOk at h ⊢
  simp only [rangeWireOf, txn.rangeOpOf, OpFull.newOp, List.length_nil]
  omega

/-- A delete's wire model keeps the key and the range end, and has no value. -/
theorem opSizeOk_deleteWireOf {o : OpFull} (h : opSizeOk o) : opSizeOk (deleteWireOf o) := by
  unfold opSizeOk at h ⊢
  simp only [deleteWireOf, txn.deleteOpOf, OpFull.newOp, List.length_nil]
  omega

/-- The wire model of an operation drops a get's and a delete's value: its bound does not grow. -/
theorem TxnOp.wireLen_opWire : ∀ op : TxnOp, (opWire op).wireLen ≤ op.wireLen
  | .get o => by
    simp only [opWire, TxnOp.wireLen, opWireLen, rangeWireOf, txn.rangeOpOf, OpFull.newOp,
      List.length_nil]
    omega
  | .delete o => by
    simp only [opWire, TxnOp.wireLen, opWireLen, deleteWireOf, txn.deleteOpOf, OpFull.newOp,
      List.length_nil]
    omega
  | .put _ _ _ => by simp only [opWire, Nat.le_refl]
  | .putKeep _ _ => by simp only [opWire, Nat.le_refl]
  | .putIgnVal _ _ => by simp only [opWire, Nat.le_refl]
  | .txn cs ts es => by
    have e : ∀ l : List TxnOp,
        (l.attach.map fun x => match x with | ⟨t, _⟩ => opWire t) = l.map opWire := by
      intro l; simp
    have hs : ∀ (l : List TxnOp), (∀ t ∈ l, (opWire t).wireLen ≤ t.wireLen) →
        ((l.map opWire).map TxnOp.wireLen).sum ≤ (l.map TxnOp.wireLen).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons]
        have ha := hl a (List.mem_cons_self ..)
        have ih' := ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
        omega
    have h1 := hs ts (fun t ht => TxnOp.wireLen_opWire t)
    have h2 := hs es (fun t ht => TxnOp.wireLen_opWire t)
    simp only [opWire, TxnOp.wireLen_txn, e]
    omega

/-- The put request `kv.Do` sends for an `Op` whose payload fits (its key and value): below
`grpcMsgMax`. -/
theorem opSizeOk.put_lt {o : OpFull} (h : opSizeOk o) (req : etcdserverpb.PutRequest) :
    opWireLen (putReqOp req o.key o.val) < grpcMsgMax := by
  unfold opSizeOk at h
  simp only [opWireLen, putReqOp, txn.putOpOf, OpModel.zero, List.length_nil]
  unfold wireSlack grpcMsgMax; omega

/-- The range request `kv.Do` sends (its key and range end): below `grpcMsgMax`. -/
theorem opSizeOk.range_lt {o : OpFull} (h : opSizeOk o) (req : etcdserverpb.RangeRequest) :
    opWireLen (rangeReqOp req o.key o.base.rangeEnd) < grpcMsgMax := by
  unfold opSizeOk at h
  simp only [opWireLen, rangeReqOp, txn.rangeOpOf, OpFull.newOp, List.length_nil]
  unfold wireSlack grpcMsgMax; omega

/-- The delete request `kv.Do` sends (its key and range end): below `grpcMsgMax`. -/
theorem opSizeOk.delete_lt {o : OpFull} (h : opSizeOk o) (req : etcdserverpb.DeleteRangeRequest) :
    opWireLen (deleteReqOp req o.key o.base.rangeEnd) < grpcMsgMax := by
  unfold opSizeOk at h
  simp only [opWireLen, deleteReqOp, txn.deleteOpOf, OpFull.newOp, List.length_nil]
  unfold wireSlack grpcMsgMax; omega

/-- One string's request (the fixed part besides), below `grpcMsgMax`. -/
theorem strsSizeOk.lt_1 {a : GoString} (h : strsSizeOk [a]) : a.length + wireSlack < grpcMsgMax := by
  unfold strsSizeOk at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  unfold wireSlack grpcMsgMax; omega

/-- Two strings' request, below `grpcMsgMax`. -/
theorem strsSizeOk.lt_2 {a b : GoString} (h : strsSizeOk [a, b]) :
    a.length + b.length + wireSlack < grpcMsgMax := by
  unfold strsSizeOk at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  unfold wireSlack grpcMsgMax; omega

/-- Three strings' request, below `grpcMsgMax`. -/
theorem strsSizeOk.lt_3 {a b c : GoString} (h : strsSizeOk [a, b, c]) :
    a.length + b.length + c.length + wireSlack < grpcMsgMax := by
  unfold strsSizeOk at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  unfold wireSlack grpcMsgMax; omega

/-- The transaction's wire model (`txnWireOf`) keeps its bound. -/
theorem txnSizeOk_wireOf {t : TxnModel} (h : txnSizeOk t) : txnSizeOk (txnWireOf t) := by
  unfold txnSizeOk txnWireLen at h ⊢
  have hs : ∀ (l : List TxnOp), ((l.map opWire).map TxnOp.wireLen).sum ≤ (l.map TxnOp.wireLen).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      have := TxnOp.wireLen_opWire a
      omega
  have h1 := hs t.thenOps
  have h2 := hs t.elseOps
  simp only [txnWireOf]
  omega

/-! ### The message models are countable (phase 7, SW1, 2026-11-24: `ProtoMsg.cnt`, a call's queues
are ghost lists of models). Named `*.msgCountable`: some of the types have instances in leaf files
(`leasing/InvLeaseCache.lean`, `mvcc/WatchModel.lean`) this file does not import. -/

instance HdrM.msgCountable : Pos.Countable HdrM :=
  .ofInjective (fun h => Pos.Countable.encode (h.clusterId, h.memberId, h.revision, h.raftTerm,
      h.leaderId))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance EtcdKv.msgCountable : Pos.Countable EtcdKv :=
  .ofInjective (fun v => Pos.Countable.encode (v.key, v.createRev, v.modRev, v.version, v.value,
      v.lease))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance PutRespM.msgCountable : Pos.Countable PutRespM :=
  .ofInjective (fun r => Pos.Countable.encode (r.hdr, r.prev))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance RangeRespM.msgCountable : Pos.Countable RangeRespM :=
  .ofInjective (fun r => Pos.Countable.encode (r.hdr, r.kvs, r.more, r.count))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance DelRespM.msgCountable : Pos.Countable DelRespM :=
  .ofInjective (fun r => Pos.Countable.encode (r.hdr, r.deleted, r.prevs))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

mutual
/-- `OpRespM` as a generic tree (for its countability). -/
def OpRespM.toTreeM : OpRespM → GenTree
  | .range rev kvs more count => .node 0 [.of rev, .of kvs, .of more, .of count]
  | .put rev prev => .node 1 [.of rev, .of prev]
  | .delete rev deleted prevKvs => .node 2 [.of rev, .of deleted, .of prevKvs]
  | .txn rev succeeded resps => .node 3 [.of rev, .of succeeded, opRespsToTreeM resps]
/-- A list of `OpRespM`s as a generic tree. -/
def opRespsToTreeM : List OpRespM → GenTree
  | [] => .node 0 []
  | r :: rs => .node 1 [r.toTreeM, opRespsToTreeM rs]
end

mutual
theorem OpRespM.toTreeM_inj : ∀ {a b : OpRespM}, a.toTreeM = b.toTreeM → a = b
  | .range .., b, h => by
    cases b <;> simp_all [OpRespM.toTreeM, GenTree.of, Pos.encode_eq_iff]
  | .put .., b, h => by
    cases b <;> simp_all [OpRespM.toTreeM, GenTree.of, Pos.encode_eq_iff]
  | .delete .., b, h => by
    cases b <;> simp_all [OpRespM.toTreeM, GenTree.of, Pos.encode_eq_iff]
  | .txn rev succeeded resps, b, h => by
    cases b with
    | txn rev' succeeded' resps' =>
      simp only [OpRespM.toTreeM, GenTree.of, GenTree.node.injEq, List.cons.injEq,
        GenTree.leaf.injEq, Pos.encode_eq_iff, and_true, true_and] at h
      obtain ⟨rfl, rfl, h⟩ := h
      rw [opRespsToTreeM_inj h]
    | _ => simp [OpRespM.toTreeM] at h
termination_by structural a _ _ => a
theorem opRespsToTreeM_inj : ∀ {a b : List OpRespM}, opRespsToTreeM a = opRespsToTreeM b → a = b
  | [], b, h => by cases b <;> simp_all [opRespsToTreeM]
  | r :: rs, b, h => by
    cases b with
    | nil => simp [opRespsToTreeM] at h
    | cons r' rs' =>
      simp only [opRespsToTreeM, GenTree.node.injEq, List.cons.injEq, and_true, true_and] at h
      rw [OpRespM.toTreeM_inj h.1, opRespsToTreeM_inj h.2]
termination_by structural a _ _ => a
end

instance OpRespM.msgCountable : Pos.Countable OpRespM :=
  countableOfTree OpRespM.toTreeM OpRespM.toTreeM_inj

instance TxnRespM.msgCountable : Pos.Countable TxnRespM :=
  .ofInjective (fun r => Pos.Countable.encode (r.hdr, r.succeeded, r.resps))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance OpModel.msgCountable : Pos.Countable OpModel :=
  .ofInjective (fun o => Pos.Countable.encode ((o.countOnly, o.prevKV, o.sortSet, o.limit,
      o.minModRev, o.maxModRev, o.minCreateRev, o.maxCreateRev), (o.fragment, o.createdNotify,
      o.filterPut, o.filterDelete, o.rangeEnd, o.rev, o.serializable, o.progressNotify)))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance OpFull.msgCountable : Pos.Countable OpFull :=
  .ofInjective (fun o => Pos.Countable.encode ((o.base, o.t, o.key, o.keysOnly, o.withPrefix,
      o.withFromKey, o.leaseID), (o.val, o.rangeEndSet, o.sortTarget, o.sortOrder, o.ignoreValue,
      o.ignoreLease)))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance CmpTarget.msgCountable : Pos.Countable CmpTarget :=
  .ofInjective (fun t => Pos.Countable.encode t.code)
    (fun a b h => by
      have := Pos.encode_inj h
      cases a <;> cases b <;> first | rfl | (exfalso; revert this; decide))

instance CmpOp.msgCountable : Pos.Countable CmpOp :=
  .ofInjective (fun t => Pos.Countable.encode t.code)
    (fun a b h => by
      have := Pos.encode_inj h
      cases a <;> cases b <;> first | rfl | (exfalso; revert this; decide))

instance CmpModel.msgCountable : Pos.Countable CmpModel :=
  .ofInjective (fun c => Pos.Countable.encode (c.key, c.rangeEnd, c.target, c.op, c.num, c.val))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

mutual
/-- `TxnOp` as a generic tree (for its countability). -/
def TxnOp.toTreeM : TxnOp → GenTree
  | .get o => .node 0 [.of o]
  | .put k v l => .node 1 [.of k, .of v, .of l]
  | .delete o => .node 2 [.of o]
  | .putKeep k v => .node 3 [.of k, .of v]
  | .putIgnVal k l => .node 4 [.of k, .of l]
  | .txn cs ts es => .node 5 [.of cs, txnOpsToTreeM ts, txnOpsToTreeM es]
/-- A list of `TxnOp`s as a generic tree. -/
def txnOpsToTreeM : List TxnOp → GenTree
  | [] => .node 0 []
  | t :: ts => .node 1 [t.toTreeM, txnOpsToTreeM ts]
end

mutual
theorem TxnOp.toTreeM_inj : ∀ {a b : TxnOp}, a.toTreeM = b.toTreeM → a = b
  | .get _, b, h => by cases b <;> simp_all [TxnOp.toTreeM, GenTree.of, Pos.encode_eq_iff]
  | .put .., b, h => by cases b <;> simp_all [TxnOp.toTreeM, GenTree.of, Pos.encode_eq_iff]
  | .delete _, b, h => by cases b <;> simp_all [TxnOp.toTreeM, GenTree.of, Pos.encode_eq_iff]
  | .putKeep .., b, h => by cases b <;> simp_all [TxnOp.toTreeM, GenTree.of, Pos.encode_eq_iff]
  | .putIgnVal .., b, h => by cases b <;> simp_all [TxnOp.toTreeM, GenTree.of, Pos.encode_eq_iff]
  | .txn cs ts es, b, h => by
    cases b with
    | txn cs' ts' es' =>
      simp only [TxnOp.toTreeM, GenTree.of, GenTree.node.injEq, List.cons.injEq,
        GenTree.leaf.injEq, Pos.encode_eq_iff, and_true, true_and] at h
      obtain ⟨rfl, h2, h3⟩ := h
      rw [txnOpsToTreeM_inj h2, txnOpsToTreeM_inj h3]
    | _ => simp [TxnOp.toTreeM] at h
termination_by structural a _ _ => a
theorem txnOpsToTreeM_inj : ∀ {a b : List TxnOp}, txnOpsToTreeM a = txnOpsToTreeM b → a = b
  | [], b, h => by cases b <;> simp_all [txnOpsToTreeM]
  | t :: ts, b, h => by
    cases b with
    | nil => simp [txnOpsToTreeM] at h
    | cons t' ts' =>
      simp only [txnOpsToTreeM, GenTree.node.injEq, List.cons.injEq, and_true, true_and] at h
      rw [TxnOp.toTreeM_inj h.1, txnOpsToTreeM_inj h.2]
termination_by structural a _ _ => a
end

instance TxnOp.msgCountable : Pos.Countable TxnOp :=
  countableOfTree TxnOp.toTreeM TxnOp.toTreeM_inj

instance TxnModel.msgCountable : Pos.Countable TxnModel :=
  .ofInjective (fun t => Pos.Countable.encode (t.cmps, t.thenOps, t.elseOps))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

end model

/-! ## The replies' models read off their protobuf contents (#81 K-a2's, moved here at S6R, 2026-12-05) -/

/-- **A `ResponseHeader`'s model, read off its content** (its unknown fields dropped). -/
def hdrMOfC (h : EtcdPb.HdrC) : HdrM := ⟨h.clusterId, h.memberId, h.revision, h.raftTerm, h.leaderId⟩

/-- **The header model of an optional `ResponseHeader`** (the empty header's if absent; the restated
replies' `recv` says it is present). -/
def optHdrM (o : Option EtcdPb.HdrC) : HdrM := hdrMOfC (o.getD EtcdPb.hdrEmpty)

/-- **A `KeyValue`'s model, read off its content.** -/
def kvOfC (k : EtcdPb.KvC) : EtcdKv := ⟨k.key, k.createRevision, k.modRevision, k.version, k.value, k.lease⟩

/-- **A `*pb.PutResponse`'s model, read off its content**: its header and its previous key-value. -/
def putRespToM (c : EtcdPb.PutRespC) : PutRespM := ⟨optHdrM c.header, c.prevKv.map kvOfC⟩

/-- **A `*pb.RangeResponse`'s model, read off its content.** -/
def rangeRespToM (c : EtcdPb.RangeRespC) : RangeRespM := ⟨optHdrM c.header, c.kvs.map kvOfC, c.more, c.count⟩

/-- **A `*pb.DeleteRangeResponse`'s model, read off its content.** -/
def delRespToM (c : EtcdPb.DelRangeRespC) : DelRespM := ⟨optHdrM c.header, c.deleted, c.prevKvs.map kvOfC⟩

section txnRespToM
open EtcdPb

mutual
/-- **A `*pb.TxnResponse`'s model, read off its content.** -/
def txnRespToM : TxnRespC → TxnRespM
  | .mk h s rs _ => ⟨optHdrM h, s, respOpsToM rs⟩
/-- **A `*pb.ResponseOp`'s model, read off its content** (a nested header by its revision; a `ResponseOp`
without a member, which the old model has no case for, read as an empty range: `respOpOkM` rules it out). -/
def respOpToM : RespOpC → OpRespM
  | ⟨none, _⟩ => .range 0 [] false 0
  | ⟨some (.range r), _⟩ => .range (optHdrM r.header).revision (r.kvs.map kvOfC) r.more r.count
  | ⟨some (.put r), _⟩ => .put (optHdrM r.header).revision (r.prevKv.map kvOfC)
  | ⟨some (.delRange r), _⟩ => .delete (optHdrM r.header).revision r.deleted (r.prevKvs.map kvOfC)
  | ⟨some (.txn t), _⟩ => .txn (txnRespToM t).hdr.revision (txnRespToM t).succeeded (txnRespToM t).resps
/-- Each operation's response's model. -/
def respOpsToM : List RespOpC → List OpRespM
  | [] => []
  | c :: cs => respOpToM c :: respOpsToM cs
end

mutual
/-- **The content facts the old model holds**: every header present (outer and nested), every
`ResponseOp` with a member. -/
def txnRespOkM : TxnRespC → Prop
  | .mk h _ rs _ => h.isSome = true ∧ respOpsOkM rs
def respOpOkM : RespOpC → Prop
  | ⟨none, _⟩ => False
  | ⟨some (.range r), _⟩ => r.header.isSome = true
  | ⟨some (.put r), _⟩ => r.header.isSome = true
  | ⟨some (.delRange r), _⟩ => r.header.isSome = true
  | ⟨some (.txn t), _⟩ => txnRespOkM t
def respOpsOkM : List RespOpC → Prop
  | [] => True
  | c :: cs => respOpOkM c ∧ respOpsOkM cs
end

end txnRespToM

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

instance (priority := high) clientC1_typeRepr_u :
    TypeRepr go_etcd_io.etcd.client.v3.Client.underlying go_etcd_io.etcd.client.v3.Client :=
  go.type_repr_underlying (u := go_etcd_io.etcd.client.v3.Client.underlying)

/-- **The `*pb.PutResponse` `l` holds the message `m`** (read-only; see the file header). -/
def putRespMsg (l : Loc) (m : PutRespM) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ ∃ h pk : Loc,
    structFieldRef etcdserverpb.PutResponse go!"Header" l ↦□ h ∗ hdrFull h m.hdr ∗
    structFieldRef etcdserverpb.PutResponse go!"PrevKv" l ↦□ pk ∗
    match m.prev with
    | none => iprop(⌜pk = null⌝)
    | some v => iprop(⌜pk ≠ null⌝ ∗ txn.kvIs pk v))

instance putRespMsg_persistent (l : Loc) (m : PutRespM) :
    Persistent (putRespMsg (GF := GF) l m) := by
  unfold putRespMsg; cases m.prev <;> infer_instance

/-- **The `*pb.RangeResponse` `l` holds the message `m`** (read-only). -/
def rangeRespMsg (l : Loc) (m : RangeRespM) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ ∃ (h : Loc) (sl : GoSlice) (ps : List Loc),
    structFieldRef etcdserverpb.RangeResponse go!"Header" l ↦□ h ∗ hdrFull h m.hdr ∗
    structFieldRef etcdserverpb.RangeResponse go!"Kvs" l ↦□ sl ∗ sl ↦*□ ps ∗ txn.kvsIs ps m.kvs ∗
    structFieldRef etcdserverpb.RangeResponse go!"More" l ↦□ m.more ∗
    structFieldRef etcdserverpb.RangeResponse go!"Count" l ↦□ m.count)

instance rangeRespMsg_persistent (l : Loc) (m : RangeRespM) :
    Persistent (rangeRespMsg (GF := GF) l m) := by
  unfold rangeRespMsg; infer_instance

/-- **The read-only part of a decoded `*pb.RangeResponse` `l` holding `m`** (k8s 7e-1): `rangeRespMsg`
but the key-values (its header, `More`, `Count`; `pbRangeResponse.recv`). -/
def rangeRespRecv (l : Loc) (m : RangeRespM) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ ∃ h : Loc,
    structFieldRef etcdserverpb.RangeResponse go!"Header" l ↦□ h ∗ hdrFull h m.hdr ∗
    structFieldRef etcdserverpb.RangeResponse go!"More" l ↦□ m.more ∗
    structFieldRef etcdserverpb.RangeResponse go!"Count" l ↦□ m.count)

instance rangeRespRecv_persistent (l : Loc) (m : RangeRespM) :
    Persistent (rangeRespRecv (GF := GF) l m) := by
  unfold rangeRespRecv; infer_instance

/-- **The `*pb.DeleteRangeResponse` `l` holds the message `m`** (read-only). -/
def delRespMsg (l : Loc) (m : DelRespM) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ ∃ (h : Loc) (sl : GoSlice) (ps : List Loc),
    structFieldRef etcdserverpb.DeleteRangeResponse go!"Header" l ↦□ h ∗ hdrFull h m.hdr ∗
    structFieldRef etcdserverpb.DeleteRangeResponse go!"Deleted" l ↦□ m.deleted ∗
    structFieldRef etcdserverpb.DeleteRangeResponse go!"PrevKvs" l ↦□ sl ∗ sl ↦*□ ps ∗
    txn.kvsIs ps m.prevs)

instance delRespMsg_persistent (l : Loc) (m : DelRespM) :
    Persistent (delRespMsg (GF := GF) l m) := by
  unfold delRespMsg; infer_instance

mutual
/-- **The `*pb.ResponseOp` `p` holds the message `m`** (read-only; unit V2): its `Response`
oneof's wrapper of `m`'s kind, the inner response not nil, with its header's revision and its
fields (`txn.rangeResponseIs`, `txn.putResponseIs`, ...; a nested transaction's responses
recursively). -/
def opRespMsg (p : Loc) : OpRespM → IProp GF
  | .range rev kvs more count => iprop(⌜p ≠ null⌝ ∗ ∃ (w r : Loc),
      structFieldRef etcdserverpb.ResponseOp go!"Response" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponseRange.ty) #w :
          GoInterface) ∗
      structFieldRef etcdserverpb.ResponseOp_ResponseRange go!"ResponseRange" w ↦□ r ∗
      txn.rangeResponseIs r rev kvs more count)
  | .put rev prev => iprop(⌜p ≠ null⌝ ∗ ∃ (w r : Loc),
      structFieldRef etcdserverpb.ResponseOp go!"Response" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponsePut.ty) #w :
          GoInterface) ∗
      structFieldRef etcdserverpb.ResponseOp_ResponsePut go!"ResponsePut" w ↦□ r ∗
      txn.putResponseIs r rev prev)
  | .delete rev n prevs => iprop(⌜p ≠ null⌝ ∗ ∃ (w r : Loc),
      structFieldRef etcdserverpb.ResponseOp go!"Response" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponseDeleteRange.ty)
          #w : GoInterface) ∗
      structFieldRef etcdserverpb.ResponseOp_ResponseDeleteRange go!"ResponseDeleteRange" w ↦□ r ∗
      ⌜r ≠ null⌝ ∗ ∃ (h : Loc) (sl : GoSlice) (ps : List Loc),
      structFieldRef etcdserverpb.DeleteRangeResponse go!"Header" r ↦□ h ∗ ⌜h ≠ null⌝ ∗
      structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ rev ∗
      structFieldRef etcdserverpb.DeleteRangeResponse go!"Deleted" r ↦□ n ∗
      structFieldRef etcdserverpb.DeleteRangeResponse go!"PrevKvs" r ↦□ sl ∗ sl ↦*□ ps ∗
      txn.kvsIs ps prevs)
  | .txn rev ok resps => iprop(⌜p ≠ null⌝ ∗ ∃ (w r h : Loc) (sl : GoSlice) (ps : List Loc),
      structFieldRef etcdserverpb.ResponseOp go!"Response" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponseTxn.ty) #w :
          GoInterface) ∗
      structFieldRef etcdserverpb.ResponseOp_ResponseTxn go!"ResponseTxn" w ↦□ r ∗ ⌜r ≠ null⌝ ∗
      structFieldRef etcdserverpb.TxnResponse go!"Header" r ↦□ h ∗ ⌜h ≠ null⌝ ∗
      structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ rev ∗
      structFieldRef etcdserverpb.TxnResponse go!"Succeeded" r ↦□ ok ∗
      structFieldRef etcdserverpb.TxnResponse go!"Responses" r ↦□ sl ∗ sl ↦*□ ps ∗
      opRespsMsg ps resps)

/-- The `*pb.ResponseOp`s `ps` hold, in order, the messages `ms`. -/
def opRespsMsg : List Loc → List OpRespM → IProp GF
  | [], [] => iprop(True)
  | p :: ps, m :: ms => iprop(opRespMsg p m ∗ opRespsMsg ps ms)
  | _, _ => iprop(False)
end

mutual
theorem opRespMsg_persistent' (p : Loc) : ∀ m : OpRespM, Persistent (opRespMsg (GF := GF) p m)
  | .range .. => by unfold opRespMsg; infer_instance
  | .put .. => by unfold opRespMsg; infer_instance
  | .delete .. => by unfold opRespMsg; infer_instance
  | .txn _ _ resps => by
    haveI : ∀ ps, Persistent (opRespsMsg (GF := GF) ps resps) := fun ps => opRespsMsg_persistent' ps resps
    unfold opRespMsg; infer_instance

theorem opRespsMsg_persistent' : ∀ (ps : List Loc) (ms : List OpRespM),
    Persistent (opRespsMsg (GF := GF) ps ms)
  | [], [] => by unfold opRespsMsg; infer_instance
  | p :: ps, m :: ms => by
    haveI := opRespMsg_persistent' p m
    haveI := opRespsMsg_persistent' ps ms
    unfold opRespsMsg; infer_instance
  | [], _ :: _ => by unfold opRespsMsg; infer_instance
  | _ :: _, [] => by unfold opRespsMsg; infer_instance
end

instance opRespMsg_persistent (p : Loc) (m : OpRespM) : Persistent (opRespMsg (GF := GF) p m) :=
  opRespMsg_persistent' p m

instance opRespsMsg_persistent (ps : List Loc) (ms : List OpRespM) :
    Persistent (opRespsMsg (GF := GF) ps ms) := opRespsMsg_persistent' ps ms

/-- **The `*pb.TxnResponse` `l` holds the message `m`** (read-only; unit V2). -/
def txnRespMsg (l : Loc) (m : TxnRespM) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ ∃ (h : Loc) (sl : GoSlice) (ps : List Loc),
    structFieldRef etcdserverpb.TxnResponse go!"Header" l ↦□ h ∗ hdrFull h m.hdr ∗
    structFieldRef etcdserverpb.TxnResponse go!"Succeeded" l ↦□ m.succeeded ∗
    structFieldRef etcdserverpb.TxnResponse go!"Responses" l ↦□ sl ∗ sl ↦*□ ps ∗
    opRespsMsg ps m.resps)

instance txnRespMsg_persistent (l : Loc) (m : TxnRespM) :
    Persistent (txnRespMsg (GF := GF) l m) := by
  unfold txnRespMsg; infer_instance

/-! ### Replies whose key-values' `Key` fields the caller owns (#100, moved here from
`namespace/KVView.lean`, `KVViewLaws.lean`: the KV reply models' `recvOwn`, evidence `examples/axiomcx/respkvown`) -/

namespace client

/-- **The `*mvccpb.KeyValue` `l` holds `v`, its `Key` field owned** (`txn.kvIs` but the `Key` field at
`1`; the key's bytes read-only), with the key slice's spare capacity (#102 item 8, 2026-12-22: `append(kv.Key, 0)`
writes there, `client/v3/mirror`'s `SyncBase`; the decoder allocates each key's bytes for it alone). -/
def kvIsK (l : Loc) (v : EtcdKv) : IProp GF :=
  iprop(∃ keySl valSl : GoSlice,
    structFieldRef mvccpb.KeyValue go!"Key" l ↦ keySl ∗ keySl ↦*□ v.key ∗
    ownSliceCap w8 keySl (DFrac.own 1) ∗
    structFieldRef mvccpb.KeyValue go!"CreateRevision" l ↦□ v.createRev ∗
    structFieldRef mvccpb.KeyValue go!"ModRevision" l ↦□ v.modRev ∗
    structFieldRef mvccpb.KeyValue go!"Version" l ↦□ v.version ∗
    structFieldRef mvccpb.KeyValue go!"Value" l ↦□ valSl ∗ valSl ↦*□ v.value ∗
    structFieldRef mvccpb.KeyValue go!"Lease" l ↦□ v.lease ∗ ⌜l ≠ null⌝)

/-- The `*mvccpb.KeyValue`s `ps` hold, in order, `kvs`, their `Key` fields owned. -/
def kvsIsK (ps : List Loc) (kvs : List EtcdKv) : IProp GF :=
  iprop([∗list] p;v ∈ ps;kvs, kvIsK p v)

/-- **The `*mvccpb.KeyValue` `l` holds `v`, every field owned** (`kvIsK` with `CreateRevision`, `ModRevision`,
`Version`, `Value` and `Lease` at `1` too; the key's and the value's bytes read-only): a transaction's inner get
reply's (#102 item 14). Leasing makes that reply its cache entry, and its `leaseCache.Update` writes `ModRevision`,
`Version` and `Value` in place. `kvIsO_kvIsK` gives `kvIsK`. Why it is true of Go: `notes/axiom-review/txn-reply-owned.md`. -/
def kvIsO (l : Loc) (v : EtcdKv) : IProp GF :=
  iprop(∃ keySl valSl : GoSlice,
    structFieldRef mvccpb.KeyValue go!"Key" l ↦ keySl ∗ keySl ↦*□ v.key ∗
    ownSliceCap w8 keySl (DFrac.own 1) ∗
    structFieldRef mvccpb.KeyValue go!"CreateRevision" l ↦ v.createRev ∗
    structFieldRef mvccpb.KeyValue go!"ModRevision" l ↦ v.modRev ∗
    structFieldRef mvccpb.KeyValue go!"Version" l ↦ v.version ∗
    structFieldRef mvccpb.KeyValue go!"Value" l ↦ valSl ∗ valSl ↦*□ v.value ∗
    structFieldRef mvccpb.KeyValue go!"Lease" l ↦ v.lease ∗ ⌜l ≠ null⌝)

/-- The `*mvccpb.KeyValue`s `ps` hold, in order, `kvs`, every field owned. -/
def kvsIsO (ps : List Loc) (kvs : List EtcdKv) : IProp GF :=
  iprop([∗list] p;v ∈ ps;kvs, kvIsO p v)

/-- **A `*pb.RangeResponse` holding `m`, its key-values' `Key` fields owned** (`rangeRespMsg` but
`kvsIsK`). -/
def rangeRespMsgK (l : Loc) (m : RangeRespM) : IProp GF :=
  iprop(rangeRespRecv l m ∗ ∃ (sl : GoSlice) (ps : List Loc),
    structFieldRef etcdserverpb.RangeResponse go!"Kvs" l ↦□ sl ∗ sl ↦*□ ps ∗ kvsIsK ps m.kvs)

/-- **A `*pb.PutResponse` holding `m`, its previous key-value's `Key` field owned**. -/
def putRespMsgK (l : Loc) (m : PutRespM) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ ∃ h pk : Loc,
    structFieldRef etcdserverpb.PutResponse go!"Header" l ↦□ h ∗ hdrFull h m.hdr ∗
    structFieldRef etcdserverpb.PutResponse go!"PrevKv" l ↦□ pk ∗
    match m.prev with
    | none => iprop(⌜pk = null⌝)
    | some v => iprop(⌜pk ≠ null⌝ ∗ kvIsK pk v))

/-- **A `*pb.DeleteRangeResponse` holding `m`, its previous key-values' `Key` fields owned**. -/
def delRespMsgK (l : Loc) (m : DelRespM) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ ∃ (h : Loc) (sl : GoSlice) (ps : List Loc),
    structFieldRef etcdserverpb.DeleteRangeResponse go!"Header" l ↦□ h ∗ hdrFull h m.hdr ∗
    structFieldRef etcdserverpb.DeleteRangeResponse go!"Deleted" l ↦□ m.deleted ∗
    structFieldRef etcdserverpb.DeleteRangeResponse go!"PrevKvs" l ↦□ sl ∗ sl ↦*□ ps ∗
    kvsIsK ps m.prevs)

mutual
/-- **A `*pb.ResponseOp` holding `m`, with what leasing writes in it owned** (`opRespMsg`, recursively, but): the
reply's `Header` pointer, which leasing replaces by the outer one; a range reply whole (`Kvs`, its cells and spare
capacity, `More`, `Count`, the key-values' fields: `kvsIsO`), which leasing keeps as its cache entry and updates in
place (#102 item 14); a put's and a delete's previous key-values' `Key` fields (`kvIsK`). The decoder
allocates all of it for this reply alone: `examples/axiomcx/respkvown/txnowned_test.go` writes every owned field and
cell under the race detector while the wire buffer is read. The argument, with the Go lines:
`notes/axiom-review/txn-reply-owned.md`. -/
def opRespMsgK (p : Loc) : OpRespM → IProp GF
  | .range rev kvs more count => iprop(⌜p ≠ null⌝ ∗ ∃ (w r h : Loc) (sl : GoSlice) (ps : List Loc),
      structFieldRef etcdserverpb.ResponseOp go!"Response" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponseRange.ty) #w :
          GoInterface) ∗
      structFieldRef etcdserverpb.ResponseOp_ResponseRange go!"ResponseRange" w ↦□ r ∗ ⌜r ≠ null⌝ ∗
      structFieldRef etcdserverpb.RangeResponse go!"Header" r ↦ h ∗ ⌜h ≠ null⌝ ∗
      structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ rev ∗
      structFieldRef etcdserverpb.RangeResponse go!"Kvs" r ↦ sl ∗ sl ↦* ps ∗
      ownSliceCap Loc sl (DFrac.own 1) ∗ kvsIsO ps kvs ∗
      structFieldRef etcdserverpb.RangeResponse go!"More" r ↦ more ∗
      structFieldRef etcdserverpb.RangeResponse go!"Count" r ↦ count)
  | .put rev prev => iprop(⌜p ≠ null⌝ ∗ ∃ (w r h pk : Loc),
      structFieldRef etcdserverpb.ResponseOp go!"Response" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponsePut.ty) #w :
          GoInterface) ∗
      structFieldRef etcdserverpb.ResponseOp_ResponsePut go!"ResponsePut" w ↦□ r ∗ ⌜r ≠ null⌝ ∗
      structFieldRef etcdserverpb.PutResponse go!"Header" r ↦ h ∗ ⌜h ≠ null⌝ ∗
      structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ rev ∗
      structFieldRef etcdserverpb.PutResponse go!"PrevKv" r ↦□ pk ∗
      match prev with
      | none => iprop(⌜pk = null⌝)
      | some v => iprop(⌜pk ≠ null⌝ ∗ kvIsK pk v))
  | .delete rev n prevs => iprop(⌜p ≠ null⌝ ∗ ∃ (w r : Loc),
      structFieldRef etcdserverpb.ResponseOp go!"Response" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponseDeleteRange.ty)
          #w : GoInterface) ∗
      structFieldRef etcdserverpb.ResponseOp_ResponseDeleteRange go!"ResponseDeleteRange" w ↦□ r ∗
      ⌜r ≠ null⌝ ∗ ∃ (h : Loc) (sl : GoSlice) (ps : List Loc),
      structFieldRef etcdserverpb.DeleteRangeResponse go!"Header" r ↦ h ∗ ⌜h ≠ null⌝ ∗
      structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ rev ∗
      structFieldRef etcdserverpb.DeleteRangeResponse go!"Deleted" r ↦□ n ∗
      structFieldRef etcdserverpb.DeleteRangeResponse go!"PrevKvs" r ↦□ sl ∗ sl ↦*□ ps ∗
      kvsIsK ps prevs)
  | .txn rev ok resps => iprop(⌜p ≠ null⌝ ∗ ∃ (w r h : Loc) (sl : GoSlice) (ps : List Loc),
      structFieldRef etcdserverpb.ResponseOp go!"Response" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponseTxn.ty) #w :
          GoInterface) ∗
      structFieldRef etcdserverpb.ResponseOp_ResponseTxn go!"ResponseTxn" w ↦□ r ∗ ⌜r ≠ null⌝ ∗
      structFieldRef etcdserverpb.TxnResponse go!"Header" r ↦ h ∗ ⌜h ≠ null⌝ ∗
      structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ rev ∗
      structFieldRef etcdserverpb.TxnResponse go!"Succeeded" r ↦□ ok ∗
      structFieldRef etcdserverpb.TxnResponse go!"Responses" r ↦□ sl ∗ sl ↦*□ ps ∗
      opRespsMsgK ps resps)

/-- The `*pb.ResponseOp`s `ps` hold, in order, the messages `ms`, their keys owned. -/
def opRespsMsgK : List Loc → List OpRespM → IProp GF
  | [], [] => iprop(True)
  | p :: ps, m :: ms => iprop(opRespMsgK p m ∗ opRespsMsgK ps ms)
  | _, _ => iprop(False)
end

/-- **A `*pb.TxnResponse` holding `m`, its `Succeeded` owned** (leasing's `acquire` writes it, #102 item 14) **and
what `opRespMsgK` gives of its responses**. Evidence: `examples/axiomcx/respkvown/txnowned_test.go`,
`notes/axiom-review/txn-reply-owned.md`. -/
def txnRespMsgK (l : Loc) (m : TxnRespM) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ ∃ (h : Loc) (sl : GoSlice) (ps : List Loc),
    structFieldRef etcdserverpb.TxnResponse go!"Header" l ↦□ h ∗ hdrFull h m.hdr ∗
    structFieldRef etcdserverpb.TxnResponse go!"Succeeded" l ↦ m.succeeded ∗
    structFieldRef etcdserverpb.TxnResponse go!"Responses" l ↦□ sl ∗ sl ↦*□ ps ∗
    opRespsMsgK ps m.resps)

section persistK
open Iris.ProofMode

theorem kvIsK_persist (l : Loc) (v : EtcdKv) : kvIsK (GF := GF) l v ⊢ |==> txn.kvIs l v := by
  unfold kvIsK txn.kvIs
  iintro ⟨%ks, %vs, Hk, #H1, -, #H2, #H3, #H4, #H5, #H6, #H7, %Hn⟩
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Hk with #Hk
  imodintro
  iexists ks, vs
  iframe #
  ipureintro; exact Hn

/-- **An owned key-value is one whose `Key` field is owned**: its other fields made read-only. -/
theorem kvIsO_kvIsK (l : Loc) (v : EtcdKv) : kvIsO (GF := GF) l v ⊢ |==> kvIsK l v := by
  unfold kvIsO kvIsK
  iintro ⟨%ks, %vs, Hk, #Hks, Hcap, Hc, Hm, Hv, Hva, #Hvs, Hl, %Hn⟩
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Hc with #Hc
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Hm with #Hm
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Hv with #Hv
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Hva with #Hva
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Hl with #Hl
  imodintro
  iexists ks, vs
  iframe Hk Hks Hcap Hc Hm Hv Hva Hvs Hl
  ipureintro; exact Hn

theorem kvsIsO_kvsIsK : ∀ (ps : List Loc) (kvs : List EtcdKv),
    kvsIsO (GF := GF) ps kvs ⊢ |==> kvsIsK ps kvs
  | [], [] => by
    unfold kvsIsO kvsIsK
    iintro H
    imodintro
    iapply BigSepL2.bigSepL2_nil.2; itrivial
  | p :: ps, v :: vs => by
    unfold kvsIsO
    iintro ⟨H1, H2⟩
    imod kvIsO_kvIsK p v $$ H1 with H1
    ihave H2' : iprop(kvsIsO (GF := GF) ps vs) $$ [H2]
    · unfold kvsIsO; iexact H2
    imod kvsIsO_kvsIsK ps vs $$ H2' with H2
    imodintro
    unfold kvsIsK
    iapply BigSepL2.bigSepL2_cons.2
    iframe H1 H2
  | [], _ :: _ => by
    unfold kvsIsO; iintro H; ihave %Hl := BigSepL2.bigSepL2_length $$ H; simp at Hl
  | _ :: _, [] => by
    unfold kvsIsO; iintro H; ihave %Hl := BigSepL2.bigSepL2_length $$ H; simp at Hl

theorem kvsIsK_persist : ∀ (ps : List Loc) (kvs : List EtcdKv),
    kvsIsK (GF := GF) ps kvs ⊢ |==> txn.kvsIs ps kvs
  | [], [] => by
    unfold kvsIsK txn.kvsIs
    iintro -
    imodintro
    isplitr
    · ipureintro; rfl
    imodintro
    iintro %i %p %v %Hp
    simp at Hp
  | p :: ps, v :: vs => by
    iintro H
    unfold kvsIsK
    icases H with ⟨H1, H2⟩
    imod kvIsK_persist p v $$ H1 with #H1
    ihave H2' : iprop(kvsIsK (GF := GF) ps vs) $$ [H2]
    · unfold kvsIsK; iexact H2
    imod kvsIsK_persist ps vs $$ H2' with #H2
    imodintro
    unfold txn.kvsIs
    icases H2 with ⟨%Hl, #H2⟩
    isplitr
    · ipureintro; simp [Hl]
    imodintro
    iintro %i %q %w %Hq %Hw
    cases i with
    | zero =>
      simp at Hq Hw
      subst Hq Hw
      iexact H1
    | succ i =>
      simp at Hq Hw
      ispecialize H2 $$ %i %q %w %Hq %Hw
      iexact H2
  | [], _ :: _ => by
    unfold kvsIsK; iintro H; ihave %Hl := BigSepL2.bigSepL2_length $$ H; simp at Hl
  | _ :: _, [] => by
    unfold kvsIsK; iintro H; ihave %Hl := BigSepL2.bigSepL2_length $$ H; simp at Hl

theorem rangeRespMsgK_persist (l : Loc) (m : RangeRespM) :
    rangeRespMsgK (GF := GF) l m ⊢ |==> rangeRespMsg l m := by
  unfold rangeRespMsgK rangeRespRecv rangeRespMsg
  iintro ⟨⟨%Hnn, %h, #HH, #Hh, #HM, #HC⟩, %sl, %ps, #HK, #Hsl, Hkvs⟩
  imod kvsIsK_persist ps m.kvs $$ Hkvs with #Hkvs
  imodintro
  isplitr
  · ipureintro; exact Hnn
  iexists h, sl, ps
  iframe #

theorem putRespMsgK_persist (l : Loc) (m : PutRespM) :
    putRespMsgK (GF := GF) l m ⊢ |==> putRespMsg l m := by
  rcases m with ⟨hdr, _ | v⟩
  · unfold putRespMsgK putRespMsg
    dsimp only
    iintro ⟨#Hnn, %h, %pk, #HH, #Hh, #HP, #Hpk⟩
    imodintro
    iframe #
  · unfold putRespMsgK putRespMsg
    dsimp only
    iintro ⟨#Hnn, %h, %pk, #HH, #Hh, #HP, #Hpk, Hv⟩
    imod kvIsK_persist pk v $$ Hv with #Hv
    imodintro
    iframe #

theorem delRespMsgK_persist (l : Loc) (m : DelRespM) :
    delRespMsgK (GF := GF) l m ⊢ |==> delRespMsg l m := by
  unfold delRespMsgK delRespMsg
  iintro ⟨%Hnn, %h, %sl, %ps, #HH, #Hh, #HD, #HP, #Hsl, Hkvs⟩
  imod kvsIsK_persist ps m.prevs $$ Hkvs with #Hkvs
  imodintro
  isplitr
  · ipureintro; exact Hnn
  iexists h, sl, ps
  iframe #

mutual
theorem opRespMsgK_persist (p : Loc) : ∀ m : OpRespM,
    opRespMsgK (GF := GF) p m ⊢ |==> opRespMsg p m
  | .range rev kvs more count => by
    unfold opRespMsgK opRespMsg txn.rangeResponseIs
    iintro ⟨#Hnn, %w, %r, %h, %sl, %ps, #HR, #HW, #Hr, HH, #Hh, #HV, HK, Hsl, -, Hkvs, HM, HC⟩
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HH with #HH
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HK with #HK
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HM with #HM
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HC with #HC
    imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
    imod kvsIsO_kvsIsK ps kvs $$ Hkvs with Hkvs
    imod kvsIsK_persist ps kvs $$ Hkvs with #Hkvs
    imodintro
    iframe #
  | .put rev prev => by
    cases prev with
    | none =>
      unfold opRespMsgK opRespMsg txn.putResponseIs
      iintro ⟨#Hnn, %w, %r, %h, %pk, #HR, #HW, #Hr, HH, #Hh, #HV, #HP, #Hpk⟩
      imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HH with #HH
      imodintro
      iframe #
    | some v =>
      unfold opRespMsgK opRespMsg txn.putResponseIs
      dsimp only
      iintro ⟨#Hnn, %w, %r, %h, %pk, #HR, #HW, #Hr, HH, #Hh, #HV, #HP, #Hpk, Hv⟩
      imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HH with #HH
      imod kvIsK_persist pk v $$ Hv with #Hv
      imodintro
      isplitr
      · iexact Hnn
      iexists w, r
      isplitr
      · iexact HR
      isplitr
      · iexact HW
      isplitr
      · iexact Hr
      iexists h, pk
      iframe #
  | .delete rev n prevs => by
    unfold opRespMsgK opRespMsg
    iintro ⟨#Hnn, %w, %r, #HR, #HW, #Hr, %h, %sl, %ps, HH, #Hh, #HV, #HD, #HP, #Hsl, Hkvs⟩
    imod (typedPointsto_dfractional (GF := GF) _ h).dfractional_persist _ $$ HH with #HH
    imod kvsIsK_persist ps prevs $$ Hkvs with #Hkvs
    imodintro
    iframe #
  | .txn rev ok resps => by
    unfold opRespMsgK opRespMsg
    iintro ⟨#Hnn, %w, %r, %h, %sl, %ps, #HR, #HW, #Hr, HH, #Hh, #HV, #HS, #HP, #Hsl, Hrs⟩
    imod (typedPointsto_dfractional (GF := GF) _ h).dfractional_persist _ $$ HH with #HH
    imod opRespsMsgK_persist ps resps $$ Hrs with #Hrs
    imodintro
    iframe #

theorem opRespsMsgK_persist : ∀ (ps : List Loc) (ms : List OpRespM),
    opRespsMsgK (GF := GF) ps ms ⊢ |==> opRespsMsg ps ms
  | [], [] => by
    unfold opRespsMsgK opRespsMsg
    iintro -
    imodintro
    ipureintro; trivial
  | p :: ps, m :: ms => by
    unfold opRespsMsgK opRespsMsg
    iintro ⟨H1, H2⟩
    imod opRespMsgK_persist p m $$ H1 with #H1
    imod opRespsMsgK_persist ps ms $$ H2 with #H2
    imodintro
    iframe #
  | [], _ :: _ => by unfold opRespsMsgK; iintro H; iexfalso; iexact H
  | _ :: _, [] => by unfold opRespsMsgK; iintro H; iexfalso; iexact H
end

theorem txnRespMsgK_persist (l : Loc) (m : TxnRespM) :
    txnRespMsgK (GF := GF) l m ⊢ |==> txnRespMsg l m := by
  unfold txnRespMsgK txnRespMsg
  iintro ⟨%Hnn, %h, %sl, %ps, #HH, #Hh, HS, #HR, #Hsl, Hrs⟩
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HS with #HS
  imod opRespsMsgK_persist ps m.resps $$ Hrs with #Hrs
  imodintro
  isplitr
  · ipureintro; exact Hnn
  iexists h, sl, ps
  iframe #

end persistK

end client

/-- **The owned key-values of a decoded `*pb.RangeResponse` `l` holding `m`** (k8s 7e-1;
`pbRangeResponse.recvOwn`): its `Kvs` slice (field read-only), whose cells the caller owns
(Kubernetes' store writes `resp.Kvs[i] = nil`), each element's `Key` field owned (`client.kvsIsK`, #100:
`namespace`'s `unprefixGetResponse` writes it; evidence `examples/axiomcx/respkvown`), the rest read-only. -/
def rangeRespKvsOwn (l : Loc) (m : RangeRespM) : IProp GF :=
  iprop(∃ (sl : GoSlice) (ps : List Loc),
    structFieldRef etcdserverpb.RangeResponse go!"Kvs" l ↦□ sl ∗ sl ↦* ps ∗ client.kvsIsK ps m.kvs)

/-- **A decoded `*pb.RangeResponse` `l` holding `m`, its `Kvs` cells owned** (k8s 7e-1): what a
`Range` call returns (`rangeCallOut`); `rangeRespMsgO_persist` gives `rangeRespMsg`. -/
def rangeRespMsgO (l : Loc) (m : RangeRespM) : IProp GF :=
  iprop(rangeRespRecv l m ∗ rangeRespKvsOwn l m)

/-- The spare capacity of the key slice of the `*mvccpb.KeyValue` `p` (`client.kvIsK`'s, once the message is
frozen): what `append(p.Key, …)` may write. -/
def kvKeyCap (p : Loc) : IProp GF :=
  iprop(∃ ksl : GoSlice, structFieldRef mvccpb.KeyValue go!"Key" p ↦□ ksl ∗ ownSliceCap w8 ksl (DFrac.own 1))

theorem client.kvIsK_freeze (p : Loc) (v : EtcdKv) :
    client.kvIsK (GF := GF) p v ⊢ |==> (txn.kvIs p v ∗ kvKeyCap p) := by
  unfold client.kvIsK txn.kvIs kvKeyCap
  iintro ⟨%ks, %vs, Hk, #H1, Hcap, #H2, #H3, #H4, #H5, #H6, #H7, %Hn⟩
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Hk with #Hk
  imodintro
  isplitr
  · iexists ks, vs
    iframe #
    ipureintro; exact Hn
  · iexists ks
    iframe Hk Hcap

/-- **Freezing a reply's key-values keeps their keys' spare capacity** (`kvsIsK_persist` drops it). -/
theorem client.kvsIsK_freeze : ∀ (ps : List Loc) (kvs : List EtcdKv),
    client.kvsIsK (GF := GF) ps kvs ⊢ |==> (txn.kvsIs ps kvs ∗ [∗list] p ∈ ps, kvKeyCap p)
  | [], [] => by
    unfold client.kvsIsK txn.kvsIs
    iintro -
    imodintro
    isplitl
    · isplitr
      · ipureintro; rfl
      imodintro
      iintro %i %p %v %Hp
      simp at Hp
    · iapply BigSepL.bigSepL_nil.2; itrivial
  | p :: ps, v :: vs => by
    iintro H
    unfold client.kvsIsK
    icases H with ⟨H1, H2⟩
    imod client.kvIsK_freeze p v $$ H1 with ⟨#H1, Hc1⟩
    ihave H2' : iprop(client.kvsIsK (GF := GF) ps vs) $$ [H2]
    · unfold client.kvsIsK; iexact H2
    imod client.kvsIsK_freeze ps vs $$ H2' with ⟨#H2, Hc2⟩
    imodintro
    isplitr [Hc1 Hc2]
    · unfold txn.kvsIs
      icases H2 with ⟨%Hl, #H2⟩
      isplitr
      · ipureintro; simp [Hl]
      imodintro
      iintro %i %q %w %Hq %Hw
      cases i with
      | zero =>
        simp at Hq Hw
        subst Hq Hw
        iexact H1
      | succ i =>
        simp at Hq Hw
        ispecialize H2 $$ %i %q %w %Hq %Hw
        iexact H2
    · iapply BigSepL.bigSepL_cons.2
      iframe Hc1 Hc2
  | [], _ :: _ => by
    unfold client.kvsIsK; iintro H; ihave %Hl := BigSepL2.bigSepL2_length $$ H; simp at Hl
  | _ :: _, [] => by
    unfold client.kvsIsK; iintro H; ihave %Hl := BigSepL2.bigSepL2_length $$ H; simp at Hl

/-- **The spare capacities of the keys of a frozen `*pb.RangeResponse` `l`**, one per key-value. -/
def rangeRespKeyCaps (l : Loc) : IProp GF :=
  iprop(∃ (sl : GoSlice) (ps : List Loc),
    structFieldRef etcdserverpb.RangeResponse go!"Kvs" l ↦□ sl ∗ sl ↦*□ ps ∗ [∗list] p ∈ ps, kvKeyCap p)

/-- **Freezing an owned reply, its keys' spare capacity kept** (#102 item 8: `client/v3/mirror`'s `SyncBase`
hands the reply out, then appends to its last key). -/
theorem rangeRespMsgO_freeze (l : Loc) (m : RangeRespM) :
    rangeRespMsgO (GF := GF) l m ⊢ |==> (rangeRespMsg l m ∗ rangeRespKeyCaps l) := by
  unfold rangeRespMsgO rangeRespRecv rangeRespKvsOwn rangeRespMsg rangeRespKeyCaps
  iintro ⟨⟨%Hnn, %h, #HH, #Hh, #HM, #HC⟩, %sl, %ps, #HK, Hsl, Hkvs⟩
  imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
  imod client.kvsIsK_freeze ps m.kvs $$ Hkvs with ⟨#Hkvs, Hcaps⟩
  imodintro
  isplitr [Hcaps]
  · isplitr
    · ipureintro; exact Hnn
    iexists h, sl, ps
    iframe #
  · iexists sl, ps
    iframe HK Hsl Hcaps

theorem rangeRespMsgO_persist (l : Loc) (m : RangeRespM) :
    rangeRespMsgO (GF := GF) l m ⊢ |==> rangeRespMsg l m := by
  unfold rangeRespMsgO rangeRespRecv rangeRespKvsOwn rangeRespMsg
  iintro ⟨⟨%Hnn, %h, #HH, #Hh, #HM, #HC⟩, %sl, %ps, #HK, Hsl, Hkvs⟩
  imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
  imod client.kvsIsK_persist ps m.kvs $$ Hkvs with #Hkvs
  imodintro
  isplitr
  · ipureintro; exact Hnn
  iexists h, sl, ps
  iframe #

/-! ## A transaction request in the client's memory (unit V2) -/

/-- **The `*pb.RangeRequest` `r` of the client's memory holds the get whose wire model is `o`**
(read-only fields; the range end by its contents, as the wire carries it: `txn.rangeOpOf` of
the contents, not of `txn.rangeEndOf`, which reads an empty non-`nil` slice as `[0]`). -/
def rangeReqAt (r : Loc) (o : OpFull) : IProp GF :=
  iprop(⌜r ≠ null⌝ ∗ ∃ (ksl esl : GoSlice) (k e : GoString) (rev limit : w64)
      (order target : w32) (ser ko co : Bool) (minM maxM minC maxC : w64),
    structFieldRef etcdserverpb.RangeRequest go!"Key" r ↦□ ksl ∗ ksl ↦*□ k ∗
    structFieldRef etcdserverpb.RangeRequest go!"RangeEnd" r ↦□ esl ∗ esl ↦*□ e ∗
    structFieldRef etcdserverpb.RangeRequest go!"Limit" r ↦□ limit ∗
    structFieldRef etcdserverpb.RangeRequest go!"Revision" r ↦□ rev ∗
    structFieldRef etcdserverpb.RangeRequest go!"SortOrder" r ↦□ order ∗
    structFieldRef etcdserverpb.RangeRequest go!"SortTarget" r ↦□ target ∗
    structFieldRef etcdserverpb.RangeRequest go!"Serializable" r ↦□ ser ∗
    structFieldRef etcdserverpb.RangeRequest go!"KeysOnly" r ↦□ ko ∗
    structFieldRef etcdserverpb.RangeRequest go!"CountOnly" r ↦□ co ∗
    structFieldRef etcdserverpb.RangeRequest go!"MinModRevision" r ↦□ minM ∗
    structFieldRef etcdserverpb.RangeRequest go!"MaxModRevision" r ↦□ maxM ∗
    structFieldRef etcdserverpb.RangeRequest go!"MinCreateRevision" r ↦□ minC ∗
    structFieldRef etcdserverpb.RangeRequest go!"MaxCreateRevision" r ↦□ maxC ∗
    ⌜o = txn.rangeOpOf k e rev limit order target ser ko co minM maxM minC maxC⌝)

/-- **The `*pb.PutRequest` `p` of the client's memory holds the put `o`** (read-only fields). -/
def putReqAt (p : Loc) (o : OpFull) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ ∃ (ksl vsl : GoSlice) (k v : GoString) (lease : w64) (pk iv il : Bool),
    structFieldRef etcdserverpb.PutRequest go!"Key" p ↦□ ksl ∗ ksl ↦*□ k ∗
    structFieldRef etcdserverpb.PutRequest go!"Value" p ↦□ vsl ∗ vsl ↦*□ v ∗
    structFieldRef etcdserverpb.PutRequest go!"Lease" p ↦□ lease ∗
    structFieldRef etcdserverpb.PutRequest go!"PrevKv" p ↦□ pk ∗
    structFieldRef etcdserverpb.PutRequest go!"IgnoreValue" p ↦□ iv ∗
    structFieldRef etcdserverpb.PutRequest go!"IgnoreLease" p ↦□ il ∗
    ⌜o = txn.putOpOf k v lease pk iv il⌝)

/-- **The `*pb.DeleteRangeRequest` `d` of the client's memory holds the delete whose wire model
is `o`** (read-only fields; the range end by its contents). -/
def deleteReqAt (d : Loc) (o : OpFull) : IProp GF :=
  iprop(⌜d ≠ null⌝ ∗ ∃ (ksl esl : GoSlice) (k e : GoString) (pk : Bool),
    structFieldRef etcdserverpb.DeleteRangeRequest go!"Key" d ↦□ ksl ∗ ksl ↦*□ k ∗
    structFieldRef etcdserverpb.DeleteRangeRequest go!"RangeEnd" d ↦□ esl ∗ esl ↦*□ e ∗
    structFieldRef etcdserverpb.DeleteRangeRequest go!"PrevKv" d ↦□ pk ∗
    ⌜o = txn.deleteOpOf k e pk⌝)

/-- The `*pb.Compare`s `ps` hold, in order, the comparisons `ms` (not nil, read-only). -/
def comparesAt (ps : List Loc) (ms : List CmpModel) : IProp GF :=
  iprop(⌜ps.length = ms.length⌝ ∗
    □ ∀ (i : Nat) (p : Loc) (m : CmpModel), ⌜ps[i]? = some p⌝ -∗ ⌜ms[i]? = some m⌝ -∗
      ⌜p ≠ null⌝ ∗ compareAt p m)

mutual
/-- **The `*pb.RequestOp` `p` of the client's memory holds the operation `op`** (its wire
model; read-only): a get, a put or a delete (`Op.toRequestOp`'s); a nested transaction's request
(`Op.toTxnRequest`'s) with its comparisons and its operations' requests, recursively (until
2026-10-30, `False`: `notes/txn-nested.md`, D1). A put that ignores the value carries none
(2026-10-30: `putTxnOp` forgets it, and the request's bound, `TxnOp.wireLen`, reads the model;
etcd rejects such a put with a value, and the builder makes none, `txnOpOf`). -/
def reqOpAt (p : Loc) : TxnOp → IProp GF
  | .get o => iprop(⌜p ≠ null⌝ ∗ ∃ (w r : Loc),
      structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestRange.ty) #w :
          GoInterface) ∗
      structFieldRef etcdserverpb.RequestOp_RequestRange go!"RequestRange" w ↦□ r ∗
      rangeReqAt r o)
  | .delete o => iprop(⌜p ≠ null⌝ ∗ ∃ (w r : Loc),
      structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestDeleteRange.ty) #w :
          GoInterface) ∗
      structFieldRef etcdserverpb.RequestOp_RequestDeleteRange go!"RequestDeleteRange" w ↦□ r ∗
      deleteReqAt r o)
  | .txn cs ts es => iprop(⌜p ≠ null⌝ ∗ ∃ (w r : Loc) (csl ssl fsl : GoSlice)
        (cps sps fps : List Loc),
      structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestTxn.ty) #w :
          GoInterface) ∗
      structFieldRef etcdserverpb.RequestOp_RequestTxn go!"RequestTxn" w ↦□ r ∗ ⌜r ≠ null⌝ ∗
      structFieldRef etcdserverpb.TxnRequest go!"Compare" r ↦□ csl ∗ csl ↦*□ cps ∗
        comparesAt cps cs ∗
      structFieldRef etcdserverpb.TxnRequest go!"Success" r ↦□ ssl ∗ ssl ↦*□ sps ∗
        reqOpsAt sps ts ∗
      structFieldRef etcdserverpb.TxnRequest go!"Failure" r ↦□ fsl ∗ fsl ↦*□ fps ∗
        reqOpsAt fps es)
  | op => iprop(⌜p ≠ null⌝ ∗ ∃ (w r : Loc) (o : OpFull),
      structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestPut.ty) #w :
          GoInterface) ∗
      structFieldRef etcdserverpb.RequestOp_RequestPut go!"RequestPut" w ↦□ r ∗
      putReqAt r o ∗ ⌜op = txn.putTxnOp o ∧ (o.ignoreValue = true → o.val = [])⌝)

/-- The `*pb.RequestOp`s `ps` hold, in order, the operations `ops` (structural since 2026-10-30;
the index form is `reqOpsAt_index`). -/
def reqOpsAt : List Loc → List TxnOp → IProp GF
  | [], [] => iprop(True)
  | p :: ps, op :: ops => iprop(reqOpAt p op ∗ reqOpsAt ps ops)
  | _, _ => iprop(False)
end

/-- **The fields of a nested transaction's `*pb.TxnRequest` `r`** (read-only; `Op.toTxnRequest`'s
result, `reqOpAt`'s nested case): its comparisons hold `cs`, its `Success` and `Failure` the
requests of `ts` and `es`. -/
def txnReqFieldsAt (r : Loc) (cs : List CmpModel) (ts es : List TxnOp) : IProp GF :=
  iprop(∃ (csl ssl fsl : GoSlice) (cps sps fps : List Loc),
    structFieldRef etcdserverpb.TxnRequest go!"Compare" r ↦□ csl ∗ csl ↦*□ cps ∗
      comparesAt cps cs ∗
    structFieldRef etcdserverpb.TxnRequest go!"Success" r ↦□ ssl ∗ ssl ↦*□ sps ∗
      reqOpsAt sps ts ∗
    structFieldRef etcdserverpb.TxnRequest go!"Failure" r ↦□ fsl ∗ fsl ↦*□ fps ∗
      reqOpsAt fps es)

/-- **The `pb.TxnRequest` value `req` of the client's memory holds the transaction `t`** (its
wire model, `txnWireOf` of the builder's; its slices read-only). -/
def txnReqAt (req : etcdserverpb.TxnRequest) (t : TxnModel) : IProp GF :=
  iprop(∃ cps sps fps : List Loc,
    req.Compare' ↦*□ cps ∗ comparesAt cps t.cmps ∗
    req.Success' ↦*□ sps ∗ reqOpsAt sps t.thenOps ∗
    req.Failure' ↦*□ fps ∗ reqOpsAt fps t.elseOps)

instance rangeReqAt_persistent (r : Loc) (o : OpFull) : Persistent (rangeReqAt (GF := GF) r o) := by
  unfold rangeReqAt; infer_instance
instance putReqAt_persistent (r : Loc) (o : OpFull) : Persistent (putReqAt (GF := GF) r o) := by
  unfold putReqAt; infer_instance
instance deleteReqAt_persistent (r : Loc) (o : OpFull) :
    Persistent (deleteReqAt (GF := GF) r o) := by
  unfold deleteReqAt; infer_instance
instance comparesAt_persistent (ps : List Loc) (ms : List CmpModel) :
    Persistent (comparesAt (GF := GF) ps ms) := by
  unfold comparesAt; infer_instance

mutual
theorem reqOpAt_persistent' (p : Loc) : ∀ op : TxnOp, Persistent (reqOpAt (GF := GF) p op)
  | .get _ => by unfold reqOpAt; infer_instance
  | .delete _ => by unfold reqOpAt; infer_instance
  | .put _ _ _ => by unfold reqOpAt; infer_instance
  | .putKeep _ _ => by unfold reqOpAt; infer_instance
  | .putIgnVal _ _ => by unfold reqOpAt; infer_instance
  | .txn cs ts es => by
    haveI : ∀ ps, Persistent (reqOpsAt (GF := GF) ps ts) := fun ps => reqOpsAt_persistent' ps ts
    haveI : ∀ ps, Persistent (reqOpsAt (GF := GF) ps es) := fun ps => reqOpsAt_persistent' ps es
    unfold reqOpAt; infer_instance

theorem reqOpsAt_persistent' :
    ∀ (ps : List Loc) (ops : List TxnOp), Persistent (reqOpsAt (GF := GF) ps ops)
  | [], [] => by unfold reqOpsAt; infer_instance
  | p :: ps, op :: ops => by
    haveI := reqOpAt_persistent' p op
    haveI := reqOpsAt_persistent' ps ops
    unfold reqOpsAt; infer_instance
  | [], _ :: _ => by unfold reqOpsAt; infer_instance
  | _ :: _, [] => by unfold reqOpsAt; infer_instance
end

instance reqOpAt_persistent (p : Loc) (op : TxnOp) : Persistent (reqOpAt (GF := GF) p op) :=
  reqOpAt_persistent' p op
instance reqOpsAt_persistent (ps : List Loc) (ops : List TxnOp) :
    Persistent (reqOpsAt (GF := GF) ps ops) := reqOpsAt_persistent' ps ops
instance txnReqFieldsAt_persistent (r : Loc) (cs : List CmpModel) (ts es : List TxnOp) :
    Persistent (txnReqFieldsAt (GF := GF) r cs ts es) := by
  unfold txnReqFieldsAt; infer_instance

/-- `reqOpAt`'s nested case through `txnReqFieldsAt`. -/
theorem reqOpAt_txn (p : Loc) (cs : List CmpModel) (ts es : List TxnOp) :
    reqOpAt (GF := GF) p (.txn cs ts es) ⊣⊢ ⌜p ≠ null⌝ ∗ ∃ (w r : Loc),
      structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestTxn.ty) #w :
          GoInterface) ∗
      structFieldRef etcdserverpb.RequestOp_RequestTxn go!"RequestTxn" w ↦□ r ∗ ⌜r ≠ null⌝ ∗
      txnReqFieldsAt r cs ts es := by
  unfold reqOpAt txnReqFieldsAt
  constructor
  · iintro ⟨%Hp, %w, %r, %csl, %ssl, %fsl, %cps, %sps, %fps, #H1, #H2, %Hr, #H3⟩
    isplitl []
    · ipureintro; exact Hp
    iexists w, r
    iframe #
    ipureintro; exact Hr
  · iintro ⟨%Hp, %w, %r, #H1, #H2, %Hr, %csl, %ssl, %fsl, %cps, %sps, %fps, #H3⟩
    isplitl []
    · ipureintro; exact Hp
    iexists w, r, csl, ssl, fsl, cps, sps, fps
    iframe #
    ipureintro; exact Hr

/-- `reqOpsAt_index`, by recursion on the lists. -/
theorem reqOpsAt_index' : ∀ (ps : List Loc) (ops : List TxnOp),
    reqOpsAt (GF := GF) ps ops ⊣⊢ ⌜ps.length = ops.length⌝ ∗
      □ ∀ (i : Nat) (p : Loc) (op : TxnOp), ⌜ps[i]? = some p⌝ -∗ ⌜ops[i]? = some op⌝ -∗
        reqOpAt p op
  | [], [] => by
    unfold reqOpsAt
    constructor
    · iintro -
      isplitl []
      · ipureintro; rfl
      imodintro
      iintro %i %p %op %h
      simp at h
    · iintro -; itrivial
  | p :: ps, op :: ops => by
    have ih := reqOpsAt_index' ps ops
    unfold reqOpsAt
    constructor
    · iintro ⟨#H0, #H1⟩
      ihave ⟨%Hl, #H2⟩ := ih.1 $$ H1
      isplitl []
      · ipureintro; simp [Hl]
      imodintro
      iintro %i %p' %op' %h1 %h2
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
        subst h1 h2; iexact H0
      | succ i =>
        simp only [List.getElem?_cons_succ] at h1 h2
        iapply H2 $$ %i %p' %op' %h1 %h2
    · iintro ⟨%Hl, #H⟩
      isplitl []
      · iapply H $$ %0 %p %op
        · ipureintro; rfl
        · ipureintro; rfl
      iapply ih.2
      isplitl []
      · ipureintro; simpa using Hl
      imodintro
      iintro %i %p' %op' %h1 %h2
      iapply H $$ %(i+1) %p' %op'
      · ipureintro; simpa using h1
      · ipureintro; simpa using h2
  | [], _ :: _ => by
    unfold reqOpsAt
    constructor
    · iintro %H; cases H
    · iintro ⟨%Hl, -⟩; simp at Hl
  | _ :: _, [] => by
    unfold reqOpsAt
    constructor
    · iintro %H; cases H
    · iintro ⟨%Hl, -⟩; simp at Hl

/-- **`reqOpsAt` by index** (its definition until 2026-10-30; `notes/txn-nested.md`, L6). -/
theorem reqOpsAt_index (ps : List Loc) (ops : List TxnOp) :
    reqOpsAt (GF := GF) ps ops ⊣⊢ ⌜ps.length = ops.length⌝ ∗
      □ ∀ (i : Nat) (p : Loc) (op : TxnOp), ⌜ps[i]? = some p⌝ -∗ ⌜ops[i]? = some op⌝ -∗
        reqOpAt p op := by
  exact reqOpsAt_index' ps ops
instance txnReqAt_persistent (req : etcdserverpb.TxnRequest) (t : TxnModel) :
    Persistent (txnReqAt (GF := GF) req t) := by
  unfold txnReqAt; infer_instance

/-- A put's `*pb.RequestOp` (`reqOpAt` of the server's put `txn.putTxnOp o`), of no value if it
ignores the value (2026-10-30: `putTxnOp` then forgets the value, which the request's bound,
`TxnOp.wireLen`, must not). -/
theorem reqOpAt_put (p w r : Loc) (o : OpFull) (hv : o.ignoreValue = true → o.val = []) :
    ⌜p ≠ null⌝ ∗
      structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestPut.ty) #w :
          GoInterface) ∗
      structFieldRef etcdserverpb.RequestOp_RequestPut go!"RequestPut" w ↦□ r ∗ putReqAt r o ⊢
    reqOpAt (GF := GF) p (txn.putTxnOp o) := by
  iintro ⟨%Hp, #Hq, #Hw, #Hr⟩
  have key : ∀ op : TxnOp, (∀ a, op ≠ .get a) → (∀ a, op ≠ .delete a) →
      (∀ a b c, op ≠ .txn a b c) → op = txn.putTxnOp o →
      reqOpAt (GF := GF) p op = iprop(⌜p ≠ null⌝ ∗ ∃ (w r : Loc) (o' : OpFull),
        structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
          (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestPut.ty) #w :
            GoInterface) ∗
        structFieldRef etcdserverpb.RequestOp_RequestPut go!"RequestPut" w ↦□ r ∗
        putReqAt r o' ∗ ⌜op = txn.putTxnOp o' ∧ (o'.ignoreValue = true → o'.val = [])⌝) := by
    intro op h1 h2 h3 _
    unfold reqOpAt
    cases op with
    | get a => exact absurd rfl (h1 a)
    | delete a => exact absurd rfl (h2 a)
    | txn a b c => exact absurd rfl (h3 a b c)
    | _ => rfl
  rw [key (txn.putTxnOp o) (by intro a; unfold txn.putTxnOp; split <;> (try split) <;> simp)
    (by intro a; unfold txn.putTxnOp; split <;> (try split) <;> simp)
    (by intro a b c; unfold txn.putTxnOp; split <;> (try split) <;> simp) rfl]
  isplitl []
  · ipureintro; exact Hp
  iexists w, r, o
  iframe #
  ipureintro; exact ⟨rfl, hv⟩

/-- The deletes of a transaction's operations, at every depth (`v3rpc.delCount`'s, over the
transaction model). -/
def delCountT : List TxnOp → Nat
  | [] => 0
  | .delete _ :: us => delCountT us + 1
  | .txn _ ts es :: us => delCountT ts + delCountT es + delCountT us
  | _ :: us => delCountT us

mutual
/-- **The deletes of the operation `op` at `p` are as decoded** (persistent): a delete's `RangeEnd`
`nil` or not empty; a nested transaction's, recursively, through its `Success` and `Failure`.
Stated over the fields' points-tos (whatever they hold), as a wand, as `v3rpc.reqOpWire` is
(`notes/txn-nested.md`, D2). -/
def delWireAtT (p : Loc) : TxnOp → IProp GF
  | .delete _ => iprop(□ ∀ (w d : Loc) (esl : GoSlice),
      structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestDeleteRange.ty) #w :
          GoInterface) -∗
      structFieldRef etcdserverpb.RequestOp_RequestDeleteRange go!"RequestDeleteRange" w ↦□ d -∗
      structFieldRef etcdserverpb.DeleteRangeRequest go!"RangeEnd" d ↦□ esl -∗
      ⌜esl = slice.nil ∨ esl.len ≠ W64 0⌝)
  | .txn _ ts es => iprop(□ ∀ (w r : Loc) (ssl fsl : GoSlice) (sps fps : List Loc),
      structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestTxn.ty) #w :
          GoInterface) -∗
      structFieldRef etcdserverpb.RequestOp_RequestTxn go!"RequestTxn" w ↦□ r -∗
      structFieldRef etcdserverpb.TxnRequest go!"Success" r ↦□ ssl -∗ ssl ↦*□ sps -∗
      structFieldRef etcdserverpb.TxnRequest go!"Failure" r ↦□ fsl -∗ fsl ↦*□ fps -∗
      delWiresAtT sps ts ∗ delWiresAtT fps es)
  | _ => iprop(True)

/-- `delWireAtT` of each operation, in order. -/
def delWiresAtT : List Loc → List TxnOp → IProp GF
  | p :: ps, op :: ops => iprop(delWireAtT p op ∗ delWiresAtT ps ops)
  | _, _ => iprop(True)
end

/-- **What the decoding gives of a transaction request's deletes** (`r`, the server's copy;
persistent): every delete's `RangeEnd`, at every depth, `nil` or not empty (protobuf-go decodes an
empty proto3 `bytes` field as `nil`, at any depth), and the deletes, at every depth, fewer than
`2 ^ 63` in each branch (the decoded copy is a tree parsed from one byte slice, each delete at least
two bytes of it): `v3rpc.txnReqWire` over the transaction model (`delWiresAtT_reqOpsWire`). Until
2026-10-30 the top-level deletes only (`notes/txn-nested.md`, D2). -/
def txnWireOk (r : Loc) (t : TxnModel) : IProp GF :=
  iprop(⌜delCountT t.thenOps < 2 ^ 63 ∧ delCountT t.elseOps < 2 ^ 63⌝ ∗
    □ ∀ (ssl fsl : GoSlice) (sps fps : List Loc),
      structFieldRef etcdserverpb.TxnRequest go!"Success" r ↦□ ssl -∗ ssl ↦*□ sps -∗
      structFieldRef etcdserverpb.TxnRequest go!"Failure" r ↦□ fsl -∗ fsl ↦*□ fps -∗
      delWiresAtT sps t.thenOps ∗ delWiresAtT fps t.elseOps)

instance txnWireOk_persistent (r : Loc) (t : TxnModel) : Persistent (txnWireOk (GF := GF) r t) := by
  unfold txnWireOk; infer_instance

/-! ## `etcdserverpb`'s sort enumerations (unit V2) -/

/-- **The protobuf enumerations' name maps** `Op.IsSortOptionValid` looks the sort order and
target up in (`etcdserverpb.RangeRequest_SortOrder_name`, `RangeRequest_SortTarget_name`:
generated `map[int32]string` literals): fixed maps whose keys are the enumerations' values, `0` to
`2` and `0` to `4`; and the error `kv.Do` returns for another sort option,
`rpctypes.ErrInvalidSortOption` (`Error(ErrGRPCInvalidSortOption)`, an `EtcdError`), a client
error that grpc's `status` accepts (`statusErrOk`). Facts of `etcdserverpb`'s and `rpctypes`' initialization, stated here as a premise of the
client's gets (the maps as the server's `v3rpc.sortNameMaps`); to be folded into the packages'
facts (`cache/v3/Base.lean`). -/
def sortNamesOk : IProp GF :=
  iprop((∃ e : GoInterface,
      globalAddr go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrInvalidSortOption ↦□ e ∗
      ⌜e ≠ GoInterface.nil ∧ clientErr e⌝ ∗ statusErrOk e ∗ errCellOk e) ∗
    (∃ (mp : Loc) (M : GMap w32 GoString),
      globalAddr go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest_SortOrder_name ↦□ mp ∗
      mp ↦$□ M ∗ ⌜∀ k : w32, (M !! k).isSome = true ↔ 0 ≤ sint.Z k ∧ sint.Z k ≤ 2⌝) ∗
    (∃ (mp : Loc) (M : GMap w32 GoString),
      globalAddr go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest_SortTarget_name ↦□ mp ∗
      mp ↦$□ M ∗ ⌜∀ k : w32, (M !! k).isSome = true ↔ 0 ≤ sint.Z k ∧ sint.Z k ≤ 4⌝))

instance sortNamesOk_persistent : Persistent (sortNamesOk (GF := GF)) := by
  unfold sortNamesOk; infer_instance

/-- `sortNamesOk` if the get has a sort option (`b`, its `sortSet`): a get without one never reads
the enumerations (`Op.IsSortOptionValid` returns at once). -/
def sortNamesIf (b : Bool) : IProp GF := if b then sortNamesOk else iprop(True)

instance sortNamesIf_persistent (b : Bool) : Persistent (sortNamesIf (GF := GF) b) := by
  unfold sortNamesIf; split <;> infer_instance

theorem sortNamesIf_false : ⊢ sortNamesIf (GF := GF) false := by
  unfold sortNamesIf; iintro; simp only [Bool.false_eq_true, ↓reduceIte]; itrivial

/-- **The error of a KV call** (persistent; D37): a client error (`clientErr`: a leaf, as
`errors.Is` and `errors.As` see it) that grpc's `status` accepts (`statusErrOk`) and that is no
caller's own `errors.New` value (`errCellOk`: an `*errorString` among the client's errors holds one
of `clientErrMsgs`; `errCellOk_ne`). What the client's KV results (`client_put_any`, ...) say of a
returned error; what a program needs to tell its own sentinel errors apart from the client's
(Kubernetes' storage test: `errors.Is(err, errDeleteRejected)` is `false` for the store's etcd
errors). -/
def kvErr (err : GoInterface) : IProp GF :=
  iprop(⌜clientErr err⌝ ∗ statusErrOk err ∗ errCellOk err)

instance kvErr_persistent (err : GoInterface) : Persistent (kvErr (GF := GF) err) := by
  unfold kvErr; infer_instance

/-- **A KV call's error is no caller's `errors.New(msg)` value** of a message not among the
client's (`clientErrMsgs`): the caller's error at `y` (whose cell holds `msg`, as Perennial's
`errors.New` leaves it, `errStrCell y msg`) differs from it; with `clientErr` (a leaf), so does
`errors.Is` (D37). -/
theorem kvErr_ne (err : GoInterface) (y : Loc) (msg : GoString)
    (hmsg : msg ∉ go_etcd_io.etcd.cache.v3.clientErrMsgs) :
    kvErr (GF := GF) err ⊢ y.[_root_.Perennial.errors.errorString, go!"s"] ↦□ msg -∗
      ⌜err ≠ interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #y⌝ := by
  unfold kvErr
  iintro ⟨-, -, #Hcl⟩ #Hy
  iapply (go_etcd_io.etcd.cache.v3.errCellOk_ne err y msg hmsg) $$ Hcl Hy

/-- **What a unary `Put` call returns** to the client (every layer's postcondition: the stub's,
the retry client's, `kv.Do`'s at its `put` field): `nil` and a response holding a message `m`
(`client.putRespMsgK`: its previous key-value's `Key` field owned, #100) with the run's knowledge `Q m`; or a
client error that grpc's `status` accepts (`statusErrOk`, unit P3a: `ContextError` passes it to
`rpctypes.Error`) and no response. `putCallOut_persist` gives the read-only `putCallOutP`. -/
def putCallOut (Q : PutRespM → IProp GF) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ m : PutRespM, client.putRespMsgK resp m ∗ Q m) ∨
    (⌜err ≠ GoInterface.nil ∧ clientErr err ∧ resp = null⌝ ∗ statusErrOk err ∗ errCellOk err))

/-- **`putCallOut` with the reply read-only** (`putRespMsg`; what it was until #100). -/
def putCallOutP (Q : PutRespM → IProp GF) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ m : PutRespM, putRespMsg resp m ∗ Q m) ∨
    (⌜err ≠ GoInterface.nil ∧ clientErr err ∧ resp = null⌝ ∗ statusErrOk err ∗ errCellOk err))

theorem putCallOut_persist (Q : PutRespM → IProp GF) (resp : Loc) (err : GoInterface) :
    putCallOut Q resp err ⊢ |==> putCallOutP Q resp err := by
  unfold putCallOut putCallOutP
  iintro (⟨%He, %m, Hm, Hq⟩ | H)
  · imod client.putRespMsgK_persist _ _ $$ Hm with #Hm
    imodintro
    ileft
    isplitl []
    · ipureintro; exact He
    iexists m
    iframe Hm Hq
  · imodintro; iright; iexact H

/-- **What a unary `Range` call returns** to the client (as `putCallOut`). -/
def rangeCallOut (Q : RangeRespM → IProp GF) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ m : RangeRespM, rangeRespMsgO resp m ∗ Q m) ∨
    (⌜err ≠ GoInterface.nil ∧ clientErr err ∧ resp = null⌝ ∗ statusErrOk err ∗ errCellOk err))

/-- **`rangeCallOut` with the reply read-only** (`rangeRespMsg`; k8s 7e-1): what a caller that does
not write the reply's key-values keeps of it (`rangeCallOut_persist`). -/
def rangeCallOutP (Q : RangeRespM → IProp GF) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ m : RangeRespM, rangeRespMsg resp m ∗ Q m) ∨
    (⌜err ≠ GoInterface.nil ∧ clientErr err ∧ resp = null⌝ ∗ statusErrOk err ∗ errCellOk err))

theorem rangeCallOut_persist (Q : RangeRespM → IProp GF) (resp : Loc) (err : GoInterface) :
    rangeCallOut Q resp err ⊢ |==> rangeCallOutP Q resp err := by
  unfold rangeCallOut rangeCallOutP
  iintro (⟨%He, %m, Hm, Hq⟩ | H)
  · imod rangeRespMsgO_persist _ _ $$ Hm with #Hm
    imodintro
    ileft
    isplitl []
    · ipureintro; exact He
    iexists m
    iframe Hm Hq
  · imodintro; iright; iexact H

/-- **What a unary `DeleteRange` call returns** (as `putCallOut`, its previous key-values' `Key` fields owned;
the vertical slice's unit V2). -/
def deleteCallOut (Q : DelRespM → IProp GF) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ m : DelRespM, client.delRespMsgK resp m ∗ Q m) ∨
    (⌜err ≠ GoInterface.nil ∧ clientErr err ∧ resp = null⌝ ∗ statusErrOk err ∗ errCellOk err))

/-- **`deleteCallOut` with the reply read-only** (`delRespMsg`; what it was until #100). -/
def deleteCallOutP (Q : DelRespM → IProp GF) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ m : DelRespM, delRespMsg resp m ∗ Q m) ∨
    (⌜err ≠ GoInterface.nil ∧ clientErr err ∧ resp = null⌝ ∗ statusErrOk err ∗ errCellOk err))

theorem deleteCallOut_persist (Q : DelRespM → IProp GF) (resp : Loc) (err : GoInterface) :
    deleteCallOut Q resp err ⊢ |==> deleteCallOutP Q resp err := by
  unfold deleteCallOut deleteCallOutP
  iintro (⟨%He, %m, Hm, Hq⟩ | H)
  · imod client.delRespMsgK_persist _ _ $$ Hm with #Hm
    imodintro
    ileft
    isplitl []
    · ipureintro; exact He
    iexists m
    iframe Hm Hq
  · imodintro; iright; iexact H

/-- **What a unary `Txn` call returns** (as `putCallOut`, its key-values' `Key` fields owned at every depth;
the vertical slice's unit V2). -/
def txnCallOut (Q : TxnRespM → IProp GF) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ m : TxnRespM, client.txnRespMsgK resp m ∗ Q m) ∨
    (⌜err ≠ GoInterface.nil ∧ clientErr err ∧ resp = null⌝ ∗ statusErrOk err ∗ errCellOk err))

/-- **`txnCallOut` with the reply read-only** (`txnRespMsg`; what it was until #100). -/
def txnCallOutP (Q : TxnRespM → IProp GF) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ m : TxnRespM, txnRespMsg resp m ∗ Q m) ∨
    (⌜err ≠ GoInterface.nil ∧ clientErr err ∧ resp = null⌝ ∗ statusErrOk err ∗ errCellOk err))

theorem txnCallOut_persist (Q : TxnRespM → IProp GF) (resp : Loc) (err : GoInterface) :
    txnCallOut Q resp err ⊢ |==> txnCallOutP Q resp err := by
  unfold txnCallOut txnCallOutP
  iintro (⟨%He, %m, Hm, Hq⟩ | H)
  · imod client.txnRespMsgK_persist _ _ $$ Hm with #Hm
    imodintro
    ileft
    isplitl []
    · ipureintro; exact He
    iexists m
    iframe Hm Hq
  · imodintro; iright; iexact H

/-! ## The KV service's messages -/

/-! ### The messages' stored forms (moved here from the `PerType*` files at phase 7 S2's
interface, 2026-11-24: a `ProtoMsg` holds its `tree`) -/

/-- **The store of a put request**: its key and value (`nil` if empty, as protobuf-go decodes
them), its lease and flags. -/
def putReqTree (o : OpFull) : VTree :=
  .strct etcdserverpb.PutRequest.ty
    [(go!"Key", go.GoType.SliceType go.byte), (go!"Value", go.GoType.SliceType go.byte),
     (go!"Lease", go.int64), (go!"PrevKv", go.bool), (go!"IgnoreValue", go.bool),
     (go!"IgnoreLease", go.bool)]
    [bytesTree go.byte o.key, bytesTree go.byte o.val, .leaf #o.leaseID, .leaf #o.base.prevKV,
     .leaf #o.ignoreValue, .leaf #o.ignoreLease]

/-- **The store of a response header** (always present: the sender's is not nil). -/
def hdrTree (h : HdrM) : VTree :=
  .ptr etcdserverpb.ResponseHeader.ty (.strct etcdserverpb.ResponseHeader.ty
    [(go!"ClusterId", go.uint64), (go!"MemberId", go.uint64), (go!"Revision", go.int64),
     (go!"RaftTerm", go.uint64), (go!"LeaderId", go.uint64)]
    [.leaf #h.clusterId, .leaf #h.memberId, .leaf #h.revision, .leaf #h.raftTerm, .leaf #h.leaderId])

/-- **The store of a key-value** (`nil` key and value if empty). -/
def kvTree (v : EtcdKv) : VTree :=
  .ptr mvccpb.KeyValue.ty (.strct mvccpb.KeyValue.ty
    [(go!"Key", go.GoType.SliceType go.byte), (go!"CreateRevision", go.int64),
     (go!"ModRevision", go.int64), (go!"Version", go.int64),
     (go!"Value", go.GoType.SliceType go.byte), (go!"Lease", go.int64)]
    [bytesTree go.byte v.key, .leaf #v.createRev, .leaf #v.modRev, .leaf #v.version,
     bytesTree go.byte v.value, .leaf #v.lease])

/-- **The store of a range response**: its header, its key-values (`nil` if none), `More`,
`Count`. -/
def rangeRespTree (m : RangeRespM) : VTree :=
  .strct etcdserverpb.RangeResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty),
     (go!"Kvs", go.GoType.SliceType (go.GoType.PointerType mvccpb.KeyValue.ty)),
     (go!"More", go.bool), (go!"Count", go.int64)]
    [hdrTree m.hdr, sliceTree (go.GoType.PointerType mvccpb.KeyValue.ty) (m.kvs.map kvTree),
     .leaf #m.more, .leaf #m.count]

/-- The type of a comparison's operand wrapper (`TargetUnion`'s dynamic type). -/
def unionTy : CmpTarget → go.GoType
  | .value => go.GoType.PointerType etcdserverpb.Compare_Value.ty
  | .version => go.GoType.PointerType etcdserverpb.Compare_Version.ty
  | .create => go.GoType.PointerType etcdserverpb.Compare_CreateRevision.ty
  | .mod => go.GoType.PointerType etcdserverpb.Compare_ModRevision.ty
  | .lease => go.GoType.PointerType etcdserverpb.Compare_Lease.ty

/-- **The store of a comparison's operand**: the target's wrapper, always allocated. -/
def unionTree (c : CmpModel) : VTree :=
  match c.target with
  | .value => .ptr etcdserverpb.Compare_Value.ty (.strct etcdserverpb.Compare_Value.ty
      [(go!"Value", go.GoType.SliceType go.byte)] [bytesTree go.byte c.val])
  | .version => .ptr etcdserverpb.Compare_Version.ty (.strct etcdserverpb.Compare_Version.ty
      [(go!"Version", go.int64)] [.leaf #c.num])
  | .create => .ptr etcdserverpb.Compare_CreateRevision.ty
      (.strct etcdserverpb.Compare_CreateRevision.ty [(go!"CreateRevision", go.int64)] [.leaf #c.num])
  | .mod => .ptr etcdserverpb.Compare_ModRevision.ty
      (.strct etcdserverpb.Compare_ModRevision.ty [(go!"ModRevision", go.int64)] [.leaf #c.num])
  | .lease => .ptr etcdserverpb.Compare_Lease.ty (.strct etcdserverpb.Compare_Lease.ty
      [(go!"Lease", go.int64)] [.leaf #c.num])

/-- **The store of a comparison** (its key and range end `nil` if empty). -/
def cmpTree (c : CmpModel) : VTree :=
  .ptr etcdserverpb.Compare.ty (.strct etcdserverpb.Compare.ty
    [(go!"Result", etcdserverpb.Compare_CompareResult.ty),
     (go!"Target", etcdserverpb.Compare_CompareTarget.ty),
     (go!"Key", go.GoType.SliceType go.byte), (go!"TargetUnion", unionTy c.target),
     (go!"RangeEnd", go.GoType.SliceType go.byte)]
    [.leaf #c.op.code, .leaf #c.target.code, bytesTree go.byte c.key, unionTree c,
     bytesTree go.byte c.rangeEnd])

/-- **The store of a get's request** (its fields read back from the get's `OpFull`). -/
def getStrct (o : OpFull) : VTree :=
  .strct etcdserverpb.RangeRequest.ty
    [(go!"Key", go.GoType.SliceType go.byte), (go!"RangeEnd", go.GoType.SliceType go.byte),
     (go!"Limit", go.int64), (go!"Revision", go.int64),
     (go!"SortOrder", etcdserverpb.RangeRequest_SortOrder.ty),
     (go!"SortTarget", etcdserverpb.RangeRequest_SortTarget.ty),
     (go!"Serializable", go.bool), (go!"KeysOnly", go.bool), (go!"CountOnly", go.bool),
     (go!"MinModRevision", go.int64), (go!"MaxModRevision", go.int64),
     (go!"MinCreateRevision", go.int64), (go!"MaxCreateRevision", go.int64)]
    [bytesTree go.byte o.key, bytesTree go.byte o.base.rangeEnd, .leaf #o.base.limit,
     .leaf #o.base.rev, .leaf #(W32 (uint.Z o.sortOrder)), .leaf #(W32 (uint.Z o.sortTarget)),
     .leaf #o.base.serializable, .leaf #o.keysOnly, .leaf #o.base.countOnly,
     .leaf #o.base.minModRev, .leaf #o.base.maxModRev, .leaf #o.base.minCreateRev,
     .leaf #o.base.maxCreateRev]

/-- **The store of a delete's request.** -/
def delStrct (o : OpFull) : VTree :=
  .strct etcdserverpb.DeleteRangeRequest.ty
    [(go!"Key", go.GoType.SliceType go.byte), (go!"RangeEnd", go.GoType.SliceType go.byte),
     (go!"PrevKv", go.bool)]
    [bytesTree go.byte o.key, bytesTree go.byte o.base.rangeEnd, .leaf #o.base.prevKV]

/-- **A put's request from the model's operation** (`putTxnOp` maps it back: `putTxnOp_putOfOp`). -/
def putOfOp : TxnOp → OpFull
  | .put k v l => txn.putOpOf k v l false false false
  | .putKeep k v => txn.putOpOf k v (W64 0) false false true
  | .putIgnVal k none => txn.putOpOf k [] (W64 0) false true true
  | .putIgnVal k (some l) => txn.putOpOf k [] l false true false
  | _ => txn.putOpOf [] [] (W64 0) false false false

/-- **A `RequestOp` whose oneof wraps (`wty`, its field `fname`) a fresh request.** -/
def wrapTree (wty : go.GoType) (fname : GoString) (innerTy : go.GoType) (inner : VTree) : VTree :=
  .ptr etcdserverpb.RequestOp.ty (.strct etcdserverpb.RequestOp.ty
    [(go!"Request", go.GoType.PointerType wty)]
    [.ptr wty (.strct wty [(fname, go.GoType.PointerType innerTy)] [inner])])

/-- **A transaction request's fields**: its comparisons, its branches' stores `tsT`, `esT`. -/
def txnStrct (cs : List CmpModel) (tsT esT : VTree) : VTree :=
  .strct etcdserverpb.TxnRequest.ty
    [(go!"Compare", go.GoType.SliceType (go.GoType.PointerType etcdserverpb.Compare.ty)),
     (go!"Success", go.GoType.SliceType (go.GoType.PointerType etcdserverpb.RequestOp.ty)),
     (go!"Failure", go.GoType.SliceType (go.GoType.PointerType etcdserverpb.RequestOp.ty))]
    [sliceTree (go.GoType.PointerType etcdserverpb.Compare.ty) (cs.map cmpTree), tsT, esT]

mutual
/-- **The store of an operation** (a nested transaction's recursively). -/
def reqOpTree : TxnOp → VTree
  | .get o => wrapTree etcdserverpb.RequestOp_RequestRange.ty go!"RequestRange"
      etcdserverpb.RangeRequest.ty (.ptr etcdserverpb.RangeRequest.ty (getStrct o))
  | .delete o => wrapTree etcdserverpb.RequestOp_RequestDeleteRange.ty go!"RequestDeleteRange"
      etcdserverpb.DeleteRangeRequest.ty (.ptr etcdserverpb.DeleteRangeRequest.ty (delStrct o))
  | .txn cs ts es => wrapTree etcdserverpb.RequestOp_RequestTxn.ty go!"RequestTxn"
      etcdserverpb.TxnRequest.ty (.ptr etcdserverpb.TxnRequest.ty (txnStrct cs
        (sliceTree (go.GoType.PointerType etcdserverpb.RequestOp.ty) (reqOpsTree ts))
        (sliceTree (go.GoType.PointerType etcdserverpb.RequestOp.ty) (reqOpsTree es))))
  | op => wrapTree etcdserverpb.RequestOp_RequestPut.ty go!"RequestPut"
      etcdserverpb.PutRequest.ty (.ptr etcdserverpb.PutRequest.ty (putReqTree (putOfOp op)))
/-- The stores of operations, in order. -/
def reqOpsTree : List TxnOp → List VTree
  | [] => []
  | op :: ops => reqOpTree op :: reqOpsTree ops
end

/-- **The store of a transaction request.** -/
def txnReqTree (t : TxnModel) : VTree :=
  txnStrct t.cmps (sliceTree (go.GoType.PointerType etcdserverpb.RequestOp.ty) (reqOpsTree t.thenOps))
    (sliceTree (go.GoType.PointerType etcdserverpb.RequestOp.ty) (reqOpsTree t.elseOps))

theorem reqOpsTree_length : ∀ ops : List TxnOp, (reqOpsTree ops).length = ops.length
  | [] => rfl
  | _ :: ops => by simp only [reqOpsTree, List.length_cons, reqOpsTree_length ops]

/-- **The store of a previous key-value** (`nil` if none). -/
def prevKvTree : Option EtcdKv → VTree
  | none => .leaf #(null : Loc)
  | some v => kvTree v

/-- **The store of a put response**: its header, its previous key-value (`nil` if none). -/
def putRespTree (m : PutRespM) : VTree :=
  .strct etcdserverpb.PutResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty),
     (go!"PrevKv", go.GoType.PointerType mvccpb.KeyValue.ty)]
    [hdrTree m.hdr, prevKvTree m.prev]

/-- **The store of a delete response**: its header, `Deleted`, its previous key-values (`nil` if
none). -/
def delRespTree (m : DelRespM) : VTree :=
  .strct etcdserverpb.DeleteRangeResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty),
     (go!"Deleted", go.int64),
     (go!"PrevKvs", go.GoType.SliceType (go.GoType.PointerType mvccpb.KeyValue.ty))]
    [hdrTree m.hdr, .leaf #m.deleted,
     sliceTree (go.GoType.PointerType mvccpb.KeyValue.ty) (m.prevs.map kvTree)]

/-- **The store of a range request** (`PerTypeTxn`'s `getStrct`: its fields read back from the
get's `OpFull`, `Key` and `RangeEnd` `nil` if empty). -/
def rangeReqTree (o : OpFull) : VTree := getStrct o

/-- **The store of a delete request** (`PerTypeTxn`'s `delStrct`). -/
def delReqTree (o : OpFull) : VTree := delStrct o

/-- **A nested response's header**: its revision only (`OpRespM`'s model; the other fields zero,
which the decoder leaves unset). -/
def revHdr (rev : w64) : HdrM :=
  { clusterId := W64 0, memberId := W64 0, revision := rev, raftTerm := W64 0, leaderId := W64 0 }

/-- **A `ResponseOp` whose oneof wraps (`wty`, its field `fname`) a fresh response.** -/
def respWrap (wty : go.GoType) (fname : GoString) (innerTy : go.GoType) (inner : VTree) : VTree :=
  .ptr etcdserverpb.ResponseOp.ty (.strct etcdserverpb.ResponseOp.ty
    [(go!"Response", go.GoType.PointerType wty)]
    [.ptr wty (.strct wty [(fname, go.GoType.PointerType innerTy)] [inner])])

/-- **A transaction response's fields**: its header, `Succeeded`, its responses' store `rsT`. -/
def txnRespStrct (hdr : HdrM) (ok : Bool) (rsT : VTree) : VTree :=
  .strct etcdserverpb.TxnResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty),
     (go!"Succeeded", go.bool),
     (go!"Responses", go.GoType.SliceType (go.GoType.PointerType etcdserverpb.ResponseOp.ty))]
    [hdrTree hdr, .leaf #ok, rsT]

mutual
/-- **The store of an operation's response** (a nested transaction's recursively). -/
def respOpTree : OpRespM → VTree
  | .range rev kvs more count => respWrap etcdserverpb.ResponseOp_ResponseRange.ty
      go!"ResponseRange" etcdserverpb.RangeResponse.ty
      (.ptr etcdserverpb.RangeResponse.ty (rangeRespTree ⟨revHdr rev, kvs, more, count⟩))
  | .put rev prev => respWrap etcdserverpb.ResponseOp_ResponsePut.ty
      go!"ResponsePut" etcdserverpb.PutResponse.ty
      (.ptr etcdserverpb.PutResponse.ty (putRespTree ⟨revHdr rev, prev⟩))
  | .delete rev n prevs => respWrap etcdserverpb.ResponseOp_ResponseDeleteRange.ty
      go!"ResponseDeleteRange" etcdserverpb.DeleteRangeResponse.ty
      (.ptr etcdserverpb.DeleteRangeResponse.ty (delRespTree ⟨revHdr rev, n, prevs⟩))
  | .txn rev ok resps => respWrap etcdserverpb.ResponseOp_ResponseTxn.ty
      go!"ResponseTxn" etcdserverpb.TxnResponse.ty
      (.ptr etcdserverpb.TxnResponse.ty (txnRespStrct (revHdr rev) ok
        (sliceTree (go.GoType.PointerType etcdserverpb.ResponseOp.ty) (respOpsTree resps))))
/-- The stores of responses, in order. -/
def respOpsTree : List OpRespM → List VTree
  | [] => []
  | m :: ms => respOpTree m :: respOpsTree ms
end

/-- **The store of a transaction response**: its header, `Succeeded`, its responses (`nil` if
none). -/
def txnRespTree (m : TxnRespM) : VTree :=
  txnRespStrct m.hdr m.succeeded
    (sliceTree (go.GoType.PointerType etcdserverpb.ResponseOp.ty) (respOpsTree m.resps))

/-- **A `*pb.PutRequest`** on the wire (see the file header). -/
def pbPutRequest : ProtoMsg GF where
  ty := etcdserverpb.PutRequest.ty
  M := OpFull
  tree := putReqTree
  send inp o := iprop(∃ (req : etcdserverpb.PutRequest) (k v : GoString), inp ↦ req ∗
    req.Key' ↦*□ k ∗ req.Value' ↦*□ v ∗ ⌜o = putReqOp req k v ∧ req.unknownFields' = slice.nil⌝)
  wireLen := opWireLen
  recv r o := txn.putRequestIsU r o
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.PutRequest))
  own l := iprop(∃ v : etcdserverpb.PutRequest, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- **A `*pb.RangeRequest`** on the wire (see the file header). Its `recv` also gives the decoded message frozen as
protobuf's own (`EtcdPb.rangeReqRoC` at some wire content: every field read-only, the hidden cells in `pbMsg`), as the
restated models of the other KV requests do (`pbPutRequestU`, ...): grpc decodes into a fresh message (`blank`) that
nothing writes after but protobuf's runtime (its size cache and `state`, atomically), so the server may print it at any
time (`EtcdServer.Range`'s slow-call warning). -/
def pbRangeRequest : ProtoMsg GF where
  ty := etcdserverpb.RangeRequest.ty
  M := OpFull
  tree := rangeReqTree
  send inp o := iprop(∃ (req : etcdserverpb.RangeRequest) (k e : GoString), inp ↦ req ∗
    req.Key' ↦*□ k ∗ req.RangeEnd' ↦*□ e ∗ ⌜o = rangeReqOp req k e ∧ req.unknownFields' = slice.nil⌝)
  wireLen := opWireLen
  recv r o := iprop(txn.rangeRequestIs r o ∗ ∃ c : EtcdPb.RangeReqC, EtcdPb.rangeReqRoC r c)
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.RangeRequest))
  own l := iprop(∃ v : etcdserverpb.RangeRequest, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- **A sender's `*pb.PutResponse` holding `m`** (#81 S6R, 2026-12-05, ledger of that date; F10): frozen
(`EtcdPb.putRespRoC`: every field read-only, the header `hdrRoC`, the previous key-value `kvRoC`; every level's
hidden cells in protobuf's invariant (`pbMsg`); every level's unknown fields `ufWire` at its schema) at a content
whose model is `m`, with a header. -/
def putRespSend (l : Loc) (m : PutRespM) : IProp GF :=
  iprop(∃ c : EtcdPb.PutRespC, EtcdPb.putRespRoC l c ∗ ⌜putRespToM c = m ∧ c.header.isSome = true⌝)

instance putRespSend_persistent (l : Loc) (m : PutRespM) : Persistent (putRespSend (GF := GF) l m) := by
  unfold putRespSend; infer_instance

/-- **A sender's `*pb.RangeResponse` holding `m`** (#81 S6R, 2026-12-05, ledger of that date; F10): frozen
(`EtcdPb.rangeRespRoC`: every field read-only, the header `hdrRoC`, the key-values `kvRoC`; every level's hidden
cells in protobuf's invariant (`pbMsg`); every level's unknown fields `ufWire` at its schema) at a content whose
model is `m`, with a header. -/
def rangeRespSend (l : Loc) (m : RangeRespM) : IProp GF :=
  iprop(∃ c : EtcdPb.RangeRespC, EtcdPb.rangeRespRoC l c ∗ ⌜rangeRespToM c = m ∧ c.header.isSome = true⌝)

instance rangeRespSend_persistent (l : Loc) (m : RangeRespM) : Persistent (rangeRespSend (GF := GF) l m) := by
  unfold rangeRespSend; infer_instance

/-- **A sender's `*pb.DeleteRangeResponse` holding `m`** (#81 S6R, 2026-12-05, ledger of that date; F10): frozen
(`EtcdPb.delRangeRespRoC`: every field read-only, the header `hdrRoC`, the previous key-values `kvRoC`; every
level's hidden cells in protobuf's invariant (`pbMsg`); every level's unknown fields `ufWire` at its schema) at a
content whose model is `m`, with a header. -/
def delRespSend (l : Loc) (m : DelRespM) : IProp GF :=
  iprop(∃ c : EtcdPb.DelRangeRespC, EtcdPb.delRangeRespRoC l c ∗ ⌜delRespToM c = m ∧ c.header.isSome = true⌝)

instance delRespSend_persistent (l : Loc) (m : DelRespM) : Persistent (delRespSend (GF := GF) l m) := by
  unfold delRespSend; infer_instance

open EtcdPb in
/-- **The encodings of a `*pb.PutResponse` holding `m`** (heap-free). -/
def putRespRepEnc : PutRespM → List w8 → Prop :=
  wireEncRel putRespToM (fun c => putRespUfValid c ∧ c.header.isSome = true) putRespEnc

/-- **A `*pb.PutResponse`** on the wire (see the file header): the sender's frozen (`putRespSend`), the receiver's
decoded copy field by field, its previous key-value's `Key` field owned (`recvOwn`, `client.putRespMsgK`; #100,
2026-12-19: protobuf-go decodes every `KeyValue` and its bytes fresh, `examples/axiomcx/respkvown`; until then the
read-only `putRespMsg` as `recv`). Until 2026-12-05 the sender's was the field-wise `putRespMsg`, which
pinned no level's unknown fields (F10, `notes/axiom-review/f10-sweep.md`; #81 S6R, ledger 2026-12-05).
For forwarding, the receiver may instead freeze this graph at the same model
at the point of receipt (see `PerTypeKVReplies`). -/
def pbPutResponse : ProtoMsg GF where
  ty := etcdserverpb.PutResponse.ty
  M := PutRespM
  tree := putRespTree
  enc := some putRespRepEnc
  send := putRespSend
  recv l _ := iprop(⌜l ≠ null⌝)
  recv_persistent _ _ := inferInstance
  recvOwn := fun l m => iprop(client.putRespMsgK l m ∧ (|={⊤}=> putRespSend l m))
  blank l := iprop(l ↦ (zero_val etcdserverpb.PutResponse))
  own l := iprop(∃ v : etcdserverpb.PutResponse, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

open EtcdPb in
/-- **The encodings of a `*pb.RangeResponse` holding `m`** (heap-free): `rangeRespEnc` of a content whose model
is `m`, with valid unknown fields at every level and a header. -/
def rangeRespRepEnc : RangeRespM → List w8 → Prop :=
  wireEncRel rangeRespToM (fun c => rangeRespUfValid c ∧ c.header.isSome = true) rangeRespEnc

/-- **A `*pb.RangeResponse`** on the wire (see the file header): the sender's frozen (`rangeRespSend`), the
receiver's decoded copy (`rangeRespRecv`, its owned `Kvs` `rangeRespKvsOwn`: the slice's cells and, since #100,
2026-12-19, each element's `Key` field; protobuf-go decodes every `KeyValue` and its bytes fresh,
`examples/axiomcx/respkvown`). Until 2026-12-05 the sender's was the
field-wise `rangeRespMsg`, which pinned no level's unknown fields (F10, `notes/axiom-review/f10-sweep.md`; #81 S6R,
ledger 2026-12-05).
For forwarding, the receiver may instead freeze this graph at the same model
at the point of receipt (see `PerTypeKVReplies`). -/
def pbRangeResponse : ProtoMsg GF where
  ty := etcdserverpb.RangeResponse.ty
  M := RangeRespM
  tree := rangeRespTree
  enc := some rangeRespRepEnc
  send := rangeRespSend
  recv := rangeRespRecv
  recv_persistent _ _ := inferInstance
  recvOwn := fun l m => iprop(rangeRespKvsOwn l m ∧ (|={⊤}=> rangeRespSend l m))
  blank l := iprop(l ↦ (zero_val etcdserverpb.RangeResponse))
  own l := iprop(∃ v : etcdserverpb.RangeResponse, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- **A `*pb.DeleteRangeRequest`** on the wire (see the file header; the server's side only: the
client's `kv.Do` does not send one in this development). -/
def pbDeleteRangeRequest : ProtoMsg GF where
  ty := etcdserverpb.DeleteRangeRequest.ty
  M := OpFull
  tree := delReqTree
  send inp o := iprop(∃ (req : etcdserverpb.DeleteRangeRequest) (k e : GoString), inp ↦ req ∗
    req.Key' ↦*□ k ∗ req.RangeEnd' ↦*□ e ∗
    ⌜o = deleteReqOp req k e ∧ req.unknownFields' = slice.nil⌝)
  wireLen := opWireLen
  recv r o := txn.deleteRangeRequestIsU r o
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.DeleteRangeRequest))
  own l := iprop(∃ v : etcdserverpb.DeleteRangeRequest, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

open EtcdPb in
/-- **The encodings of a `*pb.DeleteRangeResponse` holding `m`** (heap-free). -/
def delRespRepEnc : DelRespM → List w8 → Prop :=
  wireEncRel delRespToM (fun c => delRangeRespUfValid c ∧ c.header.isSome = true) delRangeRespEnc

/-- **A `*pb.DeleteRangeResponse`** on the wire: the sender's frozen (`delRespSend`), the receiver's decoded copy
field by field, its previous key-values' `Key` fields owned (`recvOwn`, `client.delRespMsgK`; #100, 2026-12-19,
`examples/axiomcx/respkvown`; until then the read-only `delRespMsg` as `recv`). Until 2026-12-05 the sender's was the field-wise `delRespMsg`, which pinned no
level's unknown fields (F10, `notes/axiom-review/f10-sweep.md`; #81 S6R, ledger 2026-12-05).
For forwarding, the receiver may instead freeze this graph at the same model
at the point of receipt (see `PerTypeKVReplies`). -/
def pbDeleteRangeResponse : ProtoMsg GF where
  ty := etcdserverpb.DeleteRangeResponse.ty
  M := DelRespM
  tree := delRespTree
  enc := some delRespRepEnc
  send := delRespSend
  recv l _ := iprop(⌜l ≠ null⌝)
  recv_persistent _ _ := inferInstance
  recvOwn := fun l m => iprop(client.delRespMsgK l m ∧ (|={⊤}=> delRespSend l m))
  blank l := iprop(l ↦ (zero_val etcdserverpb.DeleteRangeResponse))
  own l := iprop(∃ v : etcdserverpb.DeleteRangeResponse, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- **A `*pb.TxnRequest`** on the wire (the vertical slice's unit V2; a trusted wire model, as
`pbPutRequest`'s): a request's model is the transaction model `t` the server reads; the sender's
message is the owned struct (its own unknown fields nil) whose slices hold the comparisons and
operations of `t` frozen as protobuf's messages, with no unknown fields at any level and the old model's
content facts (`txnReqFrozenAt`: what the client's `txn.Commit` builds, frozen at birth, ledger "Txn
requests frozen at birth"; since 2026-10-30 with nested transactions, `notes/txn-nested.md`), nested
within protobuf-go's recursion limit; the decoded copy denotes the same transaction
(`txn.txnRequestIs0`: the txn package's model of the server's request, without `requestOpIs`'s wire fact, which a sender need not meet: kvscw P5) and is as protobuf decodes it
(`txnWireOk`: each delete's `RangeEnd`, at every depth, `nil` or not empty, an empty `bytes` field
being decoded as `nil`; fewer than `2 ^ 63` deletes per branch, at every depth, each at least a byte
of the message). Its `wireLen` (`txnWireLen`) bounds the encoding of every message `send` holds, each
reference counted (`pbTxnRequest_send_U`, `txnReqSize_le_wire`). Until 2026-12-05 the sender's held
plain read-only cells (`txnReqAt`) with the nested levels' unknown fields free: `recv` and the bound
were false of such a message (F10, `notes/axiom-review/f10-sweep.md`, Go-side; ledger "S6T: the Txn
request model's `send` frozen"). -/
def pbTxnRequest : ProtoMsg GF where
  ty := etcdserverpb.TxnRequest.ty
  M := TxnModel
  tree := txnReqTree
  send inp t := iprop(∃ req : etcdserverpb.TxnRequest, inp ↦ req ∗ txnReqFrozenAt req t ∗
    ⌜req.unknownFields' = slice.nil ∧ txnModelDepth t ≤ EtcdPb.pbRecursionLimit⌝)
  wireLen := txnWireLen
  recv r t := iprop(txn.txnRequestIs0U r t ∗ txnWireOk r t)
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.TxnRequest))
  own l := iprop(∃ v : etcdserverpb.TxnRequest, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- **A sender's `*pb.TxnResponse` holding `m`** (#81 S6R, 2026-12-05, ledger of that date; F10): frozen
(`EtcdPb.txnRespRoC`: every field read-only, the header `hdrRoC`, the key-values `kvRoC`, nested `ResponseOp`s
`respOpRoC`; every level's hidden cells in protobuf's invariant (`pbMsg`); every level's unknown fields `ufWire` at
its schema) at a content whose model is `m`, with a header, nested within protobuf-go's recursion limit (the strict
send clause, coordinator-E #81 7427255871). -/
def txnRespSend (l : Loc) (m : TxnRespM) : IProp GF :=
  iprop(∃ t : EtcdPb.TxnRespC, EtcdPb.txnRespRoC l t ∗
    ⌜txnRespToM t = m ∧ txnRespOkM t ∧ EtcdPb.txnRespDepth t ≤ EtcdPb.pbRecursionLimit⌝)

instance txnRespSend_persistent (l : Loc) (m : TxnRespM) : Persistent (txnRespSend (GF := GF) l m) := by
  unfold txnRespSend; infer_instance

open EtcdPb in
/-- **The encodings of a `*pb.TxnResponse` holding `m`** (heap-free): `txnRespEnc` of a content whose model
is `m`, within protobuf's recursion limit (it marshals), with valid unknown fields at every level and the
old model's facts (`txnRespOkM`). -/
def txnRespRepEnc : TxnRespM → List w8 → Prop :=
  wireEncRel txnRespToM
    (fun t => txnRespDepth t ≤ pbRecursionLimit ∧ txnRespUfOk t ∧ txnRespOkM t) txnRespEnc

/-- **A `*pb.TxnResponse`** on the wire (the vertical slice's unit V2; as `pbPutResponse`): the sender's frozen
(`txnRespSend`), the receiver's decoded copy field by field, its key-values' `Key` fields owned at every depth
(`recvOwn`, `client.txnRespMsgK`: the header, `Succeeded`, the responses, nested; #100, 2026-12-19, protobuf-go
decodes every `KeyValue` and its bytes fresh, `examples/axiomcx/respkvown`; until then the read-only `txnRespMsg` as
`recv`). Until 2026-12-05 the sender's was the field-wise `txnRespMsg`, which pinned no level's unknown fields
(F10, `notes/axiom-review/f10-sweep.md`; #81 S6R, ledger 2026-12-05).
For forwarding, the receiver may instead freeze this graph at the same model
at the point of receipt (see `PerTypeKVReplies`). -/
def pbTxnResponse : ProtoMsg GF where
  ty := etcdserverpb.TxnResponse.ty
  M := TxnRespM
  tree := txnRespTree
  enc := some txnRespRepEnc
  send := txnRespSend
  recv l _ := iprop(⌜l ≠ null⌝)
  recv_persistent _ _ := inferInstance
  recvOwn := fun l m => iprop(client.txnRespMsgK l m ∧ (|={⊤}=> txnRespSend l m))
  blank l := iprop(l ↦ (zero_val etcdserverpb.TxnResponse))
  own l := iprop(∃ v : etcdserverpb.TxnResponse, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-! What the server's log interceptor reads of a KV reply the handler returned (`EtcdPb.respLogOk`, 2026-12-28):
the frozen message. -/

open Iris.ProofMode in
theorem putRespSend_log (l : Loc) (m : PutRespM) :
    putRespSend (GF := GF) l m ⊢ EtcdPb.respLogOk
      (interface.mkOk (go.GoType.PointerType (pbPutResponse (GF := GF)).ty) #l) := by
  simp only [pbPutResponse]
  unfold putRespSend
  iintro ⟨%c, #H, -⟩
  iapply EtcdPb.respLogOk_put l c $$ H

open Iris.ProofMode in
theorem rangeRespSend_log (l : Loc) (m : RangeRespM) :
    rangeRespSend (GF := GF) l m ⊢ EtcdPb.respLogOk
      (interface.mkOk (go.GoType.PointerType (pbRangeResponse (GF := GF)).ty) #l) := by
  simp only [pbRangeResponse]
  unfold rangeRespSend
  iintro ⟨%c, #H, -⟩
  iapply EtcdPb.respLogOk_range l c $$ H

open Iris.ProofMode in
theorem deleteRespSend_log (l : Loc) (m : DelRespM) :
    delRespSend (GF := GF) l m ⊢ EtcdPb.respLogOk
      (interface.mkOk (go.GoType.PointerType (pbDeleteRangeResponse (GF := GF)).ty) #l) := by
  simp only [pbDeleteRangeResponse]
  unfold delRespSend
  iintro ⟨%c, #H, -⟩
  iapply EtcdPb.respLogOk_delete l c $$ H

open Iris.ProofMode in
theorem txnRespSend_log (l : Loc) (m : TxnRespM) :
    txnRespSend (GF := GF) l m ⊢ EtcdPb.respLogOk
      (interface.mkOk (go.GoType.PointerType (pbTxnResponse (GF := GF)).ty) #l) := by
  simp only [pbTxnResponse]
  unfold txnRespSend
  iintro ⟨%c, #H, -⟩
  iapply EtcdPb.respLogOk_txn l c $$ H

/-! ## The KV service's `Compact` (the client's `kv.Compact`, 2026-11-01) -/

/-- **A `*pb.CompactionRequest` as the wire carries it**: its revision and its `Physical` flag. -/
structure CompactReqM where
  revision : w64
  physical : Bool

/-- **A `*pb.CompactionResponse` as the wire carries it**: its header. -/
structure CompactRespM where
  hdr : HdrM

instance CompactReqM.msgCountable : Pos.Countable CompactReqM :=
  .ofInjective (fun r => Pos.Countable.encode (r.revision, r.physical))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance CompactRespM.msgCountable : Pos.Countable CompactRespM :=
  .ofInjective (fun r => Pos.Countable.encode r.hdr)
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

/-- **The `*pb.CompactionResponse` `l` holds the message `m`** (read-only, as `putRespMsg`). -/
def compactRespMsg (l : Loc) (m : CompactRespM) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ ∃ h : Loc,
    structFieldRef etcdserverpb.CompactionResponse go!"Header" l ↦□ h ∗ hdrFull h m.hdr)

instance compactRespMsg_persistent (l : Loc) (m : CompactRespM) :
    Persistent (compactRespMsg (GF := GF) l m) := by
  unfold compactRespMsg; infer_instance

/-- **The store of a compaction request**: its revision and `Physical` flag. -/
def compactReqTree (m : CompactReqM) : VTree :=
  .strct etcdserverpb.CompactionRequest.ty
    [(go!"Revision", go.int64), (go!"Physical", go.bool)]
    [.leaf #m.revision, .leaf #m.physical]

/-- **The store of a compaction response**: its header. -/
def compactRespTree (m : CompactRespM) : VTree :=
  .strct etcdserverpb.CompactionResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty)]
    [hdrTree m.hdr]

/-- **A `*pb.CompactionRequest`** on the wire: the sender's whole message (no unknown fields), at
most 13 bytes encoded (the `Revision` field's tag and varint, at most 1 + 10 bytes; `Physical`'s
tag and byte, 2); the receiver owns the decoded message (`EtcdServer.Compact` hands it to the
raft proposal: `compactReqIs`), its unknown fields' bytes included (F1's fix). -/
def pbCompactionRequest : ProtoMsg GF where
  ty := etcdserverpb.CompactionRequest.ty
  M := CompactReqM
  tree := compactReqTree
  send inp o := iprop(∃ req : etcdserverpb.CompactionRequest, inp ↦ req ∗
    ⌜o = ⟨req.Revision', req.Physical'⟩ ∧ req.unknownFields' = slice.nil⌝)
  wireLen _ := 13
  recv _ _ := iprop(True)
  recv_persistent _ _ := inferInstance
  recvOwn r o := iprop(∃ req : etcdserverpb.CompactionRequest, r ↦ req ∗
    ⌜o = ⟨req.Revision', req.Physical'⟩⌝ ∗ ∃ (du : DFrac) (u : List w8), req.unknownFields' ↦*{du} u)
  blank l := iprop(l ↦ (zero_val etcdserverpb.CompactionRequest))
  own l := iprop(∃ v : etcdserverpb.CompactionRequest, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- **A `*pb.CompactionResponse`'s model, read off its content**: its header (#81 K-a2's, moved here at S6R,
2026-12-05). -/
def compactRespToM (c : EtcdPb.CompactRespC) : CompactRespM := ⟨optHdrM c.header⟩

/-- **A sender's `*pb.CompactionResponse` holding `m`** (#81 S6R, 2026-12-05, ledger of that date; F10): frozen
(`EtcdPb.compactRespRoC`: every field read-only, the header `hdrRoC`; every level's hidden cells in protobuf's
invariant (`pbMsg`); every level's unknown fields `ufWire` at its schema) at a content whose model is `m`, with a
header. -/
def compactRespSend (l : Loc) (m : CompactRespM) : IProp GF :=
  iprop(∃ c : EtcdPb.CompactRespC, EtcdPb.compactRespRoC l c ∗ ⌜compactRespToM c = m ∧ c.header.isSome = true⌝)

instance compactRespSend_persistent (l : Loc) (m : CompactRespM) :
    Persistent (compactRespSend (GF := GF) l m) := by
  unfold compactRespSend; infer_instance

open EtcdPb in
/-- **The encodings of a `*pb.CompactionResponse` holding `m`** (heap-free): `compactRespEnc` of a content whose model is
`m`, with valid unknown fields and a header. -/
def compactRespRepEnc : CompactRespM → List w8 → Prop :=
  wireEncRel compactRespToM (fun c => compactRespUfValid c ∧ c.header.isSome = true) compactRespEnc

/-- **A `*pb.CompactionResponse`** on the wire: the sender's frozen (`compactRespSend`), the receiver's copy
frozen too, giving the ordinary view (`compactRespMsg`) by projection. Until 2026-12-05 the sender's was the field-wise `compactRespMsg`, which pinned no
level's unknown fields (F10, `notes/axiom-review/f10-sweep.md`; #81 S6R, ledger 2026-12-05). -/
def pbCompactionResponse : ProtoMsg GF where
  ty := etcdserverpb.CompactionResponse.ty
  M := CompactRespM
  tree := compactRespTree
  enc := some compactRespRepEnc
  send := compactRespSend
  recv := compactRespSend
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.CompactionResponse))
  own l := iprop(∃ v : etcdserverpb.CompactionResponse, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- **What a unary `Compact` call returns** to the client (as `putCallOut`). -/
def compactCallOut (Q : CompactRespM → IProp GF) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ m : CompactRespM, compactRespMsg resp m ∗ Q m) ∨
    (⌜err ≠ GoInterface.nil ∧ clientErr err ∧ resp = null⌝ ∗ statusErrOk err ∗ errCellOk err))

/-! ## Call options -/

/-- **A `retryOption`'s closure** `f` writes only the interceptor's `options`' `retryPolicy`
(`withRepeatablePolicy`'s). -/
def retryApplyOk (f : GoFunc) : IProp GF :=
  iprop(∀ (o : Loc) (p : go_etcd_io.etcd.client.v3.retryPolicy),
    {{ structFieldRef go_etcd_io.etcd.client.v3.options go!"retryPolicy" o ↦ p }}
      (App (Val #f) (Val #o))
    {{ RET #(); ∃ p' : go_etcd_io.etcd.client.v3.retryPolicy,
        structFieldRef go_etcd_io.etcd.client.v3.options go!"retryPolicy" o ↦ p' }})

instance retryApplyOk_persistent (f : GoFunc) : Persistent (retryApplyOk (GF := GF) f) := by
  unfold retryApplyOk; infer_instance

/-- **A call option the client passes** (persistent; see the file header). -/
def callOptOk (v : GoInterface) : IProp GF :=
  iprop(⌜∃ (t : go.GoType) (x : val), v = interface.mkOk t x ∧ t ∈ grpcScalarOptTys⌝ ∨
    ∃ ro : go_etcd_io.etcd.client.v3.retryOption,
      ⌜v = interface.mkOk go_etcd_io.etcd.client.v3.retryOption.ty #ro⌝ ∗
      retryApplyOk ro.applyFunc')

instance callOptOk_persistent (v : GoInterface) : Persistent (callOptOk (GF := GF) v) := by
  unfold callOptOk; infer_instance

/-- Every call option of `vs` is one the client passes. -/
def callOptsOk (vs : List GoInterface) : IProp GF := iprop([∗list] v ∈ vs, callOptOk v)

instance callOptsOk_persistent (vs : List GoInterface) : Persistent (callOptsOk (GF := GF) vs) := by
  unfold callOptsOk; infer_instance

theorem callOptsOk_app (vs ws : List GoInterface) :
    callOptsOk (GF := GF) vs ∗ callOptsOk ws ⊢ callOptsOk (vs ++ ws) := by
  unfold callOptsOk
  iintro ⟨H1, H2⟩
  iapply BigSepL.bigSepL_append.2
  isplitl [H1]
  · iexact H1
  · iexact H2

/-- **A call option holding only scalars, or a `retryOption` whose closure meets `A`** (phase7-
s3-interceptor, 2026-11-26): `callOptOk` at `A := retryApplyOk`; what `filterCallOptions` splits, for
the unary interceptor's options and the stream interceptor's (whose retry options build options,
`optApplyOk`). -/
def callOptOkA (A : GoFunc → IProp GF) (v : GoInterface) : IProp GF :=
  iprop(⌜∃ (t : go.GoType) (x : val), v = interface.mkOk t x ∧ t ∈ grpcScalarOptTys⌝ ∨
    ∃ ro : go_etcd_io.etcd.client.v3.retryOption,
      ⌜v = interface.mkOk go_etcd_io.etcd.client.v3.retryOption.ty #ro⌝ ∗ A ro.applyFunc')

instance callOptOkA_persistent (A : GoFunc → IProp GF) [hA : ∀ f, Persistent (A f)]
    (v : GoInterface) : Persistent (callOptOkA A v) := by
  unfold callOptOkA; infer_instance

open Iris.ProofMode in
theorem callOptsOk_A (vs : List GoInterface) :
    callOptsOk (GF := GF) vs ⊢ [∗list] v ∈ vs, callOptOkA retryApplyOk v := by
  unfold callOptsOk callOptOkA callOptOk
  iintro H
  iexact H

theorem callOptsOk_singleton (v : GoInterface) : callOptOk (GF := GF) v ⊢ callOptsOk [v] := by
  unfold callOptsOk
  iintro H
  iapply BigSepL.bigSepL_singleton.2
  iexact H

/-! ## The client's retry options (moved from `InvRetry.lean`, phase7-s3-interceptor: `etcdConnStream`
states etcd's stream interceptor's contract over them) -/

/-- **A backoff function that returns, lent a level-0 thread token** (persistent;
prove-ps2-clientrdlock, 2026-11-24, decision 1b): `backoffOk`'s, given and giving back the caller's
`levelTok 0` (the client's `roundRobinQuorumBackoff` reads `c.Endpoints()`, a reader slot of
`epMu`). Every `backoffOk` function is one (`backoffOkT_of`). -/
def backoffOkT (bf : GoFunc) : IProp GF :=
  iprop(□ ∀ (a : w64) (Φ : val → IProp GF), levelTok 0 -∗ ▷ (∀ d : w64, levelTok 0 -∗ Φ #d) -∗
    WP (App (Val #bf) (Val #a)) {{ Φ }})

instance backoffOkT_persistent (bf : GoFunc) : Persistent (backoffOkT (GF := GF) bf) := by
  unfold backoffOkT; infer_instance

/-- **The interceptor's options value** `ov`: its backoff function returns, lent the caller's
`levelTok 0` (`backoffOkT`, since 2026-11-24). -/
def optionsOk (ov : go_etcd_io.etcd.client.v3.options) : IProp GF := backoffOkT ov.backoffFunc'

instance optionsOk_persistent (ov : go_etcd_io.etcd.client.v3.options) :
    Persistent (optionsOk (GF := GF) ov) := by
  unfold optionsOk; infer_instance

/-- **A `retryOption`'s closure `f` building options** (persistent): it writes the options it is
given, keeping `optionsOk` (the dial's `withMax`, `withBackoff`; a call's `retryApplyOk`). -/
def optApplyOk (f : GoFunc) : IProp GF :=
  iprop(□ ∀ (o : Loc) (ov : go_etcd_io.etcd.client.v3.options),
    {{ o ↦ ov ∗ optionsOk ov }}
      (App (Val #f) (Val #o))
    {{ RET #(); ∃ ov' : go_etcd_io.etcd.client.v3.options, o ↦ ov' ∗ optionsOk ov' }})

instance optApplyOk_persistent (f : GoFunc) : Persistent (optApplyOk (GF := GF) f) := by
  unfold optApplyOk; infer_instance

/-- **A call option the client passes to a stream** (persistent; item 1, the client lease,
2026-10-18): one it passes to a unary call (`callOptOk`), or a `retryOption` whose closure builds
the interceptor's options (`optApplyOk`: the lessor's `withMax(0)`). The stream interceptor applies
the retry options to a copy of its own options and, for a client stream, either retries nothing
(`max` stays `0`) or fails with `Unimplemented` (`retry_interceptor.go`, `NewStream`'s axiom). -/
def streamCallOptOk (v : GoInterface) : IProp GF :=
  iprop(callOptOk v ∨ ∃ ro : go_etcd_io.etcd.client.v3.retryOption,
    ⌜v = interface.mkOk go_etcd_io.etcd.client.v3.retryOption.ty #ro⌝ ∗ optApplyOk ro.applyFunc')

instance streamCallOptOk_persistent (v : GoInterface) :
    Persistent (streamCallOptOk (GF := GF) v) := by
  unfold streamCallOptOk; infer_instance

/-- Every call option of `vs` is one the client passes to a stream. -/
def streamCallOptsOk (vs : List GoInterface) : IProp GF := iprop([∗list] v ∈ vs, streamCallOptOk v)

instance streamCallOptsOk_persistent (vs : List GoInterface) :
    Persistent (streamCallOptsOk (GF := GF) vs) := by
  unfold streamCallOptsOk; infer_instance

/-! ## The connection -/

/-- **What etcd's interceptors' `withVersion` does to a caller's outgoing metadata** (pure): it sets
`client-api-version` to some value (`withVersion.spec`). The relation of etcd's stream interceptor
(`etcdStreamIcOk`). -/
def etcdVersionMd (om om' : GrpcMd) : Prop :=
  ∃ v : GoString, om' = metadata.mdSet om go!"client-api-version" [v]

/-- **An attempt of a call on an etcd client's connection `conn` with a context whose outgoing
metadata is `m` reaches a handler that sees the metadata `md`** (the auth plan's E3zc; over the
metadata since G2): the retry interceptor sends
every attempt on `withVersion(ctx)`, a context whose outgoing metadata is `ctx`'s with the API
version's key set (`withVersion.spec`), and grpc's attempt on it delivers `md`
(`grpcAttemptMd`). (errdesc stage 1, 2026-11-20) Over metadata values only: `withVersion`'s context's
metadata is `mdSet m …` (until then a context `c` with that pure `metadata.outgoingOf c`). Until
errdesc stage 1 it took a context; the statements relate the context's outgoing metadata `om` to it by
`metadata.outMD ci om`. An `IProp` (persistent), over `grpcAttemptMd`. (grpc-trusted-T, T7,
2026-11-24) Stated as gRPC's `streamAttemptMd` at etcd's relation (`etcdVersionMd`), what
`ClientConn.NewStream` gives on a connection whose stream interceptor is etcd's. -/
def clientAttemptMd (conn : Loc) (om md : GrpcMd) : IProp GF :=
  streamAttemptMd conn etcdVersionMd om md

instance clientAttemptMd_persistent (conn : Loc) (om md : GrpcMd) :
    Persistent (clientAttemptMd (GF := GF) conn om md) := by
  unfold clientAttemptMd; infer_instance

/-- `clientAttemptMd` is gRPC's `streamAttemptMd` at etcd's relation (by definition). -/
theorem clientAttemptMd_eq (conn : Loc) (om md : GrpcMd) :
    clientAttemptMd (GF := GF) conn om md = streamAttemptMd conn etcdVersionMd om md := rfl

/-- **Call options holding only scalars** (D29): no retry option among them (the client's own
call options, `defaultCallOpts` and the message-size options; a write's). -/
def scalarOpts (vs : List GoInterface) : Prop :=
  ∀ v ∈ vs, ∃ (t : go.GoType) (x : val), v = interface.mkOk t x ∧ t ∈ grpcScalarOptTys

/-- **etcd's stream interceptor's contract** (persistent; phase7-s3-interceptor, 2026-11-26): grpc's
`streamIcOk` at the client's stream call options (`streamCallOptsOk`), the connection's resource
(`clientRes`, a level-0 thread token) and `withVersion`'s relation (`etcdVersionMd`): what
`Client.streamClientInterceptor` returns, once the client is ready (`etcdStreamIcOkG`). (#101 item 7,
2026-12-21) It also takes a server-streaming descriptor at call options that are all grpc's scalar
options (`scalarOpts`: no `retryOption`, so the interceptor's own options, `max = 0`, apply and it
returns grpc's stream as it is). -/
def etcdStreamIcOk (si : GoFunc) : IProp GF :=
  streamIcOk streamCallOptsOk clientRes etcdVersionMd si scalarOpts

instance etcdStreamIcOk_persistent (si : GoFunc) : Persistent (etcdStreamIcOk (GF := GF) si) := by
  unfold etcdStreamIcOk; infer_instance

/-- **The connection `conn` was dialed with etcd's stream interceptor** (persistent; grpc-trusted-T,
T7, 2026-11-24): its options (`grpcConnOpts`, `grpc.NewClient`'s post) have a stream interceptor `si`
meeting etcd's contract (`etcdStreamIcOk`; since phase7-s3-interceptor, 2026-11-26: until then the
pure `streamMdOk … etcdVersionMd`, over an axiomatized property). What `etcdNewStream` states an etcd
stream's attempt metadata as `clientAttemptMd` from; the client's readiness (`clientReady`) gives it. -/
def etcdConnStream (conn : Loc) : IProp GF :=
  iprop(∃ (d : GrpcConnOpts) (si : GoFunc), grpcConnOpts conn d ∗ ⌜d.streamIc = some si⌝ ∗
    etcdStreamIcOk si)

instance etcdConnStream_persistent (conn : Loc) : Persistent (etcdConnStream (GF := GF) conn) := by
  unfold etcdConnStream; infer_instance

/-- **An etcd client's connection to `addrs` for its streams** (persistent; grpc-trusted-T, T7): grpc's
connection with the unary interceptors `ics` and no default call options, dialed with etcd's stream
interceptor (`etcdConnStream`). What the `Watch` stub takes. -/
def etcdWatchConn (conn : Loc) (addrs : List GoString) (ics : List GoFunc) : IProp GF :=
  iprop(grpcConn conn addrs ics [] clientRes ∗ etcdConnStream conn)

instance etcdWatchConn_persistent (conn : Loc) (addrs : List GoString) (ics : List GoFunc) :
    Persistent (etcdWatchConn (GF := GF) conn addrs ics) := by
  unfold etcdWatchConn; infer_instance

/-- **A call's precondition at every attempt** (the auth plan's E3zc): the metadata-indexed `Spec`'s
for the request `m` and the caller's `Φ`, at every metadata an attempt of the call on `conn` with
a context whose outgoing metadata is `om` may deliver (`clientAttemptMd`; errdesc stage 1, 2026-11-20:
until then indexed by the context, through the pure `metadata.outgoingOf ctx`; the contracts that take
it relate `om` to their context by `metadata.outMD ctx om`). At a plain spec (`GrpcSpec.md`) it is the
spec's (`attemptPre_md`). The error outcome `Ψe` (k8s 7e-1: what the caller asks of a failed attempt's
description, `ifcErrOut`) is `fun _ => True` by default, for the callers that ask none. -/
def attemptPre {Req Rep : ProtoMsg GF} (conn : Loc) (om : GrpcMd) (Spec : GrpcSpecMd Req Rep)
    (m : Req.M) (Φ : Rep.M → IProp GF) (Ψe : GoString → IProp GF := fun _ => iprop(True)) :
    IProp GF :=
  iprop(∀ md, clientAttemptMd conn om md -∗ Spec md m Φ Ψe)

/-- A plain spec's precondition is one at every attempt. -/
theorem attemptPre_md {Req Rep : ProtoMsg GF} (conn : Loc) (om : GrpcMd)
    (Spec : GrpcSpec Req Rep) (m : Req.M) (Φ : Rep.M → IProp GF) :
    Spec m Φ ⊢ attemptPre conn om (GrpcSpec.md Spec) m Φ := by
  iintro H
  unfold attemptPre
  iintro %md -
  simp only [GrpcSpec.md]
  isplitl [H]
  · iexact H
  · imodintro
    iintro %_
    itrivial

/-- The precondition at every attempt gives the attempt contract's, on `withVersion(ctx)`'s
context (`withVersion.spec`'s outgoing metadata `mdSet om …`). -/
theorem attemptPre_attempt {Req Rep : ProtoMsg GF} (conn : Loc) (om : GrpcMd) (v : GoString)
    (Spec : GrpcSpecMd Req Rep) (m : Req.M) (Φ : Rep.M → IProp GF) (Ψe : GoString → IProp GF) :
    attemptPre conn om Spec m Φ Ψe ⊢
      ∀ md, grpcAttemptMd conn (metadata.mdSet om go!"client-api-version" [v]) md -∗
        Spec md m Φ Ψe := by
  iintro H %md #h
  unfold attemptPre
  iapply H
  unfold clientAttemptMd streamAttemptMd
  iexists metadata.mdSet om go!"client-api-version" [v]
  isplitr
  · ipureintro; exact ⟨v, rfl⟩
  iexact h

/-- **No endpoint of `addr` answers `method` with a refusal** (persistent; D29; stage B′,
2026-11-28): every endpoint serves `method` at a flagged entry (`isGrpcRpcsNR`), so the attempt
contract (`grpcInvokerOk`) excludes a refusal. (Until 2026-12-17, #92, also a disjunct of refusal-free
endpoints, the in-process members' certificate.) -/
def noRefusalFor (method : GoString) (addr : List GoString) : IProp GF :=
  iprop(isGrpcRpcsNR addr method)

instance noRefusalFor_persistent (method : GoString) (addr : List GoString) :
    Persistent (noRefusalFor (GF := GF) method addr) := by
  unfold noRefusalFor; infer_instance

/-- **The retry interceptor's error outcome** (k8s 7e-1): the caller's `Ψe` at a returned error's
description when it is a handler's (`handlerDescs`), for a KV method that no endpoint refuses
(`noRefusalFor`: the method's entries flagged as never refusing, `isGrpcRpcsNR`, since K8-51; the token refresh, whose error is not an attempt's, follows
only a refusal). The
error is then the last attempt's (a wait's error is a context error's, never a handler's
description: `waitRetryBackoff.spec`), with the invoker's outcome (`grpcInvokerOk`). -/
def ifcErrOut (method : GoString) (addr : List GoString) (Ψe : GoString → IProp GF)
    (err : GoInterface) : IProp GF :=
  iprop(∃ d : GoString, go_etcd_io.etcd.cache.v3.descIs err d ∗
    (⌜kvMethod method⌝ -∗ noRefusalFor method addr -∗ ⌜d ∈ handlerDescs⌝ -∗ Ψe d))

theorem ifcErrOut_intro (method : GoString) (addr : List GoString) (Ψe : GoString → IProp GF)
    (err : GoInterface) (d : GoString) :
    go_etcd_io.etcd.cache.v3.descIs (GF := GF) err d ⊢
      (⌜kvMethod method⌝ -∗ noRefusalFor method addr -∗ ⌜d ∈ handlerDescs⌝ -∗ Ψe d) -∗
      ifcErrOut method addr Ψe err := by
  iintro #Hd H
  unfold ifcErrOut
  iexists d
  iframe Hd H

theorem ifcErrOut_notin (method : GoString) (addr : List GoString) (Ψe : GoString → IProp GF)
    (err : GoInterface) : notHandlerErr (GF := GF) err ⊢ ifcErrOut method addr Ψe err := by
  unfold notHandlerErr go_etcd_io.etcd.cache.v3.notDescIn ifcErrOut
  iintro ⟨-, %d, #Hd, %hd⟩
  iexists d
  iframe Hd
  iintro - - %hm
  exact absurd hm hd

theorem ifcErrOut_of_attempt (method : GoString) (addr : List GoString) (Ψe : GoString → IProp GF)
    (err : GoInterface) (d : GoString) :
    go_etcd_io.etcd.cache.v3.descIs (GF := GF) err d ⊢
      (⌜d ∈ handlerDescs⌝ -∗ Ψe d) -∗ ifcErrOut method addr Ψe err := by
  iintro #Hd H
  unfold ifcErrOut
  iexists d
  iframe Hd
  iintro - - %hm
  iapply H
  ipureintro; exact hm

theorem ifcErrOut_absurd (method : GoString) (addr : List GoString) (Ψe : GoString → IProp GF)
    (err : GoInterface) :
    go_etcd_io.etcd.cache.v3.statusErrOk (GF := GF) err ⊢
      (⌜kvMethod method⌝ -∗ noRefusalFor method addr -∗ ⌜False⌝) -∗ ifcErrOut method addr Ψe err := by
  iintro #Hs H
  ihave ⟨%d, #Hd⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_descIs _ $$ Hs
  unfold ifcErrOut
  iexists d
  iframe Hd
  iintro %hk #Hn
  ihave %hf := H $$ %hk Hn
  exact hf.elim

/-- **The caller's error outcome at the descriptions no token refresh has** (#101 item 6, 2026-12-21; the denial and the empty
user since 2026-12-22), for every method: the error has a description, and at one of `directDescs` the caller's `Ψe`. An
attempt's error with that description is the handler's; the token refresh's never has it (`notRefreshDesc`). -/
def directOut (Ψe : GoString → IProp GF) (err : GoInterface) : IProp GF :=
  iprop(∃ d : GoString, go_etcd_io.etcd.cache.v3.descIs err d ∗ (⌜d ∈ directDescs⌝ -∗ Ψe d))

/-- **The retry interceptor's error outcome, with the direct one** (#101 item 6): at one description, either `ifcErrOut`'s or
`directOut`'s (`ifcErrOutA_out`, `ifcErrOutA_direct`), from the one `Ψe`. -/
def ifcErrOutA (method : GoString) (addr : List GoString) (Ψe : GoString → IProp GF)
    (err : GoInterface) : IProp GF :=
  iprop(∃ d : GoString, go_etcd_io.etcd.cache.v3.descIs err d ∗
    ((⌜kvMethod method⌝ -∗ noRefusalFor method addr -∗ ⌜d ∈ handlerDescs⌝ -∗ Ψe d) ∧
      (⌜d ∈ directDescs⌝ -∗ Ψe d)))

theorem ifcErrOutA_out (method : GoString) (addr : List GoString) (Ψe : GoString → IProp GF)
    (err : GoInterface) : ifcErrOutA (GF := GF) method addr Ψe err ⊢ ifcErrOut method addr Ψe err := by
  unfold ifcErrOutA ifcErrOut
  iintro ⟨%d, #Hd, H, -⟩
  iexists d
  iframe Hd H

theorem ifcErrOutA_direct (method : GoString) (addr : List GoString) (Ψe : GoString → IProp GF)
    (err : GoInterface) : ifcErrOutA (GF := GF) method addr Ψe err ⊢ directOut Ψe err := by
  unfold ifcErrOutA directOut
  iintro ⟨%d, #Hd, -, H⟩
  iexists d
  iframe Hd H

theorem ifcErrOutA_intro (method : GoString) (addr : List GoString) (Ψe : GoString → IProp GF)
    (err : GoInterface) (d : GoString) :
    go_etcd_io.etcd.cache.v3.descIs (GF := GF) err d ⊢
      ((⌜kvMethod method⌝ -∗ noRefusalFor method addr -∗ ⌜d ∈ handlerDescs⌝ -∗ Ψe d) ∧
        (⌜d ∈ directDescs⌝ -∗ Ψe d)) -∗
      ifcErrOutA method addr Ψe err := by
  iintro #Hd H
  unfold ifcErrOutA
  iexists d
  iframe Hd H

theorem directDescs_handler {d : GoString} (h : d ∈ directDescs) : d ∈ handlerDescs := by
  revert d; decide

theorem ifcErrOutA_of_attempt (method : GoString) (addr : List GoString) (Ψe : GoString → IProp GF)
    (err : GoInterface) (d : GoString) :
    go_etcd_io.etcd.cache.v3.descIs (GF := GF) err d ⊢
      (⌜d ∈ handlerDescs⌝ -∗ Ψe d) -∗ ifcErrOutA method addr Ψe err := by
  iintro #Hd H
  iapply (ifcErrOutA_intro method addr Ψe err d) $$ Hd
  isplit
  · iintro - - %h
    iapply H
    ipureintro; exact h
  · iintro %h
    iapply H
    ipureintro; exact directDescs_handler h

theorem ifcErrOutA_notin (method : GoString) (addr : List GoString) (Ψe : GoString → IProp GF)
    (err : GoInterface) : notHandlerErr (GF := GF) err ⊢ ifcErrOutA method addr Ψe err := by
  unfold notHandlerErr go_etcd_io.etcd.cache.v3.notDescIn
  iintro ⟨-, %d, #Hd, %hd⟩
  iapply (ifcErrOutA_of_attempt method addr Ψe err d) $$ Hd
  iintro %h
  exact absurd h hd

/-- The token refresh's error: it follows a refusal, and has none of `directDescs`. -/
theorem ifcErrOutA_refresh (method : GoString) (addr : List GoString) (Ψe : GoString → IProp GF)
    (err : GoInterface) (hne : err ≠ GoInterface.nil) :
    notRefreshDesc (GF := GF) err ⊢
      (⌜kvMethod method⌝ -∗ noRefusalFor method addr -∗ ⌜False⌝) -∗ ifcErrOutA method addr Ψe err := by
  iintro #Hn H
  iunfold notRefreshDesc at Hn
  ihave ⟨%d, #Hd, %hd⟩ := Hn $$ %hne
  iapply (ifcErrOutA_intro method addr Ψe err d) $$ Hd
  isplit
  · iintro %hk #Hnr
    ihave %hf := H $$ %hk Hnr
    exact hf.elim
  · iintro %h
    exact absurd h hd

/-- **The client's retry interceptor's contract** (persistent; unit P3a: what
`Client.unaryClientInterceptor` returns, `Client__unaryClientInterceptor.lean`): called on a
connection to `addr` (`grpcConn`, any interceptors) with an invoker making one attempt
(`grpcInvokerOk`), for a method registered at `addr` with the metadata-indexed `Spec`
(`isGrpcRpcsMd`; since 2026-10-28, the auth plan's E3zc: a plain spec is `GrpcSpec.md`), the
request `inp` (`Req.send`, given back), a zero reply `out` (`Rep.blank`), the client's call options
(`callOptsOk`) and the caller's `□ ▷ attemptPre conn om Spec m Φ` (at the context's outgoing
metadata `om`, `metadata.outMD ctx om`; persistent: the request may be
delivered several times, the attempts; at every metadata an attempt may deliver, `clientAttemptMd`),
for a request whose encoding is below `grpcMsgMax` (`Req.wireLen`, since 2026-10-30: the attempt
contract's premise, `grpcInvokerOk`), it returns
* `nil`: an attempt succeeded, the last one (the loop returns at the first `nil`), and `out` holds
  its reply's copy of a response (`Rep.recv out m'`) with its run's `Φ m'`; other attempts may
  have run the handler: an attempt that failed with a gRPC `Canceled` or `DeadlineExceeded` while
  `ctx` is not done is retried whatever the method (`nonissues/etcd-client-retry-put-ctx-error.md`);
* an error: a client error (`clientErr`) that grpc's `status` accepts (`statusErrOk`), with the
  caller's error outcome `Ψe` at a handler's description (`ifcErrOut`, k8s 7e-1; `ifcErrOutA` with the
  direct one, #101 item 6); nothing else
  about whether, or how often, the handler ran, nor about `out`.

The caller lends it a level-0 thread token (`levelTok 0`, given back; prove-ps2-clientrdlock,
2026-11-24, decision 1b), the connection's resource (`clientRes`): it lends it to each attempt
(`grpcInvokerOk`, for the per-RPC credentials) and to `Endpoints` (`isSafeRetry`, the backoff). -/
def etcdInterceptorOk (ic : GoFunc) : IProp GF :=
  iprop(□ ∀ (conn : Loc) (addr : List GoString) (ics : List GoFunc) (dopts : List GoInterface)
      (inv : GoFunc) (method : GoString) (Req Rep : ProtoMsgT GF)
      (_ : grpcReqOk Req) (_ : grpcRepOk Rep)
      (Spec : GrpcSpecMd Req.toProtoMsg Rep.toProtoMsg)
      (m : Req.M) (Φ : Rep.M → IProp GF) (Ψe : GoString → IProp GF) (ctx : GoInterfaceOk)
      (cd : context.ContextDesc (IProp GF)) (om : GrpcMd) (inp out : Loc) (opts : GoSlice)
      (vs : List GoInterface),
    {{ levelTok 0 ∗ grpcConn conn addr ics dopts clientRes ∗ grpcInvokerOk conn addr clientRes inv ∗ isGrpcRpcsMd addr method Spec ∗
        □ ▷ attemptPre conn om Spec m Φ Ψe ∗ ctxOk ctx cd ∗ metadata.outMD ctx om ∗ Req.send inp m ∗ Rep.blank out ∗
        opts ↦*□ vs ∗ callOptsOk vs ∗ ⌜Req.wireLen m < grpcMsgMax⌝ }}
      (interceptorCall ic #(GoInterface.ok ctx) #method
        #(interface.mkOk (go.GoType.PointerType Req.ty) #inp : GoInterface)
        #(interface.mkOk (go.GoType.PointerType Rep.ty) #out : GoInterface) #conn inv #opts)
    {{ (err : GoInterface), RET #err; levelTok 0 ∗ Req.send inp m ∗
        ((⌜err = GoInterface.nil⌝ ∗ ∃ m' : Rep.M, Rep.recv out m' ∗ Rep.recvOwn out m' ∗ Φ m') ∨
          (⌜err ≠ GoInterface.nil ∧ clientErr err⌝ ∗ statusErrOk err ∗ errCellOk err ∗
            ifcErrOutA method addr Ψe err)) }})

instance etcdInterceptorOk_persistent (ic : GoFunc) : Persistent (etcdInterceptorOk (GF := GF) ic) := by
  unfold etcdInterceptorOk; infer_instance

/-- **The attempt modes of the retry interceptor's contract**: any number of attempts (a
persistent precondition), or a write that is never retried (D29: a refusal-free connection and
no retry option, so the call's policy is the default `nonRepeatable`, which the interceptor
retries only after a refusal), or (`refund`, #101 item 6, 2026-12-22) any call with no retry option,
whatever the retry bound, for a caller that gets its precondition back from a refusal: such a call is sent
again only after a refusal (`refusalDescs`: `shouldRefreshToken`, the learner's and the old balancer's in
`isSafeRetry`), a context error being returned (the fork's `8a24be2a3`). -/
inductive AttemptMode where
  | any
  | write
  | refund
  deriving DecidableEq

/-- **No endpoint of `addr` answers a write of the `*kv` with a refusal** (persistent): `noRefusalFor`
of `Put`, `DeleteRange` and `Txn` at once; and (K8-51) of `Range`, whose error outcome
(`ifcErrOut`) a reader of a future revision needs (`kvWriteNR_range`). -/
def kvWriteNR (addr : List GoString) : IProp GF :=
  iprop(isGrpcRpcsNR addr go!"/etcdserverpb.KV/Put" ∗
    isGrpcRpcsNR addr go!"/etcdserverpb.KV/DeleteRange" ∗ isGrpcRpcsNR addr go!"/etcdserverpb.KV/Txn" ∗
    isGrpcRpcsNR addr go!"/etcdserverpb.KV/Range")

instance kvWriteNR_persistent (addr : List GoString) : Persistent (kvWriteNR (GF := GF) addr) := by
  unfold kvWriteNR; infer_instance

/-- A `*kv`'s write method is refused by no endpoint. -/
theorem kvWriteNR_for (addr : List GoString) (method : GoString)
    (hm : method = go!"/etcdserverpb.KV/Put" ∨ method = go!"/etcdserverpb.KV/DeleteRange" ∨
      method = go!"/etcdserverpb.KV/Txn") :
    kvWriteNR (GF := GF) addr ⊢ noRefusalFor method addr := by
  unfold kvWriteNR noRefusalFor
  iintro ⟨#Hp, #Hd, #Ht, -⟩
  rcases hm with rfl | rfl | rfl
  · iexact Hp
  · iexact Hd
  · iexact Ht

/-- A `*kv`'s `Range` is refused by no endpoint (K8-51). -/
theorem kvWriteNR_range (addr : List GoString) :
    kvWriteNR (GF := GF) addr ⊢ noRefusalFor go!"/etcdserverpb.KV/Range" addr := by
  unfold kvWriteNR noRefusalFor
  iintro ⟨-, -, -, #Hr⟩
  iexact Hr

/-- The request's precondition in a mode. In the mode `refund`, the caller's error outcome at a refusal gives the
precondition back, for the next attempt; at the last attempt's refusal the caller gets the outcome itself (`ifcErrOutA`). -/
def modePre (md : AttemptMode) (method : GoString) (addr : List GoString) (vs : List GoInterface)
    (P : IProp GF) (Ψe : GoString → IProp GF) : IProp GF :=
  match md with
  | .any => iprop(□ ▷ P)
  | .write => iprop(▷ P ∗ ⌜kvMethod method ∧ scalarOpts vs⌝ ∗ noRefusalFor method addr)
  | .refund => iprop(▷ P ∗ ⌜scalarOpts vs⌝ ∗
      □ (∀ d : GoString, ⌜d ∈ go_etcd_io.etcd.cache.v3.refusalDescs⌝ -∗ Ψe d ={⊤}=∗ ▷ P))

/-- The retry interceptor's contract in a mode (D29): `etcdInterceptorOk` (`.any`),
`etcdInterceptorOkW` (`.write`), `etcdInterceptorOkR` (`.refund`). -/
def etcdInterceptorOkM (md : AttemptMode) (ic : GoFunc) : IProp GF :=
  iprop(□ ∀ (conn : Loc) (addr : List GoString) (ics : List GoFunc) (dopts : List GoInterface)
      (inv : GoFunc) (method : GoString) (Req Rep : ProtoMsgT GF)
      (_ : grpcReqOk Req) (_ : grpcRepOk Rep)
      (Spec : GrpcSpecMd Req.toProtoMsg Rep.toProtoMsg)
      (m : Req.M) (Φ : Rep.M → IProp GF) (Ψe : GoString → IProp GF) (ctx : GoInterfaceOk)
      (cd : context.ContextDesc (IProp GF)) (om : GrpcMd) (inp out : Loc) (opts : GoSlice)
      (vs : List GoInterface),
    {{ levelTok 0 ∗ grpcConn conn addr ics dopts clientRes ∗ grpcInvokerOk conn addr clientRes inv ∗ isGrpcRpcsMd addr method Spec ∗
        modePre md method addr vs (attemptPre conn om Spec m Φ Ψe) Ψe ∗ ctxOk ctx cd ∗
        metadata.outMD ctx om ∗
        Req.send inp m ∗ Rep.blank out ∗ opts ↦*□ vs ∗ callOptsOk vs ∗ ⌜Req.wireLen m < grpcMsgMax⌝ }}
      (interceptorCall ic #(GoInterface.ok ctx) #method
        #(interface.mkOk (go.GoType.PointerType Req.ty) #inp : GoInterface)
        #(interface.mkOk (go.GoType.PointerType Rep.ty) #out : GoInterface) #conn inv #opts)
    {{ (err : GoInterface), RET #err; levelTok 0 ∗ Req.send inp m ∗
        ((⌜err = GoInterface.nil⌝ ∗ ∃ m' : Rep.M, Rep.recv out m' ∗ Rep.recvOwn out m' ∗ Φ m') ∨
          (⌜err ≠ GoInterface.nil ∧ clientErr err⌝ ∗ statusErrOk err ∗ errCellOk err ∗
            ifcErrOutA method addr Ψe err)) }})

instance etcdInterceptorOkM_persistent (md : AttemptMode) (ic : GoFunc) :
    Persistent (etcdInterceptorOkM (GF := GF) md ic) := by
  unfold etcdInterceptorOkM; infer_instance

/-- **The retry interceptor's contract for a write on a refusal-free connection** (persistent;
2026-10-21, D29): as `etcdInterceptorOk`, for the caller's ordinary `▷ Spec m Φ`, whatever the
retry bound, when no address of the connection refuses the method (`noRefusalFor`) and the call
options hold only scalars (`scalarOpts`): the call's policy is the default `nonRepeatable`, and
the interceptor sends it again only after a refusal, which such a connection never returns. -/
def etcdInterceptorOkW (ic : GoFunc) : IProp GF := etcdInterceptorOkM .write ic

instance etcdInterceptorOkW_persistent (ic : GoFunc) :
    Persistent (etcdInterceptorOkW (GF := GF) ic) := by
  unfold etcdInterceptorOkW; infer_instance

/-- **The retry interceptor's contract for a call whose refusals are refunded** (persistent; #101 item 6,
2026-12-22): as `etcdInterceptorOk`, for the caller's ordinary `▷ attemptPre …`, whatever the method and the retry
bound, when the call options hold only scalars and the caller's error outcome at a refusal gives the
precondition back (`modePre .refund`). -/
def etcdInterceptorOkR (ic : GoFunc) : IProp GF := etcdInterceptorOkM .refund ic

instance etcdInterceptorOkR_persistent (ic : GoFunc) :
    Persistent (etcdInterceptorOkR (GF := GF) ic) := by
  unfold etcdInterceptorOkR; infer_instance

/-- The modes of the contract an etcd client's connection has (D29; `.refund` since 2026-12-22). -/
theorem etcdInterceptorOkM_split (ic : GoFunc) :
    (□ ∀ md : AttemptMode, etcdInterceptorOkM (GF := GF) md ic) ⊢
      etcdInterceptorOk ic ∗ etcdInterceptorOkW ic ∗ etcdInterceptorOkR ic := by
  iintro #H
  isplitl []
  · ihave #H0 := H $$ %AttemptMode.any
    unfold etcdInterceptorOkM etcdInterceptorOk
    iintro !> %conn %addr %ics %dopts %inv %method %Req %Rep %hreq %hrep %Spec %m %Φ %Ψe %ctx %cd %om
      %inp %out %opts %vs %Ψ !> ⟨Htok, #Hgc, #Hinv, #Hrpc, #Hpre, #Hctx, #Hom, Hsend, Hblank, #Hopts, #Hok, #Hsz⟩ HΨ
    iapply H0 $$ %conn %addr %ics %dopts %inv %method %Req %Rep %hreq %hrep %Spec %m %Φ %Ψe %ctx %cd
      %om %inp %out %opts %vs %Ψ [Htok Hsend Hblank] HΨ
    unfold modePre
    iframe #
    iframe
  isplitl []
  · ihave #H2 := H $$ %AttemptMode.write
    unfold etcdInterceptorOkW
    iexact H2
  · ihave #H2 := H $$ %AttemptMode.refund
    unfold etcdInterceptorOkR
    iexact H2

/-- **`go` of a goroutine that needs a level-0 thread token** (prove-ps2-clientrdlock, 2026-11-24):
the forked thread's fresh thread token (`wp_fork_tok_body`) splits into its level-0 token, which the
body is given and gives back (a client goroutine's calls on the connection, `clientRes`), and the
other levels, kept aside until the thread exits. -/
theorem wp_fork_level0 (e : Expr) (Φ : val → IProp GF) :
    ⊢ ▷ (levelTok 0 -∗ WP e {{ v, ⌜v.isPanic = false⌝ ∗ levelTok 0 }}) -∗ ▷ Φ #() -∗
      WP (Fork e) {{ Φ }} := by
  iintro He HΦ
  iapply wp_fork_tok_body $$ [He] HΦ
  inext
  iintro Htok
  icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨H0, Hr⟩
  iapply wp_wand_r
  isplitl [He H0]
  · iapply He $$ H0
  iintro %v ⟨%Hv, H0⟩
  isplitr
  · ipureintro; exact Hv
  iapply (threadTok_level0 (GF := GF)).2
  iframe

/-- **An etcd client's connection `conn` to the server at `addr`** (persistent; unit P3a; see the
file header): grpc's connection with one unary interceptor, the client's retry interceptor
(`etcdInterceptorOk`), and no default call options, dialed with etcd's stream interceptor
(`etcdConnStream`, since grpc-trusted-T T7). -/
def isEtcdConn (conn : Loc) (addr : List GoString) : IProp GF :=
  iprop(∃ ic : GoFunc, grpcConn conn addr [ic] [] clientRes ∗ etcdInterceptorOk ic ∗
    -- (2026-10-21, D29) a write on a refusal-free connection: ordinary, whatever the bound
    etcdInterceptorOkW ic ∗
    -- (2026-12-22, #101 item 6) an ordinary call whose refusals are refunded, whatever the bound
    etcdInterceptorOkR ic ∗
    -- (grpc-trusted-T, T7, 2026-11-24) dialed with etcd's stream interceptor, for its streams
    etcdConnStream conn)

instance isEtcdConn_persistent (conn : Loc) (addr : List GoString) :
    Persistent (isEtcdConn (GF := GF) conn addr) := by
  unfold isEtcdConn; infer_instance

/-- **A request's precondition on a connection, with the call options `vs`** (D29): persistent
(any number of attempts), or ordinary on a refusal-free connection with scalar call options (a
write, never retried). -/
def reqPre (conn : Loc) (method : GoString) (addr : List GoString) (vs : List GoInterface)
    (P : IProp GF) : IProp GF :=
  iprop(□ ▷ P ∨ ((⌜kvMethod method ∧ scalarOpts vs⌝ ∗ noRefusalFor method addr) ∗ ▷ P))

theorem reqPre_box (conn : Loc) (method : GoString) (addr : List GoString) (vs : List GoInterface)
    (P : IProp GF) : (□ ▷ P : IProp GF) ⊢ reqPre conn method addr vs P := by
  unfold reqPre; iintro #H; ileft; iexact H

/-- A request's precondition, weakened. -/
theorem reqPre_mono (conn : Loc) (method : GoString) (addr : List GoString) (vs : List GoInterface)
    (P P' : IProp GF) (h : P ⊢ P') : reqPre (GF := GF) conn method addr vs P ⊢ reqPre conn method addr vs P' := by
  unfold reqPre
  iintro (#H | ⟨⟨%Hw, #Hn⟩, H⟩)
  · ileft; imodintro; inext; iapply h $$ H
  · iright; isplitr
    · isplitr
      · ipureintro; exact Hw
      · iexact Hn
    inext; iapply h $$ H

/-- Scalar options added to a call's options keep its precondition (the stubs' `StaticMethod`). -/
theorem reqPre_scalar_app (conn : Loc) (method : GoString) (addr : List GoString)
    (ws vs : List GoInterface) (P : IProp GF) (h : scalarOpts ws) :
    reqPre (GF := GF) conn method addr vs P ⊢ reqPre conn method addr (ws ++ vs) P := by
  unfold reqPre
  iintro (#H | ⟨⟨%Hw, #Hn⟩, H⟩)
  · ileft; iexact H
  · iright; iframe H Hn
    ipureintro
    refine ⟨Hw.1, fun v hv => ?_⟩
    rcases List.mem_append.1 hv with hv | hv
    · exact h v hv
    · exact Hw.2 v hv

/-! ## Context errors -/

/-- **The context `ci` (descriptor `cd`)'s `Err()` returns client errors** (persistent; see the
file header): `isContext`'s triple of `Err()` (`"#HErr"`: a non-nil error makes the context done,
`ContextClosed`, after which `Err()` is non-nil: Go's "successive calls to Err return the same
error"), with `clientErr` of the error returned, which grpc's `status` accepts (`statusErrOk`,
unit P3a: `kv.Put` passes `ContextError`'s result, possibly the context's error, to a second
`ContextError`, which passes it to `rpctypes.Error`; `context.Canceled` is an `errors.New` error,
`DeadlineExceeded` a `deadlineExceededError`, neither with a `GRPCStatus` or `Is` method). The body is
`ctxErrsErr`'s (`ctxErrClient_eq_errs`): since errors-is-deadline (2026-11-23), an error of type
`deadlineExceededError` holds `deadlineExceededError{}`. -/
def ctxErrClient (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) : IProp GF :=
  iprop(□ ∀ (cl : Broadcast) (Φ : val → IProp GF),
    (match cl with
     | .Done => context.ContextClosed cd.Done_gn
     | _ => iprop(True)) -∗
    ▷ (∀ err : GoInterface,
        (match cl with
         | .Done => iprop(⌜err ≠ interface.nil⌝)
         | _ => if err = interface.nil then iprop(True)
                else context.ContextClosed cd.Done_gn) -∗
        ⌜clientErr err⌝ -∗ errCellOk err -∗
        (⌜err = interface.nil⌝ ∨ ∃ (e : GoInterfaceOk) (m : GoString),
          ⌜err = GoInterface.ok e ∧ go_etcd_io.etcd.cache.v3.ctxErrMsg m ∧
            go_etcd_io.etcd.cache.v3.ctxErrShape e ∧
            (e.ty = go.GoType.PointerType _root_.Perennial.errors.errorString.ty ∨
              (e.ty = _root_.Perennial.context.deadlineExceededError.ty ∧
                e.v = #(zero_val _root_.Perennial.context.deadlineExceededError)))⌝ ∗
          statusErrOk err ∗ go_etcd_io.etcd.cache.v3.errorMsgIs e m) -∗ Φ #err) -∗
    WP (App (Val #(methods ci.ty go!"Err" ci.v)) (Val #())) {{ Φ }})

instance ctxErrClient_persistent (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) :
    Persistent (ctxErrClient ci cd) := by
  unfold ctxErrClient; infer_instance

/-- `ctxErrClient` is the `Err()` half of `ctxOk`'s third case, `ctxErrsErr` (grpc's, which this
file's definition predates; premise fixes 5: `ctxErrs` adds `Done()`'s, `ctxDone`). -/
theorem ctxErrClient_eq_errs (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) :
    ctxErrClient (GF := GF) ci cd = ctxErrsErr ci cd := rfl

/-- **A client error of a context error's shape has no `GRPCStatus` method** (incomingof Part B,
2026-11-18): of `clientErrTys`, `*status.Error` has an `Is` method and `EtcdError` is excluded by the
shape, and neither `*errors.errorString` nor `context.deadlineExceededError` has `GRPCStatus`. -/
theorem ctxShape_noGRPCStatus (e : GoInterfaceOk) (hc : clientErr (GoInterface.ok e))
    (hs : go_etcd_io.etcd.cache.v3.ctxErrShape e) :
    go_etcd_io.etcd.cache.v3.noGRPCStatus e.ty := by
  obtain ⟨-, h⟩ := hc
  obtain ⟨-, -, hty⟩ := h e rfl
  simp only [clientErrTys, List.mem_cons, List.not_mem_nil, or_false] at hty
  unfold go_etcd_io.etcd.cache.v3.noGRPCStatus
  rcases hty with h | h | h | h
  · exfalso; apply hs.2; rw [h]
    have := go.MethodSetIs.method_set_is
      (t := go.GoType.PointerType google_golang_org.grpc.internal.status.Error.ty) go!"Is"
    simpa [go.methodSetLookup_cons, go.methodSetLookup_nil] using this
  · exact absurd h hs.1
  · rw [h]
    have := go.method_set_is (t := go.GoType.PointerType _root_.Perennial.errors.errorString.ty)
      go!"GRPCStatus"
    simp only [go.methodSetLookup_cons, go.methodSetLookup_nil, gooseReduceIteDecide] at this
    simp [this]
  · rw [h]
    have := go.method_set_is (t := _root_.Perennial.context.deadlineExceededError.ty) go!"GRPCStatus"
    simp only [go.methodSetLookup_cons, go.methodSetLookup_nil, gooseReduceIteDecide] at this
    simp [this]

/-- **A client context error's description is its message** (errdesc stage 2b): of a context error's
shape (no `EtcdError`, no `GRPCStatus` for a client error), its stable `Error()`. -/
theorem ctxErr_descIs (e : GoInterfaceOk) (m : GoString) (hc : clientErr (GoInterface.ok e))
    (hs : go_etcd_io.etcd.cache.v3.ctxErrShape e) :
    go_etcd_io.etcd.cache.v3.errorMsgIs (GF := GF) e m ⊢
      go_etcd_io.etcd.cache.v3.descIs (GoInterface.ok e) m := by
  iintro #H
  iapply (go_etcd_io.etcd.cache.v3.descIs_of_msg e m hs.1 (ctxShape_noGRPCStatus e hc hs)) $$ H

namespace client

/-- **Every context's `Err()` returns client errors** (a premise, persistent; `InvServerKV.lean`'s
header; moved here from there on 2026-10-18, for the lessor): `ctxErrClient` for every
`isContext`. -/
def ctxErrClientAll : IProp GF :=
  iprop(□ ∀ (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)),
    context.isContext ctx cs -∗ ctxErrClient ctx cs)

instance ctxErrClientAll_persistent : Persistent (ctxErrClientAll (GF := GF)) := by
  unfold ctxErrClientAll; infer_instance

end client

/-! ## The objects -/

/-- **The generated stub `kc`** (`*etcdserverpb.kVClient`) on the connection `conn`. -/
def kvStubAt (kc conn : Loc) : IProp GF :=
  iprop(structFieldRef etcdserverpb.kVClient go!"cc" kc ↦□
    (interface.mkOk (go.GoType.PointerType google_golang_org.grpc.ClientConn.ty) #conn :
      GoInterface))

instance kvStubAt_persistent (kc conn : Loc) : Persistent (kvStubAt (GF := GF) kc conn) := by
  unfold kvStubAt; infer_instance

/-- **The `*retryKVClient` `rkv`** over a stub on `conn`. -/
def retryKVAt (rkv conn : Loc) : IProp GF :=
  iprop(∃ kc : Loc, structFieldRef go_etcd_io.etcd.client.v3.retryKVClient go!"kc" rkv ↦□
      (interface.mkOk (go.GoType.PointerType etcdserverpb.kVClient.ty) #kc : GoInterface) ∗
    kvStubAt kc conn)

instance retryKVAt_persistent (rkv conn : Loc) : Persistent (retryKVAt (GF := GF) rkv conn) := by
  unfold retryKVAt; infer_instance

/-- **The call options' slice `sl`** (read-only, full: `len = cap`), each one the client passes. -/
def callOptsAt (sl : GoSlice) : IProp GF :=
  iprop(∃ vs : List GoInterface, sl ↦*□ vs ∗ ⌜sl.len = sl.cap⌝ ∗ callOptsOk vs ∗
    -- (2026-10-21, D29) scalars only: the client passes no retry option of its own
    ⌜scalarOpts vs⌝)

instance callOptsAt_persistent (sl : GoSlice) : Persistent (callOptsAt (GF := GF) sl) := by
  unfold callOptsAt; infer_instance

/-- **The `*kv` `api`** (what `NewKV` returns) over a `*retryKVClient` on a connection to the
server at `addr`. -/
def kvObjAt (api : Loc) (addr : List GoString) : IProp GF :=
  iprop(∃ (rkv conn : Loc) (sl : GoSlice),
    structFieldRef go_etcd_io.etcd.client.v3.kv go!"remote" api ↦□
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.retryKVClient.ty) #rkv :
        GoInterface) ∗
    retryKVAt rkv conn ∗ isEtcdConn conn addr ∗
    structFieldRef go_etcd_io.etcd.client.v3.kv go!"callOpts" api ↦□ sl ∗ callOptsAt sl)

instance kvObjAt_persistent (api : Loc) (addr : List GoString) : Persistent (kvObjAt (GF := GF) api addr) := by
  unfold kvObjAt; infer_instance

/-- **The `*kv` `api` over the connection `conn`** (the auth plan's E3zc): `kvObjAt`'s, with the
connection named, which a metadata-indexed call's precondition speaks of (`attemptPre`). -/
def kvObjAtC (api conn : Loc) (addr : List GoString) : IProp GF :=
  iprop(∃ (rkv : Loc) (sl : GoSlice),
    structFieldRef go_etcd_io.etcd.client.v3.kv go!"remote" api ↦□
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.retryKVClient.ty) #rkv :
        GoInterface) ∗
    retryKVAt rkv conn ∗ isEtcdConn conn addr ∗
    structFieldRef go_etcd_io.etcd.client.v3.kv go!"callOpts" api ↦□ sl ∗ callOptsAt sl)

instance kvObjAtC_persistent (api conn : Loc) (addr : List GoString) :
    Persistent (kvObjAtC (GF := GF) api conn addr) := by
  unfold kvObjAtC; infer_instance

/-- A `*kv` is one over some connection. -/
theorem kvObjAt_conn (api : Loc) (addr : List GoString) :
    kvObjAt (GF := GF) api addr ⊣⊢ ∃ conn, kvObjAtC api conn addr := by
  unfold kvObjAt kvObjAtC
  constructor
  · iintro ⟨%rkv, %conn, %sl, H⟩
    iexists conn, rkv, sl
    iexact H
  · iintro ⟨%conn, %rkv, %sl, H⟩
    iexists rkv, conn, sl
    iexact H

/-- A `*kv` is over one connection (its fields are read-only). -/
theorem kvObjAtC_agree (api conn conn' : Loc) (addr addr' : List GoString) :
    kvObjAtC (GF := GF) api conn addr ∗ kvObjAtC api conn' addr' ⊢ ⌜conn = conn'⌝ := by
  iintro ⟨H, H'⟩
  iunfold kvObjAtC at H H'
  icases H with ⟨%rkv, %sl, #Hr, #Hrkv, -⟩
  icases H' with ⟨%rkv', %sl', #Hr', #Hrkv', -⟩
  icombine Hr Hr' gives %Heq
  simp at Heq
  obtain rfl := go.intoVal_inj Heq
  iunfold retryKVAt at Hrkv Hrkv'
  icases Hrkv with ⟨%kc, #Hk, #Hs⟩
  icases Hrkv' with ⟨%kc', #Hk', #Hs'⟩
  icombine Hk Hk' gives %Heq
  simp at Heq
  obtain rfl := go.intoVal_inj Heq
  iunfold kvStubAt at Hs Hs'
  icombine Hs Hs' gives %Heq
  simp at Heq
  ipureintro; exact go.intoVal_inj Heq

/-- **A request's precondition on a `*kv`** (D29): persistent, or ordinary over a refusal-free
connection (a write: the `*kv` passes its client's call options, scalars, `callOptsAt`). -/
def kvReqPre (api : Loc) (addr : List GoString) (P : IProp GF) : IProp GF :=
  iprop(□ ▷ P ∨ (kvWriteNR addr ∗ ▷ P))

theorem kvReqPre_box (api : Loc) (addr : List GoString) (P : IProp GF) :
    (□ ▷ P : IProp GF) ⊢ kvReqPre api addr P := by
  unfold kvReqPre; iintro #H; ileft; iexact H

/-- A `*kv`'s precondition is its connection's, with scalar call options. -/
theorem kvReqPre_conn (api rkv conn : Loc) (method : GoString)
    (hm : method = go!"/etcdserverpb.KV/Put" ∨ method = go!"/etcdserverpb.KV/DeleteRange" ∨
      method = go!"/etcdserverpb.KV/Txn")
    (addr : List GoString) (vs : List GoInterface) (P : IProp GF) (hvs : scalarOpts vs) :
    structFieldRef go_etcd_io.etcd.client.v3.kv go!"remote" api ↦□
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.retryKVClient.ty) #rkv :
        GoInterface) ∗ retryKVAt rkv conn ∗ kvReqPre api addr P ⊢ reqPre conn method addr vs P := by
  have hk : kvMethod method := by
    rcases hm with rfl | rfl | rfl
    · exact kvMethod_put
    · exact kvMethod_deleteRange
    · exact kvMethod_txn
  iintro ⟨-, -, H⟩
  unfold kvReqPre reqPre
  icases H with (#H | ⟨#Hnr, H⟩)
  · ileft; iexact H
  · iright
    iframe H
    isplitl []
    · ipureintro; exact ⟨hk, hvs⟩
    · iapply (kvWriteNR_for addr method hm) $$ Hnr

/-- **What `NewKV` reads of the `*Client` `cl`**: its connection (to the server at `addr`) and call
options, fixed since `clientv3.New` (an assumption about the unverified constructor). -/
def clientKVAt (cl : Loc) (addr : List GoString) : IProp GF :=
  iprop(⌜cl ≠ null⌝ ∗ ∃ (conn : Loc) (sl : GoSlice),
    structFieldRef go_etcd_io.etcd.client.v3.Client go!"conn" cl ↦□ conn ∗ isEtcdConn conn addr ∗
    structFieldRef go_etcd_io.etcd.client.v3.Client go!"callOpts" cl ↦□ sl ∗ callOptsAt sl)

instance clientKVAt_persistent (cl : Loc) (addr : List GoString) :
    Persistent (clientKVAt (GF := GF) cl addr) := by
  unfold clientKVAt; infer_instance

end defs

section opRespsMsg_at
open Iris.ProofMode
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `opRespsMsg` element by element: the lists have the same length, and each response holds its
message. -/
theorem opRespsMsg_at (ps : List Loc) (ms : List OpRespM) :
    opRespsMsg (GF := GF) ps ms ⊢
      ⌜ps.length = ms.length⌝ ∗ □ ∀ (k : Nat) (p : Loc) (m : OpRespM), ⌜ps[k]? = some p⌝ -∗
        ⌜ms[k]? = some m⌝ -∗ opRespMsg p m := by
  induction ps generalizing ms with
  | nil =>
    cases ms with
    | nil =>
      iintro -
      isplitr
      · ipureintro; rfl
      imodintro
      iintro %k %p %m %Hp
      simp at Hp
    | cons m ms =>
      unfold opRespsMsg
      iintro %H
      exact H.elim
  | cons p ps ih =>
    cases ms with
    | nil =>
      unfold opRespsMsg
      iintro %H
      exact H.elim
    | cons m ms =>
      show opRespMsg p m ∗ opRespsMsg ps ms ⊢ _
      iintro ⟨#Hp, Hr⟩
      ihave ⟨%Hl, #Hall⟩ := ih ms $$ Hr
      isplitr
      · ipureintro; simp [Hl]
      imodintro
      iintro %k %p' %m' %Hp' %Hm'
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at Hp' Hm'
        subst Hp' Hm'
        iexact Hp
      | succ k =>
        simp only [List.getElem?_cons_succ] at Hp' Hm'
        iapply Hall $$ %k %p' %m' %Hp' %Hm'

end opRespsMsg_at

end EtcdGrove
end Perennial

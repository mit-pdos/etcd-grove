/-
**The Txn request's model read off protobuf's content, and the frozen request value** (#81 S6T, helper s12u of
grpc lead 12, 2026-12-05; ledger "S6T: the Txn request model's `send` frozen"): the definitions the registered
Txn request model's `send` (`pbTxnRequest`, `InvKVConn.lean`) is written in, moved here below `InvKVConn` with
their names and texts unchanged (from `KVRequestCodec.lean`: `putReqToM`, `rangeReqToM`, `delRangeReqToM`; from
`TxnReqCodec.lean`: `txnReqToM`, `txnReqOkM`, `txnReqUfNil`; from `TxnFrozen.lean`: `txnReqFrozenAt`), which their
old modules reach through `InvKVConn`.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvCmp
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequest
public import Proof.go_etcd_io.etcd.client.v3.TxnModelDepth
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.Requests
public import Proof.go_etcd_io.etcd.cache.v3.InvEtcdTxn

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

/-! ## The models read off the contents (heap-free) -/

/-- A `PutRequest` content's model: the put it denotes (`txn.putOpOf`, as the old `putReqOp`). -/
def putReqToM (c : PutReqC) : OpFull :=
  txn.putOpOf c.key c.value c.lease c.prevKv c.ignoreValue c.ignoreLease
/-- A `RangeRequest` content's model: the get it denotes (`txn.rangeOpOf`, as the old `rangeReqOp`). -/
def rangeReqToM (c : RangeReqC) : OpFull :=
  txn.rangeOpOf c.key c.rangeEnd c.revision c.limit c.sortOrder c.sortTarget c.serializable c.keysOnly
    c.countOnly c.minModRevision c.maxModRevision c.minCreateRevision c.maxCreateRevision
/-- A `DeleteRangeRequest` content's model: the delete it denotes (`txn.deleteOpOf`, as the old
`deleteReqOp`). -/
def delRangeReqToM (c : DelRangeReqC) : OpFull := txn.deleteOpOf c.key c.rangeEnd c.prevKv

mutual
/-- **A `*pb.TxnRequest`'s model, read off its content.** -/
def txnReqToM : TxnReqC → TxnModel
  | .mk cs ss fs _ => ⟨cs.map cmpToM, reqOpsToM ss, reqOpsToM fs⟩
/-- **A `*pb.RequestOp`'s model, read off its content** (one without a member, which the old model has no
case for, read as an empty nested transaction: `reqOpOkM` rules it out). -/
def reqOpToM : ReqOpC → TxnOp
  | ⟨none, _⟩ => .txn [] [] []
  | ⟨some (.range r), _⟩ => .get (rangeReqToM r)
  | ⟨some (.put r), _⟩ => txn.putTxnOp (putReqToM r)
  | ⟨some (.delRange r), _⟩ => .delete (delRangeReqToM r)
  | ⟨some (.txn t), _⟩ => .txn (txnReqToM t).cmps (txnReqToM t).thenOps (txnReqToM t).elseOps
/-- Each operation's model. -/
def reqOpsToM : List ReqOpC → List TxnOp
  | [] => []
  | c :: cs => reqOpToM c :: reqOpsToM cs
end

mutual
/-- **The content facts the old model holds**, at every level: comparisons `cmpOkM`, every `RequestOp` with a
member, no put that ignores the value and carries one. -/
def txnReqOkM : TxnReqC → Prop
  | .mk cs ss fs _ => (∀ c ∈ cs, cmpOkM c) ∧ reqOpsOkM ss ∧ reqOpsOkM fs
def reqOpOkM : ReqOpC → Prop
  | ⟨none, _⟩ => False
  | ⟨some (.range _), _⟩ => True
  | ⟨some (.put r), _⟩ => r.ignoreValue = true → r.value = []
  | ⟨some (.delRange _), _⟩ => True
  | ⟨some (.txn t), _⟩ => txnReqOkM t
def reqOpsOkM : List ReqOpC → Prop
  | [] => True
  | c :: cs => reqOpOkM c ∧ reqOpsOkM cs
end

/-- **No unknown fields at any level** (the outer request's, each comparison's, each operation's and its
member's, recursively). -/
def txnReqUfNil (t : TxnReqC) : Prop := ∀ p ∈ txnReqLevels t, p.2 = []

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The `pb.TxnRequest` value `req` holds the transaction `t`, its elements frozen as protobuf's messages**
(the literal form the restated `pbTxnRequestU`'s send needs, `txnReqOwnC_intro`): its three slices read-only
at frozen comparisons (`cmpRoC`) and operations (`reqOpsRoC`, nested transactions frozen too), a content `c`
with no unknown fields at any level (`txnReqUfNil`), the old model's content facts (`txnReqOkM`) and the
model `txnReqToM c = t`. The outer struct's own unknown fields are the caller's (`req.unknownFields'`). -/
def txnReqFrozenAt (req : etcdserverpb.TxnRequest) (t : TxnModel) : IProp GF :=
  iprop(∃ (c : TxnReqC) (ps1 ps2 ps3 : List Loc),
    req.Compare' ↦*□ ps1 ∗ ([∗list] q;x ∈ ps1;c.compare, cmpRoC q x) ∗
    req.Success' ↦*□ ps2 ∗ reqOpsRoC ps2 c.success ∗
    req.Failure' ↦*□ ps3 ∗ reqOpsRoC ps3 c.failure ∗
    ⌜txnReqToM c = t ∧ txnReqUfNil c ∧ txnReqOkM c⌝)

instance txnReqFrozenAt_persistent (req : etcdserverpb.TxnRequest) (t : TxnModel) :
    Persistent (txnReqFrozenAt (GF := GF) req t) := by
  unfold txnReqFrozenAt; infer_instance

end defs

end EtcdGrove
end Perennial

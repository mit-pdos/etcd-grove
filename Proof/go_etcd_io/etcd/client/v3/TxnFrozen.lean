/-
**The client's Txn request elements, frozen at birth** (#81, S6's producer side, worker-b57933be, 2026-12-05;
`notes/specs-only/ledger.md`, "Txn requests frozen at birth"): the forms in which the client's builders hold the
`*pb.Compare`s and `*pb.RequestOp`s they put in a request, each frozen as protobuf's message when built (owned
fresh literals or clones, then `roC`), with no unknown fields at any level and the old model's content facts; and
`txnReqFrozenAt`, the request value whose elements are those (`TxnIface.lean`'s producer laws take it). Every
element the client builds is fresh at the pin (the ledger entry's Go evidence), so freezing it costs nothing.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.TxnReqCodec

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The `*pb.Compare`s `ps` hold, in order, the comparisons `ms`, frozen** (`cmpRoC`; no unknown fields;
`cmpOkM`). The array form `txnReqFrozenAt` takes; `compareFrozenAt` is one element's. -/
def cmpsFrozenAt (ps : List Loc) (ms : List CmpModel) : IProp GF :=
  iprop(∃ cs : List CmpC, ([∗list] q;x ∈ ps;cs, cmpRoC q x) ∗
    ⌜cs.map cmpToM = ms ∧ ∀ x ∈ cs, cmpOkM x ∧ x.uf = []⌝)

instance cmpsFrozenAt_persistent (ps : List Loc) (ms : List CmpModel) :
    Persistent (cmpsFrozenAt (GF := GF) ps ms) := by
  unfold cmpsFrozenAt; infer_instance

/-- **The `*pb.RequestOp` `p` holds the operation `op`, frozen** (`reqOpRoC`, its member and a nested
transaction's elements frozen too), with no unknown fields at any level and the old model's content facts. -/
def reqOpFrozenAt (p : Loc) (op : TxnOp) : IProp GF :=
  iprop(∃ r : ReqOpC, reqOpRoC p r ∗ ⌜reqOpToM r = op ∧ reqOpOkM r ∧ ∀ q ∈ reqOpLevels r, q.2 = []⌝)

instance reqOpFrozenAt_persistent (p : Loc) (op : TxnOp) :
    Persistent (reqOpFrozenAt (GF := GF) p op) := by
  unfold reqOpFrozenAt; infer_instance

/-- **The `*pb.RequestOp`s `ps` hold, in order, the operations `ops`, frozen.** -/
def reqOpsFrozenAt (ps : List Loc) (ops : List TxnOp) : IProp GF :=
  iprop(∃ rs : List ReqOpC, reqOpsRoC ps rs ∗
    ⌜reqOpsToM rs = ops ∧ reqOpsOkM rs ∧ ∀ r ∈ rs, ∀ q ∈ reqOpLevels r, q.2 = []⌝)

instance reqOpsFrozenAt_persistent (ps : List Loc) (ops : List TxnOp) :
    Persistent (reqOpsFrozenAt (GF := GF) ps ops) := by
  unfold reqOpsFrozenAt; infer_instance

/-- **The `*pb.TxnRequest` `r` holds the comparisons `cs` and the branches `ts`, `es`, frozen** (`txnReqRoC`:
a nested transaction's request, `Op.toTxnRequest`'s result). -/
def txnReqFrozenFieldsAt (r : Loc) (cs : List CmpModel) (ts es : List TxnOp) : IProp GF :=
  iprop(∃ c : TxnReqC, txnReqRoC r c ∗ ⌜txnReqToM c = ⟨cs, ts, es⟩ ∧ txnReqOkM c ∧ txnReqUfNil c⌝)

instance txnReqFrozenFieldsAt_persistent (r : Loc) (cs : List CmpModel) (ts es : List TxnOp) :
    Persistent (txnReqFrozenFieldsAt (GF := GF) r cs ts es) := by
  unfold txnReqFrozenFieldsAt; infer_instance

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

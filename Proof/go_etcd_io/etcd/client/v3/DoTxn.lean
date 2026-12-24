/-
Lean-first (no Rocq counterpart).

# `kv.Do` of a transaction (#101 item 8, 2026-12-21; ledger 2026-12-21)

`kv.Do(ctx, op)` with `op` of type `tTxn` (`OpTxn(cmps, thenOps, elseOps)`) sends `op.toTxnRequest()` through
the retry client's `Txn` (`client/v3/kv.go:240-245`): the RPC `txn.Commit` sends, built from the `Op`'s tree
instead of a builder. The vocabulary of `kv.Do.spec`'s transaction arm:

- `opTxnIs op o W`: the `Op` `op` (model `o`) is the tree `.txn o cs ts es` (`opTAtC`), whose transaction is
  `W = ⟨cs, tops, eops⟩` (`OpT.txnOps`);
- `txnCommitPre γ wl dup W' Q`: what `txn.Commit.spec` takes of the caller for the wire transaction `W'`, its
  builder aside (shape, workload bound, the update a refusal-free transaction fires; not the leased arm);
- `doTxnOut γ dup W' Q resp err`: `txn.Commit.specO`'s result for `W'`, the reply owned (`txnRespMsgK`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.KVService
public import Proof.go_etcd_io.etcd.cache.v3.InvEtcdTxnOwn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

namespace client

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **The `Op` `op` (model `o`) is a transaction of the client's model `W`**: the tree `.txn o cs ts es`
(`opTAtC`, read-only), its branches' operations `W.thenOps`, `W.elseOps` (`OpT.txnOps`) and its comparisons
`W.cmps`. -/
def opTxnIs (op : go_etcd_io.etcd.client.v3.Op) (o : OpFull) (W : TxnModel) : IProp GF :=
  iprop(∃ (ts es : List OpT), opTAtC false op (.txn o W.cmps ts es) ∗
    ⌜OpT.txnOps ts = some W.thenOps ∧ OpT.txnOps es = some W.elseOps⌝)

instance opTxnIs_persistent (op : go_etcd_io.etcd.client.v3.Op) (o : OpFull) (W : TxnModel) :
    Persistent (opTxnIs (GF := GF) op o W) := by
  unfold opTxnIs; infer_instance

/-- **What a commit of the wire transaction `W` takes of the caller** on etcd's KV `γ` (`txn.Commit.spec`'s
precondition but the builder and the leased writing arm): the transaction's shape (`txnDepthOk`, and if the
handler's check accepts it, a read-only one within the model), a writing one within the
workload `wl`, and unless the handler's check refuses it, the caller's update: none or a persistent read if
read-only, the update by the transaction if writing (persistent if `dup`); the request fits a gRPC message. -/
def txnCommitPre (γ : KVNames) (wl : Option KVWl) (dup : Bool) (W : TxnModel) (Q : KVState → IProp GF) :
    IProp GF :=
  iprop(⌜txnDepthOk W ∧ (txnRefusal W = none →
        (txn.txnReadonly W = true → txnModelIn W))⌝ ∗
      ⌜txn.txnReadonly W = false → KVOp.inWO wl (.txn W)⌝ ∗
      (⌜txnRefusal W ≠ none⌝ ∨
      □?dup (⌜txn.txnReadonly W = true ∧ Q = fun _ => iprop(True)⌝ ∨
        (⌜txn.txnReadonly W = true ∧ txn.txnServedLocally W = false⌝ ∗
          □ AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
            <{ etcdKV γ σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>) ∨
        (⌜txn.txnReadonly W = false ∧ txn.txnPlainK W⌝ ∗
          AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
            <{ etcdKV γ (kvOpStep (.txn W) σ) ∗ ⌜kvRoom σ⌝, COMM Q σ }>))) ∗
      ⌜txnSizeOk W⌝)

/-- **What a commit of the wire transaction `W` returns** (`txn.Commit.specO`'s result): `nil` and the reply
`m`, owned, with the state `σ` the update fired at (the caller's `Q σ` as its update gave it; a serializable read's is
one `γ` has been in, `kvPast`), the reply's
verdict, responses and revision the run's at `σ`, the transaction refused neither at `σ` nor by the handler's
check, a writing one's path naming no dead lease, and a writing one's revision reached (`txnRevLb`); or a client
error and no reply, with, for a client that sends a write once (`dup = false`), the error's description: at
key-not-found's the update fired at a state where the transaction is refused, at duplicate-key's or
too-many-operations' the handler check's refusal. -/
def doTxnOut (γ : KVNames) (dup : Bool) (W : TxnModel) (Q : KVState → IProp GF) (resp : Loc)
    (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ (m : TxnRespM) (σ : KVState), txnRespMsgK resp m ∗
        (if txn.txnReadonly W then
          (if txn.txnServedLocally W then iprop(kvPast γ σ) else iprop(□ Q σ)) else Q σ) ∗
        ⌜m.succeeded = (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs W).1 ∧
          opRespsRel false (W.branch m.succeeded) (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs W).2.2 m.resps ∧
          m.hdr.revision = W64 ((if txn.txnReadonly W then σ.rev else
            (σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs W).2.1).rev : Nat) : Int) ∧
          kvRevFits σ.rev ∧ kvLogOk σ ∧
          (txn.txnReadonly W = false →
            kvLogOk (σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs W).2.1)) ∧
          ¬ txnRefusedAt W σ ∧
          (txn.txnReadonly W = false → txn.PathsLeaseOk σ.kvs σ.leases.ids (W.branch m.succeeded)) ∧
          txnRefusal W = none⌝ ∗
        txnRevLb γ W m) ∨
      (⌜err ≠ GoInterface.nil ∧ resp = null⌝ ∗ kvErr err ∗
        (⌜dup = false⌝ -∗ ∃ d : GoString, go_etcd_io.etcd.cache.v3.descIs err d ∗
          ((⌜d = go_etcd_io.etcd.cache.v3.keyNotFoundDesc⌝ -∗
              ∃ σ : KVState, Q σ ∗ ⌜txnRefusedAt W σ⌝) ∧
            ⌜d = go_etcd_io.etcd.cache.v3.dupKeyDesc ∨ d = go_etcd_io.etcd.cache.v3.tooManyOpsDesc →
              ∃ e : v3rpc.CheckErr, txnRefusal W = some e ∧ e.desc = d⌝))))

end defs

end client

end EtcdGrove
end Perennial

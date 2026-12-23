/-
`(*clientv3.txn).Commit()` (`client/v3/kv.go`, translated for the vertical slice's unit V2). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.KVService
public import Proof.go_etcd_io.etcd.client.v3.KVServiceV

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

/-- `t.Commit()` on a builder at `b` made from a `*kv` of etcd's KV `γ` (`txnKvIs`, `isKv`, D44): the
request `&pb.TxnRequest{Compare: cmps, Success: sus, Failure: fas}` (the transaction
`txnWireOf b.model` on the wire, within protobuf's recursion limit, `txnDepthOk`; if the handler's check
accepts it, of the nested shape, `txnNestOk`, and if read-only within the txn package's model: the view's
premise, `etcdTxnSpecV`; until 2026-12-06 of plain operations within the model, `notes/txn-nested.md`,
Q2 lifted) through the
`*kv`'s retry client's `Txn`, with the client's call options, with the caller's update of `γ`'s
state (none if etcd's handler check refuses the transaction, `txnRefusal`: kvscw, #84, 2026-12-06):
none or a persistent atomic read if read-only; if writing (plain in the KV model; since N1b-4
any range ends), an atomic update by the transaction (`kvOpStep`); persistent
if the client's writes may be delivered more than once (`□?dup`): `nil` and the reply's message
`m` with the state `σ` the update fired at (`Q σ` if writing, `□ Q σ` if a linearizable read), the
reply's verdict, responses and revision as the run's at `σ`, `σ` a well-formed small log's state
(`kvLogOk`, D48), and so the state after a writing transaction's changes, the transaction refused
neither at `σ` (`txnRefusedAt`) nor by the handler's check (`txnRefusal`), and (2026-12-09, coordinator-E #84
7554780481) a writing one's taken path naming no lease or a live one of `σ`'s table (`PathsLeaseOk`: etcd's
`checkLease` refuses a dead lease with `ErrLeaseNotFound`; with `PathsIgnOk`, `kvOpStep (.txn t)`'s guard, so the
update was the model's commit); or a client error (`kvErr`, through
`ContextError`) and no reply, with (kvscw, #84, 2026-12-06), for a client that sends a write once
(`dup = false`), the error's description, and at key-not-found's (`err == rpctypes.ErrKeyNotFound`:
`refusalOut_keyNotFound`; etcd's apply refusing a flagged put of a missing key in the taken branch) the
update fired at a state where the transaction is refused (`txnRefusedAt`), at duplicate-key's or
too-many-operations' (`ErrDuplicateKey`, `ErrTooManyOps`: the handler's check, before any proposal) the
check's refusal with that description (`txnRefusal`) and no update fired. The builder is spent (its slices are now the
request's). The request fits a gRPC message (`txnSizeOk`; 2026-10-30, `grpcInvokerOk`).
The update's commit is told the revision's room (`kvRoom σ`; 2026-11-05, H-rr1).
(FIT (A) step 2, #81, S-5) `isKvW kv γ wl dup`: members registered at the workload `wl`, and a writing
transaction within it (`KVOp.inWO wl`); at `none`, `isKv` and no restriction (`isKv_W`, `KVOp.inWO_none`).
(kvscw's merge with FIT (A), coordinator-E's (a), #84 7457786392) the bound outside the refusal
disjunction: a refused writing transaction is within `wl` too.
(#90, ledger 2026-12-08) A writing transaction may also be leased (its puts' leases attached, keeping no key's lease:
`txnPlainL`) at the revocable lease mode, for a client whose endpoints serve `Txn` at the view spec that admits it
(`client.isKvL`: a client of an auth-off dist view, `etcd_dist.isKvL_of_kvClientAt`); the reply is as a plain one's. -/
abbrev txn.Commit.spec : Prop :=
  ∀ (txn_ptr : Loc) (addr : List GoString) (kv : Loc) (γ : KVNames) (wl : Option KVWl) (dup : Bool)
    (ctx : GoInterfaceOk) (ctx_desc : context.ContextDesc (IProp GF)) (b : TxnBuild)
    (Q : KVState → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (txnObjAt txn_ptr addr ctx ctx_desc b ∗ txnKvIs txn_ptr kv ∗ isKvW kv γ wl dup ∗
      ⌜txnDepthOk (txnWireOf b.model) ∧ (txnRefusal (txnWireOf b.model) = none →
        txnNestOk (txnWireOf b.model) ∧
        (txn.txnReadonly (txnWireOf b.model) = true → txnModelIn (txnWireOf b.model)))⌝ ∗
      ⌜txn.txnReadonly (txnWireOf b.model) = false → KVOp.inWO wl (.txn (txnWireOf b.model))⌝ ∗
      (⌜txnRefusal (txnWireOf b.model) ≠ none⌝ ∨
      □?dup (⌜txn.txnReadonly (txnWireOf b.model) = true ∧ Q = fun _ => iprop(True)⌝ ∨
        (⌜txn.txnReadonly (txnWireOf b.model) = true ∧ txn.txnServedLocally (txnWireOf b.model) = false⌝ ∗
          □ AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
            <{ etcdKV γ σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>) ∨
        (⌜txn.txnReadonly (txnWireOf b.model) = false ∧ txn.txnPlainK (txnWireOf b.model)⌝ ∗
          AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
            <{ etcdKV γ (kvOpStep (.txn (txnWireOf b.model)) σ) ∗ ⌜kvRoom σ⌝, COMM Q σ }>) ∨
        -- (#90, ledger 2026-12-08) a leased writing transaction, at the revocable lease mode, over endpoints that
        -- serve `Txn` at the wide view spec (`isKvL`: the dist view's members)
        (⌜txn.txnReadonly (txnWireOf b.model) = false ∧ γ.lm = .revocable ∧ txnPlainL (txnWireOf b.model)⌝ ∗
            client.isKvL kv γ wl dup ∗
          AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
            <{ etcdKV γ (kvOpStep (.txn (txnWireOf b.model)) σ) ∗ ⌜kvRoom σ⌝, COMM Q σ }>))) ∗
      ⌜txnSizeOk (txnWireOf b.model)⌝) }}
    (App (Val (txn_ptr @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.txn.ty @!! go!"Commit"))
      (Val #()))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗ ∃ (m : TxnRespM) (σ : KVState), txnRespMsg resp m ∗
        (if txn.txnReadonly (txnWireOf b.model) then
          (if txn.txnServedLocally (txnWireOf b.model) then iprop(True) else iprop(□ Q σ)) else Q σ) ∗
        ⌜m.succeeded = (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (txnWireOf b.model)).1 ∧
          opRespsRel false ((txnWireOf b.model).branch m.succeeded) (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (txnWireOf b.model)).2.2 m.resps ∧
          m.hdr.revision = W64 ((if txn.txnReadonly (txnWireOf b.model) then σ.rev else
            (σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (txnWireOf b.model)).2.1).rev : Nat) : Int) ∧
          kvRevFits σ.rev ∧ kvLogOk σ ∧
          (txn.txnReadonly (txnWireOf b.model) = false →
            kvLogOk (σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (txnWireOf b.model)).2.1)) ∧
          ¬ txnRefusedAt (txnWireOf b.model) σ ∧
          (txn.txnReadonly (txnWireOf b.model) = false →
            txn.PathsLeaseOk σ.kvs σ.leases.ids ((txnWireOf b.model).branch m.succeeded)) ∧
          txnRefusal (txnWireOf b.model) = none⌝ ∗
        -- (U1 of `notes/k8s-compactor-plan.md`, 2026-11-04, the user's approval) a writing
        -- transaction's reply's revision reached (`kvRevLb`, as `kv.Put.spec`'s)
        client.txnRevLb γ (txnWireOf b.model) m) ∨
      (⌜err ≠ GoInterface.nil ∧ resp = null⌝ ∗ kvErr err ∗
        (⌜dup = false⌝ -∗ ∃ d : GoString, go_etcd_io.etcd.cache.v3.descIs err d ∗
          ((⌜d = go_etcd_io.etcd.cache.v3.keyNotFoundDesc⌝ -∗
              ∃ σ : KVState, Q σ ∗ ⌜txnRefusedAt (txnWireOf b.model) σ⌝) ∧
            ⌜d = go_etcd_io.etcd.cache.v3.dupKeyDesc ∨ d = go_etcd_io.etcd.cache.v3.tooManyOpsDesc →
              ∃ e : v3rpc.CheckErr,
                txnRefusal (txnWireOf b.model) = some e ∧ e.desc = d⌝)))) }}

end spec

end EtcdGrove
end Perennial

/-
`(*clientv3.kv).Put(ctx, key, val, opts...)` (`client/v3/kv.go`, translated for unit C1, the client meets the server). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.KVService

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

/-- `kv.Put(ctx, key, val, opts...)` on a `*kv` of etcd's KV `γ` (`isKv`: every endpoint registers etcd's KV methods at the
view specs, `kvRegsV`, which name no member; unless `dup`, no endpoint refuses a write, `kvDupNR`):
`kv.Do` of `OpPut(key, val, opts...)` (`opts`: the models of the Go options `opts...` (`WithPrevKV()`, ...), one transformer of the operation each, `optsAt`
ties the slice `opts_sl` of their closures to them; `[]` for none), options that do not make `OpPut` panic nor change
the operation's type, a put with no lease (etcd's `Put` spec covers no other),
with the caller's atomic update of `γ`'s state by the put the server
reads (`putWireOf`; `kvOpStep`), persistent if the client's writes may be delivered more than once
(`□?dup`); the error through `ContextError`:
`nil` and the reply's message `m` with `Q σ` for the state `σ` the update fired at, the reply's
revision `σ`'s next and its previous key-value the key's record in `σ`'s current store if asked,
`σ` and the state after the put well-formed small logs' states (`kvLogOk`, D48), the put not
refused at `σ` (`putRefusedAt`; kvscw, #84, 2026-12-06), and the KV has
reached the reply's revision (`kvRevLb`, persistent: what a later `Compact` takes; the client's
`kv.Compact`, 2026-11-01); or a client error
(`kvErr`) and no reply, with (kvscw, #84, 2026-12-06), for a client that sends a write once
(`dup = false`), the error's description, never a transaction's refusal's (`ErrDuplicateKey`,
`ErrTooManyOps`: etcd's handlers answer them only to a `Txn`; kvscw, 2026-12-06), and at key-not-found's (`err == rpctypes.ErrKeyNotFound`:
`refusalOut_keyNotFound`; etcd's apply refusing a flagged put, `IgnoreValue`/`IgnoreLease`, of a missing
key) the update fired at a state where the put is refused (`putRefusedAt`): a linearization of the
refusal, the store unchanged (`kvOpStep` leaves it). The request fits a gRPC message (`opSizeOk`; 2026-10-30, `grpcInvokerOk`).
The update's commit is told the revision's room (`kvRoom σ`; 2026-11-05, H-rr1).
(FIT (A) step 2, #81, S-3) `isKvW kv γ wl dup`: the `*kv` of a cluster whose members registered at the workload
`wl`, and the put within it (`KVOp.inWO wl`); at `wl = none`, `isKv` and no restriction (`isKv_W`, `KVOp.inWO_none`). -/
abbrev kv.Put.spec : Prop :=
  ∀ (kv : Loc) (γ : KVNames) (wl : Option KVWl) (dup : Bool) (ctx : GoInterfaceOk)
    (ctx_desc : context.ContextDesc (IProp GF)) (key val : GoString) (opts_sl : GoSlice)
    (opts : List (OpFull → OpFull)) (Q : KVState → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (isKvW kv γ wl dup ∗
      ctxOk ctx ctx_desc ∗ ctxErrClient ctx ctx_desc ∗ optsAt opts_sl opts ∗
      ⌜¬ (opPutModel key val opts).putPanics ∧ (opPutModel key val opts).t = W64 2 ∧
        (putWireOf (opPutModel key val opts)).leaseID = W64 0 ∧
        KVOp.inWO wl (.put (putWireOf (opPutModel key val opts)))⌝ ∗
      □?dup (AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γ (kvOpStep (.put (putWireOf (opPutModel key val opts))) σ) ∗ ⌜kvRoom σ⌝, COMM Q σ }>) ∗
      ⌜opSizeOk (opPutModel key val opts)⌝) }}
    (App (App (App (App (Val (kv @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!!
        go!"Put")) (Val #(GoInterface.ok ctx))) (Val #key)) (Val #val)) (Val #opts_sl))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗ ∃ (m : PutRespM) (σ : KVState), putRespMsg resp m ∗ Q σ ∗
        ⌜m.hdr.revision = W64 ((σ.rev + 1 : Nat) : Int) ∧
          m.prev = (if (putWireOf (opPutModel key val opts)).base.prevKV then
            (σ.store.lookup (putWireOf (opPutModel key val opts)).key).map (KVRec.toKv (putWireOf (opPutModel key val opts)).key) else none) ∧
          kvRevFits (σ.rev + 1) ∧ kvLogOk σ ∧
          kvLogOk (kvOpStep (.put (putWireOf (opPutModel key val opts))) σ) ∧
          ¬ putRefusedAt (putWireOf (opPutModel key val opts)) σ⌝ ∗
        kvRevLb γ m.hdr.revision) ∨
      (⌜err ≠ GoInterface.nil ∧ resp = null⌝ ∗ kvErr err ∗
        (⌜dup = false⌝ -∗ ∃ d : GoString, go_etcd_io.etcd.cache.v3.descIs err d ∗
          ⌜d ≠ go_etcd_io.etcd.cache.v3.dupKeyDesc ∧ d ≠ go_etcd_io.etcd.cache.v3.tooManyOpsDesc⌝ ∗
          (⌜d = go_etcd_io.etcd.cache.v3.keyNotFoundDesc⌝ -∗
            ∃ σ : KVState, Q σ ∗ ⌜putRefusedAt (putWireOf (opPutModel key val opts)) σ⌝)))) }}

end spec

end EtcdGrove
end Perennial

/-
Lean-first (no Rocq counterpart).

# The Kubernetes client over a client of one KV (k8s-dist K8-24)

The in-process specs of `kubernetes.Client`'s calls (`Client__Get.lean`, ...) take `New`'s client of
the in-process members (`isNewClient` with the members' registrations, `kvRegsAt`). A client of a
cluster view across machines is only a client of the view's KV: its `KV` field's `*kv` is a client of
one KV `γ` sending a write at most once (`client.isKv api γ false`, from `isKv_of_kvClientAt`, stage
B′). `kvClientIs cl γ` is that handle; the `…Kv` specs (`Client__GetKv.lean`, ...) state the four
calls over it, as the dist `K`'s laws will take them (`K8sEtcd.Laws`, `EtcdClient.lean`, at
`K.kvs = [γ]`).

**GAP-1's hypothesis** (`kvGetFuture.law`): `kv.Get.spec` over `isKv` says of an error only `kvErr`; the
`get`/`list` laws owe, for a non-empty key, that a future-revision error comes with a linearized read at
a state below the revision asked (`k8s.rangeErrSound`). In process it is proved (`rangeErrReply_future`);
across machines the view's Range registration (`etcdSvcRest`'s `etcdRangeSpecV`) does not carry it
(`notes/k8s-dist-k8-scope.md`, "K8-23 plan"). `kvGetFuture.law` is `kv.Get.spec` with that soundness in
its error arm and the reply's key-value slice owned (`rangeRespMsgO`, as `kv.Do.spec` gives it and
`K8sEtcd.Laws.list`/`kvGet` need it; `kv.Get.spec` makes it persistent), for a checked linearizable range; the `Get`/`List` proofs over `isKv` take it as a
hypothesis; since K8-51 it is proved (`kvGetFuture.law_of_specG`, `KvGetFuture.lean`, from the view's
`Range` spec's future arm, `etcdRangeSpecV`), and linked (`kvGetFuture_law_holds`, `KvLinked.lean`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.kubernetes.ListPage
public import Spec.go_etcd_io.etcd.client.v3.kv__Get

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace kubernetes

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver EtcdGrove.k8s

/-- A well-formed small log's state has short values. -/
theorem kvLogOk_vals [GooseExts] {σ : KVState} (h : kvLogOk σ) :
    ∀ v ∈ σ.kvs, v.value.length ≤ etcdKeyMax := by
  have he : σ.kvs = (kvStateOf σ.log σ.leases).kvs := congrArg KVState.kvs h.1
  rw [he, kvStateOf_kvs]
  exact mvcc.stateAfter_vals (kvLogOk_keys h)

/-- The revision a range reads is at most the state's, when the revision asked is. -/
theorem readRev_le_of [GooseExts] {σ : KVState} {rev : w64} (h : sint.Z rev ≤ (σ.rev : Int)) :
    σ.readRev rev ≤ σ.rev := by
  unfold KVState.readRev
  split
  · exact Nat.le_refl _
  · unfold sint.nat; word

/-- `List`'s range passes the server's checks when its start key is not empty. -/
theorem rangeCheck_page [GooseExts] (pfx start : GoString) (rev lim : w64) (hk : start ≠ []) :
    v3rpc.rangeCheck (pageOp pfx start rev lim) = none := by
  unfold v3rpc.rangeCheck
  simp [txn.rangeOpOf, hk, v3rpc.sortOrderKnown, v3rpc.sortTargetKnown]

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **The client `cl`'s `KV` is a client of the KV `γ` sending a write at most once** (persistent;
see the file header). -/
def kvClientIs (cl : Loc) (γ : KVNames) : IProp GF :=
  iprop(∃ api : Loc, EtcdGrove.clientF cl go!"KV" ↦□
      interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty) #api ∗
    client.isKv api γ false)

/-- (moved from `Client__List.lean`, for the import tiers) -/
theorem sepL2_of_kvsIs (ps : List Loc) (kvs : List EtcdKv) :
    txn.kvsIs (GF := GF) ps kvs ⊢ [∗list] q;kv ∈ ps;kvs, txn.kvIs q kv := by
  unfold txn.kvsIs
  iintro ⟨%Hl, #H⟩
  iapply BigSepL2.bigSepL2_intro
  isplit
  · ipureintro; exact Hl
  imodintro
  iintro %k %p %v %Hp %Hv
  iapply H $$ %k %p %v %Hp %Hv

instance kvClientIs_persistent (cl : Loc) (γ : KVNames) : Persistent (kvClientIs (GF := GF) cl γ) := by
  unfold kvClientIs; infer_instance

/-- **GAP-1's hypothesis** (see the file header): `kv.Get.spec` with the reply owned, whose error, for a range the server's
check passes (`v3rpc.rangeCheck`) and that is linearizable, is sound for the future revision
(`k8s.rangeErrSound` at the revision asked, of the read update `Q`). On a client that sends a write at most once
(`isKv … false`, K8-51: its `kvWriteNR` also says no endpoint refuses `Range`, which the error outcome needs,
`ifcErrOut`); proved by `kvGetFuture.law_of_specG` (`KvGetFuture.lean`). -/
abbrev kvGetFuture.law : Prop :=
  ∀ (kv : Loc) (γ : KVNames) (ctx : GoInterfaceOk)
    (ctx_desc : context.ContextDesc (IProp GF)) (key : GoString) (opts_sl : GoSlice)
    (opts : List (OpFull → OpFull)) (R : IProp GF) (Q : KVState → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (client.isKv kv γ false ∗
      ctxOk ctx ctx_desc ∗ ctxErrClient ctx ctx_desc ∗ optsAtRes opts_sl opts R ∗ R ∗
      sortNamesIf (opGetModel key opts).base.sortSet ∗
      ⌜¬ opGetPanics opts ∧ (opGetModel key opts).t = W64 1⌝ ∗
      □ (⌜Q = fun _ => iprop(True)⌝ ∨ (⌜(rangeWireOf (opGetModel key opts)).base.serializable = false⌝ ∗
        AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γ σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>)) ∗
      ⌜opSizeOk (opGetModel key opts)⌝) }}
    (App (App (App (Val (kv @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!!
        go!"Get")) (Val #(GoInterface.ok ctx))) (Val #key)) (Val #opts_sl))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (R ∗ ((⌜err = GoInterface.nil⌝ ∗ ∃ (m : EtcdGrove.RangeRespM) (σ : KVState), EtcdGrove.rangeRespMsgO resp m ∗
          (if (rangeWireOf (opGetModel key opts)).base.serializable then iprop(True) else iprop(□ Q σ)) ∗
          ⌜sint.Z (rangeWireOf (opGetModel key opts)).base.rev ≤ (σ.rev : Int) ∧
            txn.srvRangeOk (rangeWireOf (opGetModel key opts)) (σ.at (σ.readRev (rangeWireOf (opGetModel key opts)).base.rev)).kvs m.kvs m.more ∧
            m.count = txn.srvCount (rangeWireOf (opGetModel key opts)) (σ.at (σ.readRev (rangeWireOf (opGetModel key opts)).base.rev)).kvs true ∧
            m.hdr.revision = W64 (σ.rev : Int) ∧ kvRevFits σ.rev ∧ kvLogOk σ⌝) ∨
        (⌜err ≠ GoInterface.nil ∧ resp = null⌝ ∗ EtcdGrove.kvErr err ∗
          (⌜v3rpc.rangeCheck (rangeWireOf (opGetModel key opts)) = none ∧
              (rangeWireOf (opGetModel key opts)).base.serializable = false⌝ →
            k8s.rangeErrSound (rangeWireOf (opGetModel key opts)).base.rev (fun _ σ => Q σ) err)))) }}

end defs

end kubernetes
end EtcdGrove
end Perennial

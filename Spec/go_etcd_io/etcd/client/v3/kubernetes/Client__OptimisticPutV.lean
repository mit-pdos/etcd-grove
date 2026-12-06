/-
`kubernetes.Client.OptimisticPut` (`client/v3/kubernetes/client.go`): the one spec (k8s-dist K8-61, the design
`/shared/tmp/k8-59/client-design.md`), over a client view `W` (`ClientView`,
`Proof/go_etcd_io/etcd/client/v3/kubernetes/View.lean`) with its laws `kvField` and `txnLaws` as premises:
the in-process `Client.OptimisticPut.spec` (`Client__OptimisticPut.lean`, whose header explains the transaction and its
answer) with `□ W.handle kc.Client'` for `New`'s client, `clientWriteOnce` and the members' registrations
(persistent: the proof reads the client's `KV` field and starts the transaction from the handle), and the
update at each of `W.kvs`. The in-process spec is its instance at `inProcView` with `clientWriteOnce`
(`Client.OptimisticPut.wp_proof`); the dist cluster's client's at its single-KV view. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.kubernetes.View
public import Spec.go_etcd_io.etcd.client.v3.kubernetes.Client__OptimisticPut
public import GeneratedProof.go_etcd_io.etcd.client.v3.kubernetes

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace kubernetes

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.kubernetes.Assumptions]

/-- See the file header. -/
abbrev Client.OptimisticPut.specV : Prop :=
  ∀ [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (kc : go_etcd_io.etcd.client.v3.kubernetes.Client) (W : ClientView GF) (wl : Option KVWl) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (key : GoString) (vsl : GoSlice) (val : GoString) (rev : w64)
    (opts : go_etcd_io.etcd.client.v3.kubernetes.PutOptions) (Q : KVState → IProp GF),
  -- (FIT (A) step 2, #81, S-7) the view's commit law within the workload `wl`, the write within it
  W.kvField → W.txnLaws wl → opts.LeaseID' = W64 0 →
  KVOp.inWO wl (.txn (optPutTxn key val rev opts.GetOnFailure')) → key.length ≤ opKeyMax → val.length ≤ opValMax →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.kubernetes ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (□ W.handle kc.Client' ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗ vsl ↦*□ val ∗
      ([∧list] γ ∈ W.kvs, kvOpAu1 γ (.txn (optPutTxn key val rev opts.GetOnFailure')) Q)) }}
    (App (App (App (App (App (Val (kc @!! go_etcd_io.etcd.client.v3.kubernetes.Client.ty @!!
      go!"OptimisticPut")) (Val #(GoInterface.ok ci))) (Val #key)) (Val #vsl)) (Val #rev))
      (Val #opts))
  {{ (resp : go_etcd_io.etcd.client.v3.kubernetes.PutResponse) (err : GoInterface),
      RET (PairV #resp #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗ ∃ σ : KVState, Q σ ∗
        ⌜resp.Succeeded' = (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs
            (optPutTxn key val rev opts.GetOnFailure')).1 ∧
          resp.Revision' =
            W64 ((kvOpStep (.txn (optPutTxn key val rev opts.GetOnFailure')) σ).rev : Int) ∧
          kvRevFits σ.rev ∧ ∀ v ∈ σ.kvs, v.value.length ≤ etcdKeyMax⌝ ∗
        (if opts.GetOnFailure' && !resp.Succeeded' then
          kvOut resp.KV' (single (σ.kvs.filter fun v => decide (v.key = key)))
        else iprop(⌜resp.KV' = null⌝))) ∨
      ⌜err ≠ GoInterface.nil⌝ ∗ ⌜clientErr err⌝ ∗ go_etcd_io.etcd.cache.v3.statusErrOk err ∗
        go_etcd_io.etcd.cache.v3.errCellOk err) }}

end spec

end kubernetes
end EtcdGrove
end Perennial

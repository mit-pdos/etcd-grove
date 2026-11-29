/-
`kubernetes.Client.OptimisticDelete` (`client/v3/kubernetes/client.go`): the one spec (k8s-dist K8-61, the design
`/shared/tmp/k8-59/client-design.md`), over a client view `W` (`ClientView`,
`Proof/go_etcd_io/etcd/client/v3/kubernetes/View.lean`) with its laws `kvField` and `txnLaws` as premises:
the in-process `Client.OptimisticDelete.spec` (`Client__OptimisticDelete.lean`, whose header explains the transaction and its
answer) with `□ W.handle kc.Client'` for `New`'s client, `clientWriteOnce` and the members' registrations
(persistent: the proof reads the client's `KV` field and starts the transaction from the handle), and the
update at each of `W.kvs`. The in-process spec is its instance at `inProcView` with `clientWriteOnce`
(`Client.OptimisticDelete.wp_proof`); the dist cluster's client's at its single-KV view. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.kubernetes.View
public import Spec.go_etcd_io.etcd.client.v3.kubernetes.Client__OptimisticDelete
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
abbrev Client.OptimisticDelete.specV : Prop :=
  ∀ [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (kc : go_etcd_io.etcd.client.v3.kubernetes.Client) (W : ClientView GF) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (key : GoString) (rev : w64)
    (opts : go_etcd_io.etcd.client.v3.kubernetes.DeleteOptions) (Q : KVState → IProp GF),
  W.kvField → W.txnLaws → key.length ≤ opKeyMax →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.kubernetes ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (□ W.handle kc.Client' ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗
      ([∧list] γ ∈ W.kvs, kvOpAu1 γ (.txn (optDelTxn key rev opts.GetOnFailure')) Q)) }}
    (App (App (App (App (Val (kc @!! go_etcd_io.etcd.client.v3.kubernetes.Client.ty @!!
      go!"OptimisticDelete")) (Val #(GoInterface.ok ci))) (Val #key)) (Val #rev)) (Val #opts))
  {{ (resp : go_etcd_io.etcd.client.v3.kubernetes.DeleteResponse) (err : GoInterface),
      RET (PairV #resp #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗ ∃ σ : KVState, Q σ ∗
        ⌜resp.Succeeded' = (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs
            (optDelTxn key rev opts.GetOnFailure')).1 ∧
          resp.Revision' =
            W64 ((kvOpStep (.txn (optDelTxn key rev opts.GetOnFailure')) σ).rev : Int) ∧
          kvRevFits σ.rev⌝ ∗
        (if opts.GetOnFailure' && !resp.Succeeded' then
          kvOut resp.KV' (single (σ.kvs.filter fun v => decide (v.key = key)))
        else iprop(⌜resp.KV' = null⌝))) ∨
      ⌜err ≠ GoInterface.nil⌝ ∗ ⌜clientErr err⌝ ∗ go_etcd_io.etcd.cache.v3.statusErrOk err ∗
        go_etcd_io.etcd.cache.v3.errCellOk err) }}

end spec

end kubernetes
end EtcdGrove
end Perennial

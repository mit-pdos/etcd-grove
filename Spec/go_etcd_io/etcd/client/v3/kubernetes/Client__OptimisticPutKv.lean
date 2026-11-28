/-
`kubernetes.Client.OptimisticPut` (`client/v3/kubernetes/client.go`) over a client of one KV `γ`
(`kvClientIs`, `Proof/go_etcd_io/etcd/client/v3/kubernetes/KvDefs.lean`; k8s-dist K8-24): the in-process
`Client.OptimisticPut.spec` (`Client__OptimisticPut.lean`, whose header explains the transaction and its answer) with
`kvClientIs kc.Client' γ` for `New`'s client of the members, `clientWriteOnce` and the members'
registrations (the client's `*kv` sends a write at most once: `isKv … false`), and the update at `γ`
only. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.kubernetes.KvDefs
public import Proof.go_etcd_io.etcd.client.v3.kubernetes.Base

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
abbrev Client.OptimisticPut.specKv : Prop :=
  ∀ [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (kc : go_etcd_io.etcd.client.v3.kubernetes.Client) (γ : KVNames) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (key : GoString) (vsl : GoSlice) (val : GoString) (rev : w64)
    (opts : go_etcd_io.etcd.client.v3.kubernetes.PutOptions) (Q : KVState → IProp GF),
  opts.LeaseID' = W64 0 → key.length ≤ opKeyMax → val.length ≤ opValMax →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.kubernetes ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (kvClientIs kc.Client' γ ∗
      ctxOk ci cd ∗ ctxErrClient ci cd ∗ vsl ↦*□ val ∗
      kvOpAu1 γ (.txn (optPutTxn key val rev opts.GetOnFailure')) Q) }}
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

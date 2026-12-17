/-
`kubernetes.Client.Get(ctx, key, opts)` (`client/v3/kubernetes/client.go:47-57`): the one spec (k8s-dist
K8-60, the design `/shared/tmp/k8-59/client-design.md`), over a client view `W` (`ClientView`,
`Proof/go_etcd_io/etcd/client/v3/kubernetes/View.lean`) with its laws `kvField` and `rangeLaw` as premises:
the in-process `Client.Get.spec` (`Client__Get.lean`, whose header explains the prophecy and the answer)
with `W.handle kc.Client'` for `New`'s client and the members' registrations, the read update at each of
`W.kvs`, and the error's future-revision soundness for a non-empty key on a `W.live` client. The
in-process spec is its instance at `inProcView` (`Client.Get.wp_proof`); the dist cluster's client's
(`K8sEtcd.Laws.get`) at its single-KV view. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.kubernetes.View
public import Spec.go_etcd_io.etcd.client.v3.kubernetes.Client__Get
public import Proof.go_etcd_io.etcd.client.v3.kubernetes.Base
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
abbrev Client.Get.specV : Prop :=
  ∀ [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (kc : go_etcd_io.etcd.client.v3.kubernetes.Client)
    (W : ClientView GF) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (key : GoString)
    (opts : go_etcd_io.etcd.client.v3.kubernetes.GetOptions) (Q : w64 → w64 → KVState → IProp GF),
  W.kvField → W.rangeLaw → 0 ≤ sint.Z opts.Revision' → key.length ≤ opKeyMax →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.kubernetes ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (W.handle kc.Client' ∗
      ctxOk ci cd ∗ ctxErrClient ci cd ∗
      (∀ R m, |==> □ [∧list] γ ∈ W.kvs, ⌜Q R m = fun _ => iprop(True)⌝ ∨ kvReadAu γ (Q R m))) }}
    (App (App (App (Val (kc @!! go_etcd_io.etcd.client.v3.kubernetes.Client.ty @!! go!"Get"))
      (Val #(GoInterface.ok ci))) (Val #key)) (Val #opts))
  {{ (resp : go_etcd_io.etcd.client.v3.kubernetes.GetResponse) (err : GoInterface),
      RET (PairV #resp #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗ ∃ σ : KVState,
        □ Q (W64 (σ.rev : Int)) (modAtRev key σ opts.Revision') σ ∗
        ⌜resp.Revision' = W64 (σ.rev : Int) ∧ σ.readRev opts.Revision' ≤ σ.rev ∧ kvRevFits σ.rev ∧
          ∀ v ∈ σ.kvs, v.value.length ≤ etcdKeyMax⌝ ∗
        kvOut resp.KV' (mvcc.findKey key (σ.at (σ.readRev opts.Revision')).kvs)) ∨
      ⌜err ≠ GoInterface.nil⌝ ∗ ⌜clientErr err⌝ ∗ go_etcd_io.etcd.cache.v3.statusErrOk err ∗
        go_etcd_io.etcd.cache.v3.errCellOk err ∗
        (⌜key ≠ []⌝ → W.live -∗
          k8s.rangeErrSound opts.Revision' (fun R σ => ∃ m, Q R m σ) err)) }}

end spec

end kubernetes
end EtcdGrove
end Perennial

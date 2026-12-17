/-
`kubernetes.Client.List(ctx, prefix, opts)` (`client/v3/kubernetes/client.go:59-73`): the one spec (k8s-dist
K8-61, the design `/shared/tmp/k8-59/client-design.md`), over a client view `W` (`ClientView`,
`Proof/go_etcd_io/etcd/client/v3/kubernetes/View.lean`) with its laws `kvField` and `rangeLaw` as premises:
the in-process `Client.List.spec` (`Client__List.lean`, whose header explains the page, the continue-key
premise and the prophecy) with `W.handle kc.Client'` for `New`'s client and the members' registrations, the
read update at each of `W.kvs`, and the error's future-revision soundness for a non-empty prefix on a
`W.live` client. The in-process spec is its instance at `inProcView` (`Client.List.wp_proof`); the dist
cluster's client's at its single-KV view. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.kubernetes.View
public import Spec.go_etcd_io.etcd.client.v3.kubernetes.Client__List
public import GeneratedProof.go_etcd_io.etcd.client.v3.kubernetes

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace kubernetes

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver EtcdGrove.k8s

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.kubernetes.Assumptions]

/-- See the file header. -/
abbrev Client.List.specV : Prop :=
  ∀ [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (kc : go_etcd_io.etcd.client.v3.kubernetes.Client) (W : ClientView GF)
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (pfx : GoString)
    (opts : go_etcd_io.etcd.client.v3.kubernetes.ListOptions) (Q : w64 → KVState → IProp GF),
  W.kvField → W.rangeLaw → pfx.length ≤ opKeyMax → opts.Continue'.length ≤ opKeyMax →
  0 ≤ sint.Z opts.Revision' → 0 ≤ sint.Z opts.Limit' → (opts.Continue' = [] ∨ pfx <+: opts.Continue') →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.kubernetes ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (W.handle kc.Client' ∗
      ctxOk ci cd ∗ ctxErrClient ci cd ∗
      (∀ R, |==> □ [∧list] γ ∈ W.kvs, ⌜Q R = fun _ => iprop(True)⌝ ∨ kvReadAu γ (Q R))) }}
    (App (App (App (Val (kc @!! go_etcd_io.etcd.client.v3.kubernetes.Client.ty @!! go!"List"))
      (Val #(GoInterface.ok ci))) (Val #pfx)) (Val #opts))
  {{ (resp : go_etcd_io.etcd.client.v3.kubernetes.ListResponse) (err : GoInterface),
      RET (PairV #resp #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗ ∃ σ : KVState, □ Q (W64 (σ.rev : Int)) σ ∗
        ⌜σ.readRev opts.Revision' ≤ σ.rev ∧ kvRevFits σ.rev⌝ ∗
        listRespIs resp σ pfx true opts.Revision' opts.Limit'
          (if opts.Continue' = [] then pfx else opts.Continue')) ∨
      (⌜err ≠ GoInterface.nil⌝ ∗ ⌜clientErr err⌝ ∗ go_etcd_io.etcd.cache.v3.statusErrOk err ∗
        go_etcd_io.etcd.cache.v3.errCellOk err ∗
        (⌜pfx ≠ []⌝ → W.live -∗ rangeErrSound opts.Revision' Q err))) }}

end spec

end kubernetes
end EtcdGrove
end Perennial

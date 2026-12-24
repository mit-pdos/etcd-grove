/-
`kubernetes.Client.Count(ctx, prefix, _)` (`client/v3/kubernetes/client.go:91-97`): the one spec, over a
client view `W` (`ClientView`, `Proof/go_etcd_io/etcd/client/v3/kubernetes/View.lean`) with its laws
`kvField` and `rangeLaw` as premises, as `Client.List.specV` (`Client__ListV.lean`). The in-process spec is its
instance at `inProcView` (`Client.Count.wp_proof`); the dist cluster's client's at its single-KV view.

The answer is the number of keys under the prefix in the store at the state `σ` the read's update fired at: the
same count as a `List`'s of the prefix without a start key (`k8s.fromL`; `k8s.fromL_kp` for a non-empty prefix:
all its keys). An empty prefix is `WithPrefix`'s range from `"\x00"`: every non-empty key. `Count` returns no
revision, so the caller's update `Q` is of the state alone (no prophecy). An error returns 0 and settles nothing
of the store; from a `W.live` client it is neither `ErrFutureRev` nor `ErrCompacted` (`rangeErrSound` at
revision 0). No premise on the prefix but its size. `SpecPlan`'s `Kube.CountTriple` over this view. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.kubernetes.View
public import Proof.go_etcd_io.etcd.client.v3.kubernetes.ListPage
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
abbrev Client.Count.specV : Prop :=
  ∀ [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (kc : go_etcd_io.etcd.client.v3.kubernetes.Client) (W : ClientView GF)
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (pfx : GoString)
    (opts : go_etcd_io.etcd.client.v3.kubernetes.CountOptions) (Q : KVState → IProp GF),
  W.kvField → W.rangeLaw → pfx.length ≤ opKeyMax →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.kubernetes ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (W.handle kc.Client' ∗
      ctxOk ci cd ∗ ctxErrClient ci cd ∗
      □ ([∧list] γ ∈ W.kvs, ⌜Q = fun _ => iprop(True)⌝ ∨ kvReadAu γ Q)) }}
    (App (App (App (Val (kc @!! go_etcd_io.etcd.client.v3.kubernetes.Client.ty @!! go!"Count"))
      (Val #(GoInterface.ok ci))) (Val #pfx)) (Val #opts))
  {{ (n : w64) (err : GoInterface),
      RET (PairV #n #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗ ∃ σ : KVState, □ Q σ ∗
        ⌜kvRevFits σ.rev ∧
          n = W64 ((fromL σ.store pfx true (if pfx = [] then [W8 0] else pfx)).length : Int)⌝) ∨
      (⌜err ≠ GoInterface.nil ∧ n = W64 0⌝ ∗ ⌜clientErr err⌝ ∗ go_etcd_io.etcd.cache.v3.statusErrOk err ∗
        go_etcd_io.etcd.cache.v3.errCellOk err ∗
        (W.live -∗ rangeErrSound (W64 0) (fun _ => Q) err))) }}

end spec

end kubernetes
end EtcdGrove
end Perennial

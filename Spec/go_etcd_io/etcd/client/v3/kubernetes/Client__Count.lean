/-
`kubernetes.Client.Count(ctx, prefix, _)` (`client/v3/kubernetes/client.go:91-97`) of `New`'s client of the
members `ms`: `Client.Count.specV` (`Client__CountV.lean`, whose header explains the answer) at the in-process view,
as `Client.List.spec`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.kubernetes.ListPage
public import Proof.go_etcd_io.etcd.client.v3.kubernetes.Defs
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
abbrev Client.Count.spec : Prop :=
  ∀ [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (kc : go_etcd_io.etcd.client.v3.kubernetes.Client) (ms : List (client.SrvAt GF)) (V : client.WEnv GF)
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (pfx : GoString)
    (opts : go_etcd_io.etcd.client.v3.kubernetes.CountOptions) (Q : KVState → IProp GF),
  pfx.length ≤ opKeyMax →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.kubernetes ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (isNewClient kc.Client' (ms.map client.SrvAt.addr) V ∗ ([∗list] x ∈ ms, client.kvRegsAt x) ∗
      ctxOk ci cd ∗ ctxErrClient ci cd ∗
      □ ([∧list] x ∈ ms, ⌜Q = fun _ => iprop(True)⌝ ∨ kvReadAu x.γr.kv Q)) }}
    (App (App (App (Val (kc @!! go_etcd_io.etcd.client.v3.kubernetes.Client.ty @!! go!"Count"))
      (Val #(GoInterface.ok ci))) (Val #pfx)) (Val #opts))
  {{ (n : w64) (err : GoInterface),
      RET (PairV #n #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗ ∃ σ : KVState, □ Q σ ∗
        ⌜kvRevFits σ.rev ∧
          n = W64 ((fromL σ.store pfx true (if pfx = [] then [W8 0] else pfx)).length : Int)⌝) ∨
      (⌜err ≠ GoInterface.nil ∧ n = W64 0⌝ ∗ ⌜clientErr err⌝ ∗ go_etcd_io.etcd.cache.v3.statusErrOk err ∗
        go_etcd_io.etcd.cache.v3.errCellOk err ∗
        (noRefusalFor go!"/etcdserverpb.KV/Range" (ms.map client.SrvAt.addr) -∗
          rangeErrSound (W64 0) (fun _ => Q) err))) }}

end spec

end kubernetes
end EtcdGrove
end Perennial

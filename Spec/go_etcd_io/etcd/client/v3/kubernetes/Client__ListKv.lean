/-
`kubernetes.Client.List(ctx, prefix, opts)` (`client/v3/kubernetes/client.go`) over a client of one
KV `γ` (`kvClientIs`, `Proof/go_etcd_io/etcd/client/v3/kubernetes/KvDefs.lean`; k8s-dist K8-24): the
in-process `Client.List.spec` (`Client__List.lean`, whose header explains the page and the prophecy)
with `kvClientIs kc.Client' γ` for `New`'s client of the members and their registrations, the read
update at `γ` only, and the error's future-revision soundness for a non-empty prefix unconditional.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.kubernetes.KvDefs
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
abbrev Client.List.specKv : Prop :=
  ∀ [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (kc : go_etcd_io.etcd.client.v3.kubernetes.Client) (γ : KVNames)
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (pfx : GoString)
    (opts : go_etcd_io.etcd.client.v3.kubernetes.ListOptions) (Q : w64 → KVState → IProp GF),
  pfx.length ≤ opKeyMax → opts.Continue'.length ≤ opKeyMax →
  0 ≤ sint.Z opts.Revision' → 0 ≤ sint.Z opts.Limit' → (opts.Continue' = [] ∨ pfx <+: opts.Continue') →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.kubernetes ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (kvClientIs kc.Client' γ ∗
      ctxOk ci cd ∗ ctxErrClient ci cd ∗
      (∀ R, |==> □ (⌜Q R = fun _ => iprop(True)⌝ ∨ kvReadAu γ (Q R)))) }}
    (App (App (App (Val (kc @!! go_etcd_io.etcd.client.v3.kubernetes.Client.ty @!! go!"List"))
      (Val #(GoInterface.ok ci))) (Val #pfx)) (Val #opts))
  {{ (resp : go_etcd_io.etcd.client.v3.kubernetes.ListResponse) (err : GoInterface),
      RET (PairV #resp #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗ ∃ σ : KVState, □ Q (W64 (σ.rev : Int)) σ ∗
        ⌜σ.readRev opts.Revision' ≤ σ.rev ∧ kvRevFits σ.rev⌝ ∗
        listRespIs resp σ pfx true opts.Revision' opts.Limit'
          (if opts.Continue' = [] then pfx else opts.Continue')) ∨
      (⌜err ≠ GoInterface.nil⌝ ∗ ⌜clientErr err⌝ ∗ go_etcd_io.etcd.cache.v3.statusErrOk err ∗
        go_etcd_io.etcd.cache.v3.errCellOk err ∗
        (⌜pfx ≠ []⌝ → rangeErrSound opts.Revision' Q err))) }}

end spec

end kubernetes
end EtcdGrove
end Perennial

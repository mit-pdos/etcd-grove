/- Linearizable reads through the gRPC proxy bypass the cache lookup. -/
module

public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.RangeRequestToOp
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeRequest
public import Proof.github_com.prometheus.client_golang.prometheus.Metric

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI EtcdPb
open go_etcd_io.etcd.server.v3.proxy.grpcproxy (kvProxy cacheKeys)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

/-- Do sees the original consistency mode. Only a successful read supplies the
resources for Add, which takes the same response and a serializable copy of the
request. The caller chooses the resources passed on to Size and the post Q. -/
def rangeCalls (p : Loc) (ctx : GoInterface) (r : RangeReqC)
    (Q : go_etcd_io.etcd.client.v3.OpResponse → GoInterface → IProp GF) : IProp GF :=
  iprop(∃ (c g v : GoInterfaceOk) (P : IProp GF)
      (A I : go_etcd_io.etcd.client.v3.OpResponse → IProp GF),
    p.[kvProxy, go!"cache"] ↦□ GoInterface.ok c ∗
    p.[kvProxy, go!"kv"] ↦□ GoInterface.ok v ∗
    globalAddr cacheKeys ↦□ GoInterface.ok g ∗ prometheus.metric.gaugeSetSpec g ∗ P ∗
    (∀ op : go_etcd_io.etcd.client.v3.Op,
      {{ P ∗ opFullAt op (proxyRange (rangeReqToM r)) }}
        (App (App (Val #(methods v.ty go!"Do" v.v)) (Val #ctx)) (Val #op))
      {{ (resp : go_etcd_io.etcd.client.v3.OpResponse) (err : GoInterface),
         RET (PairV #resp #err);
         (⌜err ≠ GoInterface.nil⌝ ∗ Q resp err) ∨ (⌜err = GoInterface.nil⌝ ∗ A resp) }}) ∗
    (∀ (q : Loc) (resp : go_etcd_io.etcd.client.v3.OpResponse),
      {{ A resp ∗ ⌜rangeReqSize {r with serializable := true} < 2 ^ 48⌝ ∗
         rangeReqDecC q {r with serializable := true} }}
        (App (App (Val #(methods c.ty go!"Add" c.v)) (Val #q)) (Val #resp.get'))
      {{ RET #(); I resp }}) ∗
    (∀ resp : go_etcd_io.etcd.client.v3.OpResponse,
      {{ I resp }} (App (Val #(methods c.ty go!"Size" c.v)) (Val #()))
      {{ (n : w64), RET #n; Q resp GoInterface.nil }}))

abbrev kvProxy.Range.spec : Prop :=
  ∀ (p : Loc) (ctx : GoInterface) (q : Loc) (r : RangeReqC)
    (Q : go_etcd_io.etcd.client.v3.OpResponse → GoInterface → IProp GF),
  r.serializable = false →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
     rangeReqRoC q r ∗ rangeCalls p ctx r Q }}
    (App (App (Val (p @!! go.GoType.PointerType kvProxy.ty @!! go!"Range")) (Val #ctx)) (Val #q))
  {{ (out : Loc) (err : GoInterface), RET (PairV #out #err);
     ∃ resp : go_etcd_io.etcd.client.v3.OpResponse,
       ⌜(err = GoInterface.nil ∧ out = resp.get') ∨ (err ≠ GoInterface.nil ∧ out = null)⌝ ∗
       Q resp err }}

end Perennial.EtcdGrove.grpcproxy

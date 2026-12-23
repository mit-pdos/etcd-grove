/- Interface calls made by the gRPC proxy before and during a write. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.Base
public import Proof.go_etcd_io.etcd.client.v3.InvKVConn
public import Proof.github_com.prometheus.client_golang.prometheus.Metric

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI
open go_etcd_io.etcd.server.v3.proxy.grpcproxy (kvProxy cacheKeys)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

/-- The cache receives the decoded key and range end before the client sees the
operation. The caller chooses the resources passed from Invalidate to Size and
then to Do. In particular, Do may require evidence of the earlier invalidation.
The gauge only observes Size. Q describes the full client response and error. -/
def writeCalls (p : Loc) (ctx : GoInterface) (o : OpFull)
    (Q : go_etcd_io.etcd.client.v3.OpResponse → GoInterface → IProp GF) : IProp GF :=
  iprop(∃ (c g v : GoInterfaceOk) (P I D : IProp GF),
    p.[kvProxy, go!"cache"] ↦□ GoInterface.ok c ∗
    p.[kvProxy, go!"kv"] ↦□ GoInterface.ok v ∗
    globalAddr cacheKeys ↦□ GoInterface.ok g ∗ prometheus.metric.gaugeSetSpec g ∗ P ∗
    (∀ (k e : GoSlice),
      {{ P ∗ k ↦*□ o.key ∗ e ↦*□ o.base.rangeEnd }}
        (App (App (Val #(methods c.ty go!"Invalidate" c.v)) (Val #k)) (Val #e))
      {{ RET #(); I }}) ∗
    ({{ I }} (App (Val #(methods c.ty go!"Size" c.v)) (Val #()))
      {{ (n : w64), RET #n; D }}) ∗
    (∀ op : go_etcd_io.etcd.client.v3.Op,
      {{ D ∗ opFullAt op o }}
        (App (App (Val #(methods v.ty go!"Do" v.v)) (Val #ctx)) (Val #op))
      {{ (r : go_etcd_io.etcd.client.v3.OpResponse) (err : GoInterface),
         RET (PairV #r #err); Q r err }}))

end Perennial.EtcdGrove.grpcproxy

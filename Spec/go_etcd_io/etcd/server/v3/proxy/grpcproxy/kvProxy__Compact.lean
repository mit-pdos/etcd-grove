/- Forward the revision and physical flag of a frozen compaction request.
The cache sees successful compactions only. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.Base
public import Spec.go_etcd_io.etcd.client.v3.WithCompactPhysical
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbCompactionRequest
public import Proof.github_com.prometheus.client_golang.prometheus.Metric

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI EtcdPb
open go_etcd_io.etcd.server.v3.proxy.grpcproxy (kvProxy cacheKeys)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

/-- The variadic argument is nil for an ordinary compaction. A physical
compaction passes exactly one option, which sets the physical bit. -/
def compactOptions (s : GoSlice) (physical : Bool) : IProp GF :=
  if physical then iprop(∃ f : GoFunc, s ↦* [f] ∗ compactPhysical f)
  else iprop(⌜s = slice.nil⌝)

/-- The caller chooses the state A after a successful client call and
the state I observed by Size. On success the cache compacts at the same
revision before Size. On failure Size receives the client state directly. -/
def compactCalls (p : Loc) (ctx : GoInterface) (r : CompactReqC)
    (Q : Loc → GoInterface → IProp GF) : IProp GF :=
  iprop(∃ (c g v : GoInterfaceOk) (P : IProp GF)
      (A : Loc → IProp GF) (I : Loc → GoInterface → IProp GF),
    p.[kvProxy, go!"cache"] ↦□ GoInterface.ok c ∗
    p.[kvProxy, go!"kv"] ↦□ GoInterface.ok v ∗
    globalAddr cacheKeys ↦□ GoInterface.ok g ∗ prometheus.metric.gaugeSetSpec g ∗ P ∗
    (∀ opts : GoSlice,
      {{ P ∗ compactOptions opts r.physical }}
        (App (App (App (Val #(methods v.ty go!"Compact" v.v)) (Val #ctx))
          (Val #r.revision)) (Val #opts))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
         (⌜err = GoInterface.nil⌝ ∗ A resp) ∨ (⌜err ≠ GoInterface.nil⌝ ∗ I resp err) }}) ∗
    (∀ resp : Loc,
      {{ A resp }} (App (Val #(methods c.ty go!"Compact" c.v)) (Val #r.revision))
      {{ RET #(); I resp GoInterface.nil }}) ∗
    (∀ (resp : Loc) (err : GoInterface),
      {{ I resp err }} (App (Val #(methods c.ty go!"Size" c.v)) (Val #()))
      {{ (n : w64), RET #n; Q resp err }}))

abbrev kvProxy.Compact.spec : Prop :=
  ∀ (p : Loc) (ctx : GoInterface) (q : Loc) (r : CompactReqC)
    (Q : Loc → GoInterface → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
     compactReqRoC q r ∗ compactCalls p ctx r Q }}
    (App (App (Val (p @!! go.GoType.PointerType kvProxy.ty @!! go!"Compact")) (Val #ctx)) (Val #q))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); Q resp err }}

end Perennial.EtcdGrove.grpcproxy

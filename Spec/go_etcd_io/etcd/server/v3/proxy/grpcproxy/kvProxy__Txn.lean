/- The proxy forwards the whole transaction, then invalidates the comparison
ranges in order before processing the responses of the selected branch. -/
module

public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.TxnRequestToOp
public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.kvProxy__txnToCache
public import Proof.github_com.prometheus.client_golang.prometheus.Metric

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI go_etcd_io.etcd.api.v3
open go_etcd_io.etcd.server.v3.proxy.grpcproxy (kvProxy cacheKeys)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

/-- On success the caller chooses a resource I indexed by the number of
comparison ranges already invalidated. After the last invalidation it provides
the cache resources for exactly the branch selected by the response. -/
def txnSuccess (p q : Loc) (c : GoInterfaceOk) (n : Nat)
    (cs : List CmpModel) (ts es : List txn.TxnOpW)
    (out : Loc) (Q : IProp GF) : IProp GF :=
  iprop(∃ (ok : Bool) (resps : GoSlice) (I : Nat → IProp GF) (J : IProp GF),
    out.[etcdserverpb.TxnResponse, go!"Succeeded"] ↦□ ok ∗
    out.[etcdserverpb.TxnResponse, go!"Responses"] ↦□ resps ∗ I 0 ∗
    (□ ∀ (i : Nat) (m : CmpModel) (k e : GoSlice),
      ⌜cs[i]? = some m⌝ -∗
      {{ I i ∗ k ↦*□ m.key ∗ e ↦*□ m.rangeEnd }}
        (App (App (Val #(methods c.ty go!"Invalidate" c.v)) (Val #k)) (Val #e))
      {{ RET #(); I (i + 1) }}) ∗
    (∀ (reqs : GoSlice) (qs : List Loc),
      I cs.length -∗
      structFieldRef etcdserverpb.TxnRequest (if ok then go!"Success" else go!"Failure") q ↦□ reqs -∗
      reqs ↦*□ qs -∗ atEach (requestAt n) qs (if ok then ts else es) -∗
      txnCacheCalls p resps qs (if ok then ts else es) J) ∗
    ({{ J }} (App (Val #(methods c.ty go!"Size" c.v)) (Val #()))
      {{ (size : w64), RET #size; Q }}))

def txnCalls (p : Loc) (ctx : GoInterface) (q : Loc) (n : Nat)
    (cs : List CmpModel) (ts es : List txn.TxnOpW)
    (Q : go_etcd_io.etcd.client.v3.OpResponse → GoInterface → IProp GF) : IProp GF :=
  iprop(∃ (c g v : GoInterfaceOk) (P : IProp GF),
    p.[kvProxy, go!"cache"] ↦□ GoInterface.ok c ∗
    p.[kvProxy, go!"kv"] ↦□ GoInterface.ok v ∗
    globalAddr cacheKeys ↦□ GoInterface.ok g ∗ prometheus.metric.gaugeSetSpec g ∗ P ∗
    (∀ op : go_etcd_io.etcd.client.v3.Op,
      {{ P ∗ opTAtC false op (.txn OpFull.txnInit cs (proxyOps ts) (proxyOps es)) }}
        (App (App (Val #(methods v.ty go!"Do" v.v)) (Val #ctx)) (Val #op))
      {{ (resp : go_etcd_io.etcd.client.v3.OpResponse) (err : GoInterface),
         RET (PairV #resp #err);
         (⌜err ≠ GoInterface.nil⌝ ∗ Q resp err) ∨
         (⌜err = GoInterface.nil⌝ ∗ txnSuccess p q c n cs ts es resp.txn' (Q resp err)) }}))

abbrev kvProxy.Txn.spec : Prop :=
  ∀ (p : Loc) (ctx : GoInterface) (q : Loc) (n : Nat)
    (cs : List CmpModel) (ts es : List txn.TxnOpW)
    (Q : go_etcd_io.etcd.client.v3.OpResponse → GoInterface → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
     txnAt (n + 1) q cs ts es ∗ copiesAt q ts es ∗ txnCalls p ctx q n cs ts es Q }}
    (App (App (Val (p @!! go.GoType.PointerType kvProxy.ty @!! go!"Txn")) (Val #ctx)) (Val #q))
  {{ (out : Loc) (err : GoInterface), RET (PairV #out #err);
     ∃ resp : go_etcd_io.etcd.client.v3.OpResponse,
       ⌜(err = GoInterface.nil ∧ out = resp.txn') ∨ (err ≠ GoInterface.nil ∧ out = null)⌝ ∗
       Q resp err }}

end Perennial.EtcdGrove.grpcproxy

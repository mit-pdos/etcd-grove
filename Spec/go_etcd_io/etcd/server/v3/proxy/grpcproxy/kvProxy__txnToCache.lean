/- Cache effects of the proxy's selected transaction branch. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.TxnCopy

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI EtcdPb go_etcd_io.etcd.api.v3
open go_etcd_io.etcd.server.v3.proxy.grpcproxy (kvProxy)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

/-- The response oneof matches the selected request. Only top-level writes
invalidate entries. A range copies the entire request, including the protobuf
runtime fields, and shares its slices with the original. The Add contract
receives ownership of that copy and the response from this very wrapper. -/
def txnCacheStep (c : GoInterfaceOk) (q s : Loc) (R : IProp GF) : txn.TxnOpW → IProp GF
  | .put o => iprop(∃ (w : Loc) (P : IProp GF),
      structFieldRef etcdserverpb.ResponseOp go!"Response" s ↦□
        interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponsePut.ty) #w ∗ P ∗
      ∀ k : GoSlice,
        {{ P ∗ k ↦*□ o.key }}
          (App (App (Val #(methods c.ty go!"Invalidate" c.v)) (Val #k)) (Val #slice.nil))
        {{ RET #(); R }})
  | .delete o => iprop(∃ (w : Loc) (P : IProp GF),
      structFieldRef etcdserverpb.ResponseOp go!"Response" s ↦□
        interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponseDeleteRange.ty) #w ∗ P ∗
      ∀ (k e : GoSlice),
        {{ P ∗ k ↦*□ o.key ∗ e ↦*□ o.base.rangeEnd }}
          (App (App (Val #(methods c.ty go!"Invalidate" c.v)) (Val #k)) (Val #e))
        {{ RET #(); R }})
  | .get o => iprop(∃ (w rr : Loc),
      structFieldRef etcdserverpb.ResponseOp go!"Response" s ↦□
        interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponseRange.ty) #w ∗
      structFieldRef etcdserverpb.ResponseOp_ResponseRange go!"ResponseRange" w ↦□ rr ∗
      ∀ (u r : Loc),
        structFieldRef etcdserverpb.RequestOp go!"Request" q ↦□
          interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestRange.ty) #u -∗
        structFieldRef etcdserverpb.RequestOp_RequestRange go!"RequestRange" u ↦□ r -∗
        ∀ (v : etcdserverpb.RangeRequest) (uf : List w8),
        r ↦□ v -∗ v.unknownFields' ↦*□ uf -∗ ⌜ufWire rangeReqSchema uf⌝ -∗
        ∃ P : IProp GF, P ∗
        ∀ copy : Loc,
          {{ P ∗ copy ↦ {v with Serializable' := true} ∗ r ↦□ v ∗ rangeReqAt r o }}
            (App (App (Val #(methods c.ty go!"Add" c.v)) (Val #copy)) (Val #rr))
          {{ RET #(); R }})
  | .txn _ _ _ => iprop(∃ w : Loc,
      structFieldRef etcdserverpb.ResponseOp go!"Response" s ↦□
        interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponseTxn.ty) #w ∗ R)

/-- S tracks cache resources through successive responses in slice order.
The response and request pointers in each step are taken at the same index. -/
def txnCacheCalls (p : Loc) (resps : GoSlice) (qs : List Loc) (ops : List txn.TxnOpW)
    (Q : IProp GF) : IProp GF :=
  iprop(∃ (c : GoInterfaceOk) (ss : List Loc) (S : Nat → IProp GF),
    p.[kvProxy, go!"cache"] ↦□ GoInterface.ok c ∗ resps ↦*□ ss ∗
    ⌜ss.length = qs.length⌝ ∗ S 0 ∗
    (□ ∀ (i : Nat) (q s : Loc) (op : txn.TxnOpW),
      ⌜qs[i]? = some q⌝ -∗ ⌜ss[i]? = some s⌝ -∗ ⌜ops[i]? = some op⌝ -∗
        S i -∗ txnCacheStep c q s (S (i + 1)) op) ∗
    (S ss.length -∗ Q))

abbrev kvProxy.txnToCache.spec : Prop :=
  ∀ (p : Loc) (reqs resps : GoSlice) (n : Nat) (qs : List Loc) (ops : List txn.TxnOpW) (Q : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
     reqs ↦*□ qs ∗ atEach (requestAt n) qs ops ∗ atEach copyAt qs ops ∗ txnCacheCalls p resps qs ops Q }}
    (App (App (Val (p @!! go.GoType.PointerType kvProxy.ty @!! go!"txnToCache")) (Val #reqs))
      (Val #resps))
  {{ RET #(); Q }}

end Perennial.EtcdGrove.grpcproxy

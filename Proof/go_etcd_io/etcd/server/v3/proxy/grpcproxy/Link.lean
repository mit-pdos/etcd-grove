/- Link the proxy converters and KV handlers to the client builders and response accessors. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.NewKvProxy
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.kvProxy__Compact
public import Proof.go_etcd_io.etcd.client.v3.WithCompactPhysical
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.kvProxy__Txn
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.kvProxy__txnToCache
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__GetRequestPut
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__GetRequestDeleteRange
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__GetRequestRange
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.kvProxy__Range
public import Proof.go_etcd_io.etcd.client.v3.OpResponse__Get
public import Proof.google_golang_org.protobuf.proto.ClonePb
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.kvProxy__Put
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.kvProxy__DeleteRange
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.DelRequestToOp
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.PutRequestToOp
public import Proof.go_etcd_io.etcd.client.v3.Link
public import Proof.go_etcd_io.etcd.client.v3.WithIgnoreLease
public import Proof.go_etcd_io.etcd.client.v3.WithIgnoreValue
public import Proof.go_etcd_io.etcd.client.v3.WithLease
public import Proof.go_etcd_io.etcd.client.v3.WithPrevKV
public import Proof.go_etcd_io.etcd.client.v3.WithRange

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.RangeRequestToOp
public import Proof.go_etcd_io.etcd.client.v3.WithRev
public import Proof.go_etcd_io.etcd.client.v3.WithLimit
public import Proof.go_etcd_io.etcd.client.v3.WithSortRes
public import Proof.go_etcd_io.etcd.client.v3.WithMaxCreateRev
public import Proof.go_etcd_io.etcd.client.v3.WithMinCreateRev
public import Proof.go_etcd_io.etcd.client.v3.WithMaxModRev
public import Proof.go_etcd_io.etcd.client.v3.WithMinModRev
public import Proof.go_etcd_io.etcd.client.v3.WithCountOnly
public import Proof.go_etcd_io.etcd.client.v3.WithKeysOnly
public import Proof.go_etcd_io.etcd.client.v3.WithSerializable

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.TxnRequestToOp
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.TxnFrozen
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.TxnForward
public import Proof.go_etcd_io.etcd.client.v3.DoTxn
public import Proof.go_etcd_io.etcd.client.v3.FromCompare
public import Proof.go_etcd_io.etcd.client.v3.OpTxn

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RegisterKVServer
public import Proof.google_golang_org.grpc.Server__RegisterService
public import Proof.google_golang_org.grpc.Server__register
public import Proof.google_golang_org.grpc.Server__printf
public import Proof.google_golang_org.grpc.Server__wrapUnaryHandler

@[expose] public section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode EtcdPb
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

theorem wp_DelRequestToOp : DelRequestToOp.spec (GF := GF) (hG := hG) :=
  DelRequestToOp.wp_proof WithRange.wp_proof WithPrevKV.wp_proof client.v3.wp_OpDelete

theorem wp_PutRequestToOp : PutRequestToOp.spec (GF := GF) (hG := hG) :=
  PutRequestToOp.wp_proof WithLease.wp_proof WithIgnoreValue.wp_proof WithIgnoreLease.wp_proof
    WithPrevKV.wp_proof client.v3.wp_OpPut

open go_etcd_io.etcd.api.v3 in
theorem registerKV : etcdserverpb.RegisterKVServer.spec (GF := GF) :=
  etcdserverpb.RegisterKVServer.wp_proof (grpc.Server.RegisterService.wp_proof
    (grpc.Server.register.wp_proof grpc.Server.printf.wp_proof grpc.Server.wrapUnaryHandler.wp_proof))

theorem wp_NewKvProxy : NewKvProxy.spec (GF := GF) (hG := hG) :=
  NewKvProxy.wp_proof

theorem kvProxy.wp_Compact : kvProxy.Compact.spec (GF := GF) (hG := hG) :=
  kvProxy.Compact.wp_proof WithCompactPhysical.wp_proof

theorem kvProxy.wp_Put : kvProxy.Put.spec (GF := GF) (hG := hG) :=
  kvProxy.Put.wp_proof wp_PutRequestToOp client.v3.OpResponse.wp_Put

theorem kvProxy.wp_DeleteRange : kvProxy.DeleteRange.spec (GF := GF) (hG := hG) :=
  kvProxy.DeleteRange.wp_proof wp_DelRequestToOp client.v3.OpResponse.wp_Del

theorem wp_RangeRequestToOp : RangeRequestToOp.spec (GF := GF) (hG := hG) :=
  RangeRequestToOp.wp_proof WithRange.wp_proof WithRev.wp_proof WithLimit.wp_proof
    WithSort.wp_proofRes WithMaxCreateRev.wp_proof WithMinCreateRev.wp_proof
    WithMaxModRev.wp_proof WithMinModRev.wp_proof WithCountOnly.wp_proof
    WithKeysOnly.wp_proof WithSerializable.wp_proof client.v3.wp_NewOp

theorem kvProxy.wp_Range : kvProxy.Range.spec (GF := GF) (hG := hG) :=
  kvProxy.Range.wp_proof wp_RangeRequestToOp OpResponse.Get.wp_proof
    proto.ClonePb.wp_proof pbRangeReqC_codecOk_linked

theorem wp_TxnRequestToOp (n : Nat) : TxnRequestToOp.spec (GF := GF) (hG := hG) n :=
  TxnRequestToOp.wp_proof (FromCompare.wp_proof client.v3.wp_cloneCompare)
    (OpTxn.wp_proof client.v3.Cmp.wp_Clone)
    wp_RangeRequestToOp wp_PutRequestToOp wp_DelRequestToOp n

theorem kvProxy.wp_txnToCache : kvProxy.txnToCache.spec (GF := GF) (hG := hG) :=
  kvProxy.txnToCache.wp_proof RequestOp.GetRequestPut.wp_proofField
    RequestOp.GetRequestDeleteRange.wp_proofField RequestOp.GetRequestRange.wp_proofField

theorem kvProxy.wp_Txn : kvProxy.Txn.spec (GF := GF) (hG := hG) :=
  kvProxy.Txn.wp_proof wp_TxnRequestToOp client.v3.OpResponse.wp_Txn kvProxy.wp_txnToCache

theorem wp_requestOpToOp (n : Nat) : requestOpToOp.spec (GF := GF) (hG := hG) n :=
  requestOpToOp.wp_proof (FromCompare.wp_proof client.v3.wp_cloneCompare)
    (OpTxn.wp_proof client.v3.Cmp.wp_Clone)
    wp_RangeRequestToOp wp_PutRequestToOp wp_DelRequestToOp n

/-- Directly applicable to a frozen decoded request. The decoder supplies the depth. -/
theorem wp_TxnRequestToOp_frozen (r : Loc) (t : TxnReqC) (h : txnWireOk t) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
       txnReqRoC r t }}
      (App (Val (@! go_etcd_io.etcd.server.v3.proxy.grpcproxy.TxnRequestToOp)) (Val #r))
    {{ (v : go_etcd_io.etcd.client.v3.Op), RET #v;
       opTAtC false v (.txn OpFull.txnInit (txnWire t).cmps
         (proxyOps (txnWire t).thenOps) (proxyOps (txnWire t).elseOps)) }} := by
  iintro %Φ ⟨#Hpkg, #Ht⟩ HΦ
  ihave #Hr := txnReqRoC_txnAt r t h $$ Ht
  iapply wp_TxnRequestToOp (txnReqDepth t) r (txnWire t).cmps (txnWire t).thenOps
    (txnWire t).elseOps $$ [$Hpkg $Hr] HΦ

/-- For the operations supported by kv.Do, expose its two input predicates
and identify the transaction to which the caller supplies the commit update.
The raw converter above also handles requests outside this fragment. -/
theorem wp_TxnRequestToOp_do (r : Loc) (t : TxnReqC) (h : txnWireOk t)
    (hok : txnReqOkM t) (hw : (txnWire t).wireOk)
    (hr : txnRanges (fun a => a.revision = W64 0) t) (hs : txnRanges canonicalSort t) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
       txnReqRoC r t }}
      (App (Val (@! go_etcd_io.etcd.server.v3.proxy.grpcproxy.TxnRequestToOp)) (Val #r))
    {{ (v : go_etcd_io.etcd.client.v3.Op), RET #v; ∃ W : TxnModel,
       opFullAt v OpFull.txnInit ∗ client.opTxnIs v OpFull.txnInit W ∗
       ⌜txnWireOf W = txnReqToM t⌝ }} := by
  obtain ⟨ts, es, ht, he, -, hwire⟩ := proxyTxn_forward t hok hw hr hs
  iintro %Φ H HΦ
  iapply wp_TxnRequestToOp_frozen r t h $$ H
  inext
  iintro %v #Hv
  iapply HΦ
  iexists ⟨(txnWire t).cmps, ts, es⟩
  isplitr
  · iunfold opTAtC at Hv
    icases Hv with ⟨$, -⟩
  isplitr
  · iunfold client.opTxnIs
    iexists proxyOps (txnWire t).thenOps, proxyOps (txnWire t).elseOps
    iframe Hv
    ipureintro; exact ⟨ht, he⟩
  ipureintro; exact hwire

end Perennial.EtcdGrove.grpcproxy

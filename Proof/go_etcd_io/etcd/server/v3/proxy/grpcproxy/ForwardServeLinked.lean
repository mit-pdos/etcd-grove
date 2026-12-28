/- Link all five unary RPCs to a single client and cache. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.ServeLinked
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.ForwardWriteLinked
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.ForwardRangeLinked
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.ForwardTxnLinked
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.ForwardCompactLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode EtcdPb client
open go_etcd_io.etcd.server.v3.proxy.grpcproxy (kvProxy cacheKeys)

private theorem lendClientLevel {GF : BundledGFunctors} [AllG GF] [hT : ThreadGS GF]
    (ht : 2 ≤ hT.threadBound) :
    threadTokBelowTop (GF := GF) ⊢ levelTok 0 ∗ (levelTok 0 -∗ threadTokBelowTop) := by
  have e : hT.threadBound - 1 = (hT.threadBound - 2) + 1 := by omega
  have h : threadTokBelowTop (GF := GF) ⊣⊢
      levelTok 0 ∗ levelsToks 1 (hT.threadBound - 2) 1 := by
    show levelsToks 0 (hT.threadBound - 1) 1 ⊣⊢ _
    rw [e]
    exact .rfl
  iintro H
  icases h.1 $$ H with ⟨H0, Hrest⟩
  iframe H0
  iintro H0
  iapply h.2
  iframe H0 Hrest

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

/-- No cache lookup is needed for linearizable reads. Both write methods
use exactly the invalidation and size calls already needed for Txn. -/
def cacheCalls (c : GoInterfaceOk) : IProp GF :=
  iprop(txnInvalidator c ∗
    (□ ∀ r : RangeReqC, ⌜r.serializable = false⌝ -∗ rangeCacheCalls c r) ∗
    (□ ∀ rev, compactCacheCalls c rev))

omit [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions] in
private theorem invalidateWrite (c : GoInterfaceOk) (o : OpFull) :
    txnInvalidator (GF := GF) c ⊢ writeCacheCalls c o := by
  unfold txnInvalidator writeCacheCalls
  iintro #H
  icases H with ⟨#Hi, #Hs⟩
  iexists iprop(True), iprop(True)
  isplitr
  · itrivial
  isplitr
  · iintro %k %e !> %K ⟨-, Hk, He⟩ HK
    iapply Hi $$ %k %e %o.key %o.base.rangeEnd [$Hk $He] HK
  iintro !> %K ⟨-, Ht⟩ HK
  iapply Hs $$ Ht HK

/-- The member is a regular KV service. Restrictions on the proxy's
incoming requests do not restrict the member's other clients. -/
structure MemberSpecs where
  range : GrpcSpecMd (GF := GF) pbRangeRequestU pbRangeResponse
  put : GrpcSpecMd (GF := GF) pbPutRequestU pbPutResponse
  deleteRange : GrpcSpecMd (GF := GF) pbDeleteRangeRequestU pbDeleteRangeResponse
  txn : GrpcSpecMd (GF := GF) pbTxnRequestU pbTxnResponse
  compact : GrpcSpecMd (GF := GF) pbCompactionRequestU pbCompactionResponse

def forwarder (p api conn : Loc) (addr : List GoString) (cache g : GoInterfaceOk)
    (C : Contracts (GF := GF)) (B : MemberSpecs (GF := GF)) : IProp GF :=
  iprop(p.[kvProxy, go!"kv"] ↦□ GoInterface.ok (kvIfaceOf api) ∗
    p.[kvProxy, go!"cache"] ↦□ GoInterface.ok cache ∗
    globalAddr cacheKeys ↦□ GoInterface.ok g ∗ prometheus.metric.gaugeSetSpec g ∗
    cacheCalls cache ∗ sortNamesOk ∗ kvObjAtC api conn addr ∗
    isGrpcRpcsMd addr go!"/etcdserverpb.KV/Range" B.range ∗
    isGrpcRpcsMd addr go!"/etcdserverpb.KV/Put" B.put ∗
    isGrpcRpcsMd addr go!"/etcdserverpb.KV/DeleteRange" B.deleteRange ∗
    isGrpcRpcsMd addr go!"/etcdserverpb.KV/Txn" B.txn ∗
    isGrpcRpcsMd addr go!"/etcdserverpb.KV/Compact" B.compact ∗
    rangeForwardPre conn C.range B.range ∗ putForwardPre api conn addr C.put B.put ∗
    deleteRangeForwardPre api conn addr C.deleteRange B.deleteRange ∗
    txnForwardPre api conn addr C.txn B.txn ∗ compactForwardPre conn C.compact B.compact)

variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]

theorem serviceCalls_of_client (p api conn : Loc) (addr : List GoString)
    (cache g : GoInterfaceOk) (C : Contracts (GF := GF)) (B : MemberSpecs (GF := GF))
    (ht : 2 ≤ threadBound GF) :
    isPkgInit pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
    forwarder p api conn addr cache g C B ⊢ serviceCalls p C := by
  unfold forwarder cacheCalls serviceCalls
  iintro ⟨#Hp, #Hkv, #Hc, #Hg, #Hset, ⟨#Hinv, #Hadd, #Hcompact⟩, #Hsort, #Hobj,
    #Hr, #Hw, #Hd, #Ht, #Hk, R, W, D, T, K⟩
  have hs := lendClientLevel (GF := GF) ht
  isplitl [R]
  · iapply rangeServiceCalls_of_client p api conn addr cache g C.range B.range _ hs
    iframe Hp Hkv Hc Hg Hset Hobj Hr Hsort R Hadd
  isplitl [W]
  · iapply putServiceCalls_of_client p api conn addr cache g C.put B.put _ hs
    iframe Hp Hkv Hc Hg Hset Hobj Hw W
    imodintro
    iintro %o -
    iapply invalidateWrite cache o $$ Hinv
  isplitl [D]
  · iapply deleteRangeServiceCalls_of_client p api conn addr cache g C.deleteRange B.deleteRange _ hs
    iframe Hp Hkv Hc Hg Hset Hobj Hd D
    imodintro
    iintro %o -
    iapply invalidateWrite cache o $$ Hinv
  isplitl [T]
  · iapply txnServiceCalls_of_client p api conn addr cache g C.txn B.txn _ hs
    iframe Hp Hkv Hc Hg Hset Hobj Ht T
    imodintro
    iexact Hinv
  iapply compactServiceCalls_of_client p api conn addr cache g C.compact B.compact _ hs
  iframe Hp Hkv Hc Hg Hset Hobj Hk K Hcompact

/-- Start the registered proxy with the concrete client for all five methods. -/
theorem started_of_client (p gs : Loc) (lis : GoInterface) (addr : GoString)
    (api conn : Loc) (members : List GoString) (cache g : GoInterfaceOk)
    (C : Contracts (GF := GF)) (B : MemberSpecs (GF := GF))
    (ht : 2 ≤ threadBound GF) (hfit : grpcRepliesFit) :
    isPkgInit pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
    forwarder p api conn members cache g C B ∗
    grpcSrvNew gs [] [] [go!"etcdserverpb.KV"] (kvRegs p) [rangeStreamReg p] ∗
    netListenerAt lis addr ∗ netAddrLeft addr ⊢ |={⊤}=>
      ([∗list] m ∈ kvMethods p C, isGrpcRpcMd addr m.name m.spec) ∗
      grpcServeTok gs lis addr (grpcStartSvc [] (kvRegs p) etcdTys [] (fun _ => false)) := by
  iintro ⟨#Hp, Hclient, Hsrv, Hl, Ha⟩
  ihave Hcalls := serviceCalls_of_client p api conn members cache g C B ht $$ [$Hp $Hclient]
  iapply started p gs lis addr C hfit
  iframe Hp Hcalls Hsrv Hl Ha

end Perennial.EtcdGrove.grpcproxy

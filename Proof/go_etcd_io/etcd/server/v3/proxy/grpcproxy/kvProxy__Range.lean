/- Verify linearizable reads through the proxy and the cache insertion on success. -/
module

public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.kvProxy__Range
public import Spec.go_etcd_io.etcd.client.v3.OpResponse__Get
public import Spec.google_golang_org.protobuf.proto.ClonePb
public import Proof.go_etcd_io.etcd.client.v3.TxnFrozenView

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode EtcdPb
open go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

theorem kvProxy.Range.wp_proof
    (wp_convert : RangeRequestToOp.spec (GF := GF) (hG := hG))
    (wp_response : OpResponse.Get.spec (GF := GF) (hG := hG))
    (wp_clone : proto.ClonePb.spec (GF := GF) (hG := hG))
    (hcodec : PbCodecOk (pbRangeReqC (GF := GF))) :
    kvProxy.Range.spec (GF := GF) (hG := hG) := by
  intro p ctx q r Q hlin
  wp_start as ⟨#Hro, Hcalls⟩
  ihave #Hr := rangeReqRoC_rangeReqAt q r $$ Hro
  ihave #Hcells := Hro
  iunfold rangeReqRoC at Hcells
  iunfold rangeReqCells at Hcells
  iunfold rangeReqFields at Hcells
  icases Hcells with ⟨-, ⟨%s1, %s2, ⟨-, -, -, -, -, -, #Hser, -⟩, -⟩, -⟩
  iunfold rangeCalls at Hcalls
  icases Hcalls with ⟨%c, %g, %kv, %P, %A, %I, #Hcache, #Hkv, #Hg, #Hset,
    HP, Hdo, Hadd, Hsize⟩
  iunfold prometheus.metric.gaugeSetSpec at Hset
  ihave #Hclient : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Hproto : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
  · iPkgInit
  wp_auto
  simp only [hlin]
  wp_auto
  wp_apply wp_convert q _ $$ [$Hpkg $Hr] as %op #Hop
  wp_apply Hdo $$ %op [$HP $Hop] as %resp %err Hout
  icases Hout with (⟨%hne, HQ⟩ | ⟨%herr, HA⟩)
  · cases err
    case nil => exact absurd rfl hne
    wp_auto
    iapply HΦ
    iexists resp
    iframe HQ
    ipureintro; exact .inr ⟨hne, rfl⟩
  subst err
  wp_auto
  have hcl := wp_clone (pbRangeReqC (GF := GF)) hcodec q r
  simp only [pbRangeReqC_ty, pbRangeReqC_roC] at hcl
  wp_apply hcl $$ [$Hproto $Hro] as %copy ⟨%r', Hdec, %hc⟩
  have heq : r' = r := hc.2.2 trivial
  subst r'
  iunfold rangeReqDecC at Hdec
  icases Hdec with ⟨%v, Hcopy, Hv, %hnil⟩
  wp_auto
  wp_apply wp_response resp $$ [$Hclient]
  wp_apply Hadd $$ %copy %resp [$HA Hcopy Hv] as HI
  · iunfold rangeReqDecC
    iexists {v with Serializable' := true}
    iframe Hcopy
    iunfold rangeReqOwnV at Hv
    icases Hv with ⟨Hk, He, Hu, %hs⟩
    iunfold rangeReqOwnV
    iframe Hk He Hu
    isplitr
    · ipureintro; exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, rfl, hs.2.2.2.2.2⟩
    ipureintro; exact hnil
  wp_apply Hsize $$ %resp [$HI] as %n HQ
  wp_apply Hset
  iapply HΦ
  iexists resp
  iframe HQ
  ipureintro; exact .inl ⟨rfl, rfl⟩

end Perennial.EtcdGrove.grpcproxy

/- The size bound excludes allocation failure and the RangeRequest codec is total. -/
module
public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.keyFunc
public import Spec.google_golang_org.protobuf.proto.MarshalPb

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode EtcdPb
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.Assumptions]

theorem cache.keyFunc.wp_proof
    (wp_marshal : proto.MarshalPb.spec (GF := GF) (hG := hG))
    (hcodec : PbCodecOk (pbRangeReqC (GF := GF))) :
    cache.keyFunc.spec (GF := GF) := by
  intro q r hs
  wp_start as #Hr
  ihave #Hproto : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
  · iPkgInit
  wp_auto
  have hm := wp_marshal (pbRangeReqC (GF := GF)) hcodec q r trivial hs
  simp only [pbRangeReqC_ty, pbRangeReqC_roC, pbEncC_pbRangeReqC] at hm
  wp_apply hm $$ [$Hproto $Hr] as %b ⟨Hb, -, -⟩
  wp_apply wp_bytes_to_string $$ [$Hb] as -
  iapply HΦ
  itrivial

end Perennial.EtcdGrove.grpcproxy

/- Link the cache key computation to the translated protobuf marshaler and codec. -/
module
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.keyFunc
public import Proof.google_golang_org.protobuf.proto.MarshalPb
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeRequestCodecOkLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.Assumptions]

theorem cache.wp_keyFunc : cache.keyFunc.spec (GF := GF) :=
  cache.keyFunc.wp_proof proto.MarshalPb.wp_proof pbRangeReqC_codecOk_linked

end Perennial.EtcdGrove.grpcproxy

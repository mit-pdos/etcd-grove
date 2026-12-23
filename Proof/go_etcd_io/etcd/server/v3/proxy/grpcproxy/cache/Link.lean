/- The proxy's cache constructor, revision floor and read-locked size. -/
module
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.NewCache
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.cache__Size
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.cache__Compact
public import Proof.go_etcd_io.etcd.pkg.v3.adt.Link
public import Proof.k8s_io.utils.lru.Link

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.Assumptions]

theorem wp_NewCache : NewCache.spec (GF := GF) :=
  NewCache.wp_proof lru.wp_New adt.wp_NewIntervalTree

theorem cache.wp_Size : cache.Size.spec (GF := GF) :=
  cache.Size.wp_proof lru.Cache.wp_Len

theorem cache.wp_Compact : cache.Compact.spec (GF := GF) :=
  cache.Compact.wp_proof

end Perennial.EtcdGrove.grpcproxy

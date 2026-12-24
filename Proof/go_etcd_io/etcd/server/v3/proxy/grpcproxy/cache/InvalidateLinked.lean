module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.cache__Invalidate
public import Proof.go_etcd_io.etcd.pkg.v3.adt.Link
public import Proof.k8s_io.utils.lru.MutationLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode
open go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache (cache)
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.Assumptions]

theorem cache.wp_Invalidate : cache.Invalidate.spec (GF := GF) :=
  cache.Invalidate.wp_proof lru.Cache.wp_Remove adt.wp_NewStringAffinePoint
    adt.wp_NewStringAffineInterval
    (wp_stabAny adt.intervalTree.wp_Visit_gen adt.StringAffineComparable.wp_Compare)
    adt.intervalTree.wp_Delete

end Perennial.EtcdGrove.grpcproxy

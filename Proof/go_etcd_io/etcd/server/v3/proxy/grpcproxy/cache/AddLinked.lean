module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.cache__Add
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.KeyFuncLinked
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

theorem cache.wp_Add : cache.Add.spec (GF := GF) :=
  cache.Add.wp_proof cache.wp_keyFunc lru.Cache.wp_Add adt.wp_NewStringAffinePoint
    adt.wp_NewStringAffineInterval adt.intervalTree.wp_Find adt.intervalTree.wp_Insert

end Perennial.EtcdGrove.grpcproxy

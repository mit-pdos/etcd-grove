/- Verify the Put handler through the proxy's cache, gauge and KV interfaces. -/
module

public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.kvProxy__Put
public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.PutRequestToOp
public import Spec.go_etcd_io.etcd.client.v3.OpResponse__Put

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

theorem kvProxy.Put.wp_proof
    (wp_convert : PutRequestToOp.spec (GF := GF) (hG := hG))
    (wp_response : OpResponse.Put.spec (GF := GF) (hG := hG)) :
    kvProxy.Put.spec (GF := GF) (hG := hG) := by
  intro p ctx r o Q
  wp_start as ⟨#Hr, Hcalls⟩
  ihave #Hfields := Hr
  iunfold putReqAt at Hfields
  icases Hfields with ⟨-, %ks, %vs, %k, %v, %lease, %pk, %iv, %il,
    #Hk, #Hks, -, -, -, -, -, -, %ho⟩
  ihave #Hes := ownSlice_nil (V := w8) (GF := GF) DFrac.discard
  subst o
  iunfold writeCalls at Hcalls
  icases Hcalls with ⟨%c, %g, %kv, %P, %I, %D, #Hcache, #Hkv, #Hg, #Hset,
    HP, Hinv, Hsize, Hdo⟩
  iunfold prometheus.metric.gaugeSetSpec at Hset
  ihave #Hclient : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  wp_auto
  wp_apply Hinv $$ %ks %slice.nil [$HP] as HI
  · isplitr
    · iExactEq Hks; rfl
    iExactEq Hes; rfl
  wp_apply Hsize $$ [$HI] as %n HD
  wp_apply Hset
  wp_apply wp_convert r _ $$ [$Hpkg $Hr] as %op #Hop
  wp_apply Hdo $$ %op [$HD $Hop] as %resp %err HQ
  wp_apply wp_response resp $$ [$Hclient]
  iapply HΦ
  iexact HQ

end Perennial.EtcdGrove.grpcproxy

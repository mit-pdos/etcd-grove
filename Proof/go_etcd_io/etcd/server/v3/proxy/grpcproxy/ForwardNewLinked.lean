/- Construct the forwarding proxy from the KV client returned by New. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.ForwardContractsLinked
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.CacheCallsLinked
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.AddLinked
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.InvalidateLinked
public import Proof.go_etcd_io.etcd.client.v3.InvClientNewResult

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode client
open go_etcd_io.etcd.server.v3.proxy.grpcproxy (kvProxy)
open go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache (DefaultMaxEntries NewCache)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- The proxy's KV field names the client's API over exactly the same
members. The cache constructor supplies its method contracts. -/
theorem wp_NewKvProxy_at_members (cl : Loc) (members : List GoString) (V : WEnv GF)
    (ht : threadBound GF ≤ 2 ^ 30) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
       isNewClient cl members V }}
      (App (Val (@! go_etcd_io.etcd.server.v3.proxy.grpcproxy.NewKvProxy)) (Val #cl))
    {{ (p donec : Loc), RET (PairV #(interface.mkOk (go.GoType.PointerType kvProxy.ty) #p :
         GoInterface) #donec);
       ⌜p ≠ null⌝ ∗
       (∃ (api : Loc) (cache : GoInterfaceOk),
         p.[kvProxy, go!"kv"] ↦□ GoInterface.ok (kvIfaceOf api) ∗
         p.[kvProxy, go!"cache"] ↦□ GoInterface.ok cache ∗
         cacheCalls cache ∗ kvObjAt api members) ∗
       ∃ γ, isChan donec γ Unit ∗ ownChan γ Unit (.Closed []) }} := by
  wp_start_folded as #Hcl
  ihave #Hc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache $$ []
  · iPkgInit
  ihave #Hn : globalAddr DefaultMaxEntries ↦□ W64 2048 $$ []
  · iapply isPkgInit_access $$ Hc
  ihave ⟨%api, #Hkv, #Hobj⟩ := isNewClient_kv cl members V $$ Hcl
  ihave Hnew := wp_NewCache_calls (GF := GF) cache.wp_Add cache.wp_Invalidate ht
  iapply (wp_NewKvProxy cl (kvIfaceOf api) (W64 2048)
    (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache)
    cacheCalls) $$ [Hnew]
  · iframe Hpkg Hn Hc Hnew
    iExactEq Hkv; rfl
  inext
  iintro %sv %donec ⟨⟨%cache, Hfields, Hcalls⟩, Hdone⟩
  iunfold proxyFields at Hfields
  icases Hfields with ⟨%p, %hs, #Hapi, #Hcache⟩
  obtain ⟨rfl, hn⟩ := hs
  iapply HΦ $$ %p %donec
  iframe Hdone
  isplitr
  · ipureintro; exact hn
  iexists api, cache
  iframe Hapi Hcache Hcalls Hobj

end Perennial.EtcdGrove.grpcproxy

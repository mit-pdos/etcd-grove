/- Register a constructed KV proxy and publish the member-backed unary methods. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.ForwardContextLinked
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.RegisterLinked
public import Proof.go_etcd_io.etcd.client.v3.SortNamesInit

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode EtcdPb client go_etcd_io.etcd.api.v3
open go_etcd_io.etcd.server.v3.proxy.grpcproxy (kvProxy cacheKeys)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

/-- Registration supplies the Go handlers independently of when the
machine's address was allocated. -/
theorem wp_RegisterKVServer_calls [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (p gs : Loc)
    (api : Loc) (members : List GoString) (cache : GoInterfaceOk)
    (γ : KVNames) (wl : Option KVWl) (ht : 2 ≤ threadBound GF)
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
       p.[kvProxy, go!"kv"] ↦□ GoInterface.ok (kvIfaceOf api) ∗
       p.[kvProxy, go!"cache"] ↦□ GoInterface.ok cache ∗
       cacheCalls cache ∗ kvObjAt api members ∗
       ([∗list] a ∈ members, kvRegsVW a γ wl) ∗
       grpcSrvNew gs [] [] [] [] [] }}
      (App (App (Val (@! etcdserverpb.RegisterKVServer))
        (Val #(interface.mkOk (go.GoType.PointerType google_golang_org.grpc.Server.ty) #gs :
          GoInterface)))
        (Val #(interface.mkOk (go.GoType.PointerType kvProxy.ty) #p : GoInterface)))
    {{ RET #();
       grpcSrvNew gs [] [] [go!"etcdserverpb.KV"] (kvRegs p) [rangeStreamReg p] ∗
       serviceCalls p (routes api members (memberView (GF := GF) γ wl)) }} := by
  iintro %Φ ⟨#Hpkg, Hkv, Hcache, Hcc, Hobj, Hregs, Hsrv⟩ HΦ
  ihave Hmetric : (go_etcd_io.etcd.server.v3.proxy.grpcproxy.proxyInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hmetric with ⟨%g, #Hg, #Hset⟩
  ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Hr : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
  · iPkgInit
  ihave #Hcx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave Hctx := proxyContexts_of_init hAs $$ Hcx
  ihave #Hsort := sortNamesOk_of_init hAs $$ [$Hpb $Hr]
  iapply wp_RegisterKVServer gs p [] [] [] [] [] (by simp) $$ [$Hpb $Hsrv]
  inext
  iintro Hsrv
  ihave Hnew : grpcSrvNew gs [] [] [go!"etcdserverpb.KV"] (kvRegs p) [rangeStreamReg p] $$ [Hsrv]
  · iExactEq Hsrv; rfl
  iapply HΦ
  iframe Hnew
  iapply calls_at_members p api members cache g γ wl ht
    $$ [$Hpkg $Hkv $Hcache $Hg $Hset $Hcc $Hsort $Hctx $Hobj $Hregs]

/-- Register on an empty gRPC server. Keep the real listener and server token
for Serve. The streaming method has no published RPC contract. -/
theorem wp_RegisterKVServer_at_members [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (p gs : Loc) (lis : GoInterface)
    (addr : GoString) (api : Loc) (members : List GoString) (cache : GoInterfaceOk)
    (γ : KVNames) (wl : Option KVWl) (ht : 2 ≤ threadBound GF) (hfit : grpcRepliesFit)
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
       p.[kvProxy, go!"kv"] ↦□ GoInterface.ok (kvIfaceOf api) ∗
       p.[kvProxy, go!"cache"] ↦□ GoInterface.ok cache ∗
       cacheCalls cache ∗ kvObjAt api members ∗
       ([∗list] a ∈ members, kvRegsVW a γ wl) ∗
       grpcSrvNew gs [] [] [] [] [] ∗ netListenerAt lis addr ∗ netAddrLeft addr }}
      (App (App (Val (@! etcdserverpb.RegisterKVServer))
        (Val #(interface.mkOk (go.GoType.PointerType google_golang_org.grpc.Server.ty) #gs :
          GoInterface)))
        (Val #(interface.mkOk (go.GoType.PointerType kvProxy.ty) #p : GoInterface)))
    {{ RET #();
       ([∗list] m ∈ kvMethods p (routes api members (memberView (GF := GF) γ wl)),
          isGrpcRpcMd addr m.name m.spec) ∗
       grpcServeTok gs lis addr (grpcStartSvc [] (kvRegs p) etcdTys [] (fun _ => false)) }} := by
  iintro %Φ ⟨#Hpkg, Hkv, Hcache, Hcc, Hobj, Hregs, Hsrv, Hl, Ha⟩ HΦ
  iapply wp_fupd
  iapply wp_RegisterKVServer_calls p gs api members cache γ wl ht hAs
    $$ [$Hpkg $Hkv $Hcache $Hcc $Hobj $Hregs $Hsrv]
  inext
  iintro ⟨Hnew, Hcalls⟩
  imod started p gs lis addr (routes api members (memberView (GF := GF) γ wl)) hfit
    $$ [$Hpkg $Hcalls $Hnew $Hl $Ha] with Hgo
  imodintro
  iapply HΦ $$ Hgo

end Perennial.EtcdGrove.grpcproxy

/- Register the proxy as the implementation of the generated KV service. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvGrpcStart
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RegisterKVServer
public import Proof.google_golang_org.grpc.Server__RegisterService
public import Proof.google_golang_org.grpc.Server__register
public import Proof.google_golang_org.grpc.Server__printf
public import Proof.google_golang_org.grpc.Server__wrapUnaryHandler

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3
open go_etcd_io.etcd.server.v3.proxy.grpcproxy (kvProxy)

section registrations
variable [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]

/-- The five unary methods in descriptor order, all bound to the same proxy. -/
def kvRegs (p : Loc) : List (GoString × GoFunc × GoInterface) :=
  v3rpc.kvDescFuncs.map fun x => (grpcFullName go!"etcdserverpb.KV" x.1, x.2,
    interface.mkOk (go.GoType.PointerType kvProxy.ty) #p)

/-- Registration also installs the generated streaming handler. -/
def rangeStreamReg (p : Loc) : GoString × GoFunc × GoInterface :=
  (go!"/etcdserverpb.KV/RangeStream", functions etcdserverpb._KV_RangeStream_Handler [],
    interface.mkOk (go.GoType.PointerType kvProxy.ty) #p)

end registrations

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

omit [GooseSemantics] in
theorem kvProxy_noTestEmbedded :
    go.typeSetContains (go.GoType.PointerType kvProxy.ty) testEmbeddedIface = false := by
  unfold testEmbeddedIface
  go_type_set

private theorem registerKV : etcdserverpb.RegisterKVServer.spec (GF := GF) :=
  etcdserverpb.RegisterKVServer.wp_proof (grpc.Server.RegisterService.wp_proof
    (grpc.Server.register.wp_proof grpc.Server.printf.wp_proof grpc.Server.wrapUnaryHandler.wp_proof))

/-- On a server under construction, registration appends exactly the KV
descriptor's methods and stream. It leaves earlier registrations intact. -/
theorem wp_RegisterKVServer (gs p : Loc) (ics sics : List GoFunc) (svcs : List GoString)
    (regs sregs : List (GoString × GoFunc × GoInterface)) (hnew : go!"etcdserverpb.KV" ∉ svcs) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
       grpcSrvNew gs ics sics svcs regs sregs }}
      (App (App (Val (@! etcdserverpb.RegisterKVServer))
        (Val #(interface.mkOk (go.GoType.PointerType google_golang_org.grpc.Server.ty) #gs :
          GoInterface)))
        (Val #(interface.mkOk (go.GoType.PointerType kvProxy.ty) #p : GoInterface)))
    {{ RET #(); grpcSrvNew gs ics sics (svcs ++ [go!"etcdserverpb.KV"])
        (regs ++ kvRegs p) (sregs ++ [rangeStreamReg p]) }} := by
  wp_start_folded as Hgs
  ihave Hi : (go_etcd_io.etcd.cache.v3.etcdserverpbInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hi with ⟨-, -, -, ⟨%mds, %sds, #Hd, %hd⟩, -⟩
  ihave #Hd := v3rpc.pbDescIs_grpc _ _ _ _ _ $$ Hd
  wp_apply (registerKV gs _ ics sics svcs regs sregs go!"etcdserverpb.KV"
    (v3rpc.handlerTy etcdserverpb.KVServer.ty) mds sds) $$ [Hgs] as Hgs
  · iframe; iframe #
    ipureintro
    refine ⟨hnew, ⟨etcdserverpb.KVServer.ty, ⟨_, _⟩, rfl, rfl, ?_⟩,
      v3rpc.kvDesc_nodup mds sds ⟨hd.1, hd.2.1⟩, ⟨_, rfl, kvProxy_noTestEmbedded⟩, hd.2.2⟩
    change go.typeSetContains (go.GoType.PointerType kvProxy.ty) etcdserverpb.KVServer.ty = true
    go_type_set
  have hm := v3rpc.handlers_eq (·.MethodName') (·.Handler') mds v3rpc.kvDescFuncs hd.1
  have hs := v3rpc.handlers_eq (·.StreamName') (·.Handler') sds
    [(go!"RangeStream", functions etcdserverpb._KV_RangeStream_Handler [])] hd.2.1
  iapply HΦ
  rw [v3rpc.descRegs_eq, v3rpc.descSRegs_eq, hm, hs]
  iExactEq Hgs; rfl


end Perennial.EtcdGrove.grpcproxy

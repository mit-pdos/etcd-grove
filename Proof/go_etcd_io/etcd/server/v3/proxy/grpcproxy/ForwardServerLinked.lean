/- Construct a gRPC server with empty interceptor chains and serve the
unary KV table after registration. Transport uses the existing Serve law. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.ServeLinked
public import Proof.google_golang_org.grpc.NewServer
public import Proof.google_golang_org.grpc.chainUnaryInterceptors
public import Proof.google_golang_org.grpc.chainStreamInterceptors
public import Proof.google_golang_org.grpc.chainUnaryServerInterceptors
public import Proof.google_golang_org.grpc.chainStreamServerInterceptors
public import Proof.google_golang_org.grpc.internal.stats.NewCombinedHandler
public import Proof.google_golang_org.grpc.internal.grpcsync.NewEvent
public import Proof.google_golang_org.grpc.Server__Serve

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [google_golang_org.grpc.Assumptions]

/-- With no options both interceptor chains and the registration table start empty. -/
theorem wp_NewServer :
    {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc }}
      (App (Val (@! google_golang_org.grpc.NewServer)) (Val #slice.nil))
    {{ (gs : Loc), RET #gs; grpcSrvNew gs [] [] [] [] [] }} := by
  have hnew := grpc.NewServer.wp_proof (GF := GF)
    istats.NewCombinedHandler.wp_proof grpcsync.NewEvent.wp_proof
    (grpc.chainUnaryServerInterceptors.wp_proof grpc.chainUnaryInterceptors.wp_proof)
    (grpc.chainStreamServerInterceptors.wp_proof grpc.chainStreamInterceptors.wp_proof)
  iintro %Φ #Hpkg HΦ
  have h := hnew slice.nil [] []
  simp only [srvOptsUnary, srvOptsStream, List.flatMap_nil] at h
  iapply h $$ [] HΦ
  iframe Hpkg
  isplitr
  · iapply (ownSlice_nil (V := GoInterface) DFrac.discard)
  · iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).mpr
    iempintro

/-- Serve consumes the token for this particular proxy, listener and address.
The token records which methods, if any, have a no-refusal guarantee. -/
theorem wp_Serve [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    [ThreadBoundLe GF (2 ^ 30)] (p gs : Loc) (lis : GoInterface) (addr : GoString)
    (nr : GoString → Bool := fun _ => false) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
       grpcServeTok gs lis addr (grpcStartSvc [] (kvRegs p) etcdTys [] nr) }}
      (App (Val (gs @!! go.GoType.PointerType google_golang_org.grpc.Server.ty @!! go!"Serve"))
        (Val #lis))
    {{ (err : GoInterface), RET #err; True }} := by
  iintro %Φ ⟨#Hpkg, Htok⟩ HΦ
  iapply (grpc.Server.Serve.wp_proof gs lis addr (grpcStartSvc [] (kvRegs p) etcdTys [] nr))
    $$ [Htok] HΦ
  iframe
  all_goals iframe #

end Perennial.EtcdGrove.grpcproxy

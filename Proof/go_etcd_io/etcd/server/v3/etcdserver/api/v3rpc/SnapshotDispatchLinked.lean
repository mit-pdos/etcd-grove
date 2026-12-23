/- The service method receives the server stream with a fixed delivery
contract. The generated adapter owns the receive and handles receive errors. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotStoreLinked
public import Proof.go_etcd_io.etcd.client.v3.SnapshotDeliveryLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb._Maintenance_Snapshot_Handler
public import Proof.google_golang_org.grpc.GenericServerStream__Recv
public import Proof.google_golang_org.grpc.GenericServerStream__Send
public import Proof.google_golang_org.grpc.GenericServerStream__Context

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProofMode EtcdPb go_etcd_io.etcd.api.v3
open go_etcd_io.etcd.cache.v3 (srvErrOk)
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

/-- The empty request can carry a one-use payment for the backend commit. The
method returns the reusable service resource S. -/
def service (srv : GoInterfaceOk) (S pay : IProp GF) (accept : Data → Nat → Prop)
    (digest : List w8 → List w8) : IProp GF :=
  iprop(□ ∀ (γ : StreamNames) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
      (st : GoInterface) (r : Loc) (md : GrpcMd),
    {{ S ∗ pay ∗ metadata.ctxInMD ci md ∗
        srvStreamIs st γ pbSnapshotRequestT.toStreamMsg pbSnapshotResponseT.toStreamMsg
          (fun _ _ => pay) (delivery γ accept digest) ci cd ∗
        srvSendTok (Rep := pbSnapshotResponseT.toStreamMsg) γ [] }}
      (App (App (Val #(methods srv.ty go!"Snapshot" srv.v)) (Val #r)) (Val #st))
    {{ (err : GoInterface), RET #err; srvErrOk err ∗ S }})

theorem service_method (srv : GoInterfaceOk) (S pay : IProp GF)
    (accept : Data → Nat → Prop) (digest : List w8 → List w8) :
    service srv S pay accept digest ⊢
    grpcSsMethodOk (Req := pbSnapshotRequestT.toStreamMsg) (Rep := pbSnapshotResponseT.toStreamMsg)
      #(methods srv.ty go!"Snapshot" srv.v) S (fun _ _ => pay)
      (fun _ => snapshotSpec accept digest) := by
  unfold service grpcSsMethodOk
  iintro #Hmethod !> %γ %Dn %ci %cd %st %r %v %Φ Hspec HS #Hstream - Hpay - Htok - HΦ
  iunfold grpcStreamSpecAt at Hspec
  icases Hspec with ⟨%md, Hmd, Hspec⟩
  iunfold snapshotSpec at Hspec
  icases Hspec with %he
  subst Dn
  iapply Hmethod $$ %γ %ci %cd %st %r %md [HS Hpay Hmd Htok]
  · iframe HS Hpay Hmd Hstream Htok
  iintro !> %err ⟨Herr, HS⟩
  iapply HΦ $$ Herr HS

/-- A receive failure goes directly to the gRPC caller. On success, only
the service implementation needs to know the backend and its lifetime. -/
theorem wp_dispatch [etcdserverpb.Assumptions] [google_golang_org.grpc.Assumptions]
    (srv : GoInterfaceOk) (S pay : IProp GF) (accept : Data → Nat → Prop)
    (digest : List w8 → List w8) (γ : StreamNames)
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (st : GoInterface) (md : GrpcMd)
    (hsrv : go.typeSetContains srv.ty etcdserverpb.MaintenanceServer.ty = true) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        service srv S pay accept digest ∗ S ∗ metadata.ctxInMD ci md ∗
        srvRawStreamIsW st γ pbSnapshotRequestT.toStreamMsg pbSnapshotResponseT.toStreamMsg
          (fun _ _ => pay) (delivery γ accept digest) ci cd ∗
        srvRecvTok (Req := pbSnapshotRequestT.toStreamMsg) γ [] ∗
        srvSendTok (Rep := pbSnapshotResponseT.toStreamMsg) γ [] ∗ streamAuxTok γ }}
      (streamHandlerCall (@! etcdserverpb._Maintenance_Snapshot_Handler) #(GoInterface.ok srv) #st)
    {{ (err : GoInterface), RET #err; srvErrOk err ∗ S }} := by
  iintro %Φ ⟨#Hpb, Hm, HS, Hmd, #Hraw, Hr, Hs, Ha⟩ HΦ
  ihave #Hmethod := service_method srv S pay accept digest $$ Hm
  iapply (etcdserverpb._Maintenance_Snapshot_Handler.wp_proof grpc.GenericServerStream.Recv.wp_proof
    grpc.GenericServerStream.Send.wp_proof grpc.GenericServerStream.Context.wp_proof
    pbSnapshotRequestT.toStreamMsg pbSnapshotResponseT.toStreamMsg (fun _ _ => pay)
    (fun _ => snapshotSpec accept digest) srv S γ (delivery γ accept digest) ci cd st rfl rfl hsrv)
    $$ [HS Hmd Hr Hs Ha] HΦ
  iframe Hpb HS Hmethod Hraw Hr Hs Ha
  isplitr
  · iintro !> %l Hl
    simp only [snapshotReqAny]
    iexists _; iexact Hl
  iunfold grpcStreamSpecAt
  iexists md; iframe Hmd
  iunfold snapshotSpec
  ipureintro; rfl

end Perennial.EtcdGrove.backend.SnapshotPipe

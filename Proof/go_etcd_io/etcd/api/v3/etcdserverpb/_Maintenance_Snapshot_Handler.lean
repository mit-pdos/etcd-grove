/- The generated Snapshot adapter receives a single message before
wrapping the server stream. EOF and status errors bypass the method. -/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb._Maintenance_Snapshot_Handler

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- The method supplies a per-stream resource on successful return.
A failing request need not produce it. -/
def grpcSsMethodOkEnd {Req Rep : StreamMsg GF} (Final : StreamNames → IProp GF)
    (h : val) (S : IProp GF)
    (Up : Nat → Req.M → IProp GF) (Spec : GrpcMd → StreamSpec Rep) : IProp GF :=
  iprop(□ ∀ (γ : StreamNames) (Dn : Nat → Rep.M → IProp GF) (ci : GoInterfaceOk)
      (cd : context.ContextDesc (IProp GF)) (st : GoInterface) (r : Loc) (v : Req.M)
      (Φ : val → IProp GF),
    grpcStreamSpecAt Spec ci γ Dn -∗ S -∗ srvStreamIs st γ Req Rep Up Dn ci cd -∗
    Req.recv r v -∗ Up 0 v -∗ srvRecvTok (Req := Req) γ [v] -∗ srvSendTok (Rep := Rep) γ [] -∗
    streamAuxTok γ -∗
    ▷ (∀ err : GoInterface, go_etcd_io.etcd.cache.v3.srvErrOk err -∗ S -∗
      (⌜err ≠ GoInterface.nil⌝ ∨ Final γ) -∗ Φ #err) -∗
    WP (App (App (Val h) (Val #r)) (Val #st)) {{ Φ }})

instance grpcSsMethodOkEnd_persistent {Req Rep : StreamMsg GF} (Final : StreamNames → IProp GF)
    (h : val) (S : IProp GF)
    (Up : Nat → Req.M → IProp GF) (Spec : GrpcMd → StreamSpec Rep) :
    Persistent (grpcSsMethodOkEnd Final h S Up Spec) := by
  unfold grpcSsMethodOkEnd; infer_instance

omit package_sem in
theorem grpcSsMethodOk_end_true {Req Rep : StreamMsg GF} (h : val) (S : IProp GF)
    (Up : Nat → Req.M → IProp GF) (Spec : GrpcMd → StreamSpec Rep) :
    grpcSsMethodOk h S Up Spec ⊢ grpcSsMethodOkEnd (fun _ => iprop(True)) h S Up Spec := by
  unfold grpcSsMethodOk grpcSsMethodOkEnd
  iintro #Hm !> %γ %Dn %ci %cd %st %r %v %Φ Hspec HS Hst Hrv Hup Hr Hs Ha HΦ
  iapply Hm $$ %γ %Dn %ci %cd %st %r %v %Φ Hspec HS Hst Hrv Hup Hr Hs Ha
  inext
  iintro %err Herr HS
  iapply HΦ $$ Herr HS
  iright
  itrivial

/-- The generated handler propagates the successful method's evidence.
If RecvMsg fails before dispatch the returned error is non-nil. -/
theorem etcdserverpb._Maintenance_Snapshot_Handler.wp_proofEnd
    (Final : StreamNames → IProp GF)
    (wp_Recv : grpc.GenericServerStream.Recv.spec (GF := GF) (hG := hG))
    (wp_Send : grpc.GenericServerStream.Send.spec (GF := GF) (hG := hG))
    (wp_Context : grpc.GenericServerStream.Context.spec (GF := GF) (hG := hG)) :
  ∀ (Req Rep : StreamMsg GF) (Up : Nat → Req.M → IProp GF) (Spec : GrpcMd → StreamSpec Rep)
    (srv : GoInterfaceOk) (S : IProp GF) (γ : StreamNames) (Dn : Nat → Rep.M → IProp GF)
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (st : GoInterface),
  Req.ty = etcdserverpb.SnapshotRequest.ty → Rep.ty = etcdserverpb.SnapshotResponse.ty →
  go.typeSetContains srv.ty etcdserverpb.MaintenanceServer.ty = true →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      (□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.SnapshotRequest) -∗ Req.own l) ∗
      grpcSsMethodOkEnd Final #(methods srv.ty go!"Snapshot" srv.v) S Up Spec ∗
      grpcStreamSpecAt Spec ci γ Dn ∗ S ∗
      srvRawStreamIsW st γ Req Rep Up Dn ci cd ∗ srvRecvTok (Req := Req) γ [] ∗
      srvSendTok (Rep := Rep) γ [] ∗ streamAuxTok γ }}
    (streamHandlerCall (@! etcdserverpb._Maintenance_Snapshot_Handler) #(GoInterface.ok srv) #st)
  {{ (err : GoInterface), RET #err; go_etcd_io.etcd.cache.v3.srvErrOk err ∗ S ∗
    (⌜err ≠ GoInterface.nil⌝ ∨ Final γ) }} := by
  intro Req Rep Up Spec srv S γ Dn ci cd st hReq hRep hsrv
  wp_start as ⟨#Hown, #Hh, HSpec, HS, #Hraw, HRt, HSt, HAux⟩
  ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  ihave #Hraw' := Hraw
  iunfold srvRawStreamIsW at Hraw'
  icases Hraw' with ⟨%si, %Hst, #HRecv, -⟩
  subst Hst
  wp_auto
  ihave Hm : iprop(Req.own «$r0_ptr») $$ [«$r0»]
  · iapply Hown
    iexact «$r0»
  have hty : msgAny Req.ty «$r0_ptr» =
      interface.mkOk (go.GoType.PointerType etcdserverpb.SnapshotRequest.ty) #«$r0_ptr» := by
    rw [hReq]
  rw [← hty]
  wp_bind (App (Val #(methods si.ty go!"RecvMsg" si.v)) _)
  iapply HRecv $$ %([] : List Req.M) %«$r0_ptr» [HRt Hm]
  · iframe
  iintro !> %err Hres
  icases Hres with (⟨%Herr, %v, Hrv, HUp, HRt⟩ | ⟨#Heof, %Hne, HRt, -, -⟩ |
    ⟨%Hne, #Hse, #Hso, -, -⟩)
  · subst Herr
    wp_auto
    wp_alloc p as Hp
    wp_auto
    iStructNamed Hp
    ipersist ServerStream
    have hI : IntoValTyped (GF := GF) etcdserverpb.SnapshotRequest Req.ty := hReq ▸ inferInstance
    have hT : TypeRepr Req.ty etcdserverpb.SnapshotRequest := hReq ▸ inferInstance
    have hT' : TypeRepr Rep.ty etcdserverpb.SnapshotResponse := hRep ▸ inferInstance
    have hw := srvStreamIs_of_raw (GF := GF) (Req := Req) (Rep := Rep) etcdserverpb.SnapshotRequest
      etcdserverpb.SnapshotResponse wp_Recv wp_Send wp_Context p (GoInterface.ok si) γ Up Dn ci cd
    rw [hReq, hRep] at hw
    ihave #Hst := hw $$ [ServerStream]
    · iframe #
    simp only [hsrv, ↓reduceIte]
    wp_auto
    iunfold grpcSsMethodOkEnd at Hh
    ihave HRt : iprop(srvRecvTok (Req := Req) γ [v]) $$ [HRt]
    · isimp only [List.nil_append] at HRt
      iexact HRt
    wp_bind (App (App (Val #(methods srv.ty go!"Snapshot" srv.v)) _) _)
    iapply Hh $$ %γ %Dn %ci %cd %_ %_ %v %_ HSpec HS Hst Hrv HUp HRt HSt HAux
    inext
    iintro %err #Herr HS Hfin
    wp_auto
    iapply HΦ
    iframe HS Herr Hfin
  · cases err with
    | nil => exact absurd rfl Hne
    | ok ei =>
      wp_auto
      iapply HΦ
      iframe HS
      isplitr
      · iapply eof_srvErrOk
        iframe #
      ileft; ipureintro; exact Hne
  · cases err with
    | nil => exact absurd rfl Hne
    | ok ei =>
      wp_auto
      iapply HΦ
      iframe HS
      isplitr
      · iapply go_etcd_io.etcd.cache.v3.srvErrOk_of_statusErrOk $$ Hso
      ileft; ipureintro; exact Hne

/-- The original dispatch contract hides the completion resource. -/
theorem etcdserverpb._Maintenance_Snapshot_Handler.wp_proof
    (wp_Recv : grpc.GenericServerStream.Recv.spec (GF := GF) (hG := hG))
    (wp_Send : grpc.GenericServerStream.Send.spec (GF := GF) (hG := hG))
    (wp_Context : grpc.GenericServerStream.Context.spec (GF := GF) (hG := hG)) :
    etcdserverpb._Maintenance_Snapshot_Handler.spec (GF := GF) (hG := hG) := by
  intro Req Rep Up Spec srv S γ Dn ci cd st hReq hRep hsrv
  iintro %Φ ⟨#Hpkg, #Hown, #Hh, HSpec, HS, #Hraw, HRt, HSt, HAux⟩ HΦ
  ihave #Hend := grpcSsMethodOk_end_true _ S Up Spec $$ Hh
  iapply (etcdserverpb._Maintenance_Snapshot_Handler.wp_proofEnd (fun _ => iprop(True))
    wp_Recv wp_Send wp_Context Req Rep Up Spec srv S γ Dn ci cd st hReq hRep hsrv)
    $$ [HSpec HS HRt HSt HAux]
  · iframe Hpkg Hown Hend HSpec HS Hraw HRt HSt HAux
  inext
  iintro %err ⟨Herr, HS, -⟩
  iapply HΦ
  iframe Herr HS

end proof

end EtcdGrove
end Perennial

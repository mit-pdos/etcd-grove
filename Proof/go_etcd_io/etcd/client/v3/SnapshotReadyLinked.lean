/- Follow the singleton maintenance client through the interceptor installed
by dial. The endpoint protocol and protobuf registration are explicit inputs. -/
module
public import Proof.go_etcd_io.etcd.client.v3.SnapshotConnectionLinked
public import Proof.go_etcd_io.etcd.client.v3.SnapshotCopyClientLinked
public import Proof.go_etcd_io.etcd.client.v3.SnapshotClientCloseLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic EtcdPb go_etcd_io.etcd.api.v3
open go_etcd_io.etcd.cache.v3 (statusErrOk)
open _root_.Perennial.go_etcd_io.etcd.client.v3 (maintenance snapshotReadCloser)

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.client.v3.Assumptions] [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

theorem versioned_of_client (cl : Loc) (ep : GoString) (nr : w64) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (om : GrpcMd)
    (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (hreq : streamReqModelOf GF etcdserverpb.SnapshotRequest.ty = some pbSnapshotRequestT)
    (hrep : streamRepModelOf GF etcdserverpb.SnapshotResponse.ty = some pbSnapshotResponseT)
    (finish : Completion GF := none) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      globalAddr go_etcd_io.etcd.client.v3.defaultStreamMaxRetries ↦□ nr ∗
      isMaintenanceClient cl ep ∗ registered [ep] accept digest finish ∗
      ctxOk ci cd ∗ metadata.outMD ci om ∗ ctxErrClient ci cd ⊢
    ∃ mp : Loc, clientF cl go!"Maintenance" ↦□
        (interface.mkOk (go.GoType.PointerType maintenance.ty) #mp : GoInterface) ∗
      {{ levelTok 0 }}
        (App (Val (mp @!! go.GoType.PointerType maintenance.ty @!! go!"SnapshotWithVersion"))
          (Val #(GoInterface.ok ci)))
      {{ (out : Loc) (err : GoInterface), RET (PairV #out #err); levelTok 0 ∗
        ((⌜err = GoInterface.nil⌝ ∗ versionedPipe out ci accept digest noRefine finish) ∨
        (⌜out = null ∧ err ≠ GoInterface.nil ∧ clientErr err⌝ ∗ statusErrOk err)) }} := by
  iintro ⟨#Hpkg, #Hnr, #Hcl, #Hreg, #Hctx, #Hmd, #Hce⟩
  iunfold isMaintenanceClient at Hcl
  icases Hcl with ⟨%mp, %conn, #Hmp, #Hobj, -, -, #Hready, #Hconn⟩
  ihave #Hrm := maintenanceObjS_remote cl mp conn $$ Hobj
  ihave #Hml := maintenanceObjS_logger cl mp conn $$ Hobj
  iexists mp
  iframe Hmp
  iintro %Φ !> Hl HΦ
  icases retryInterceptor_of_ready cl conn [ep] $$ [$Hconn $Hready] with
    ⟨%ic, %d, %si, #Hgc, #Hco, %hsi, Hic⟩
  ihave Hc := connection_of_retry conn [ep] [ic] d si hsi ci cd om accept digest hreq hrep finish
    $$ [$Hpkg $Hgc $Hco $Hic $Hreg $Hctx $Hmd]
  iapply (maintenance.SnapshotWithVersion.wp_proofConnection mp conn nr ci cd accept digest
    noRefine iprop(True) [ep] [ic] client.grpc.ClientConn.wp_NewStream finish)
    $$ [$Hpkg $Hl $Hnr $Hrm $Hml $Hce $Hc] HΦ

omit [HasExt reflectExt] [HasExt clockExt] in
/-- The client's `Maintenance` field, which a call of a promoted method loads. -/
theorem isMaintenanceClient_field (cl : Loc) (ep : GoString) :
    isMaintenanceClient (GF := GF) cl ep ⊢ ∃ mp : Loc, clientF cl go!"Maintenance" ↦□
        (interface.mkOk (go.GoType.PointerType maintenance.ty) #mp : GoInterface) := by
  iintro H
  iunfold isMaintenanceClient at H
  icases H with ⟨%mp, %conn, Hmp, -⟩
  iexists mp
  iexact Hmp

/-- SaveWithVersion calls the promoted method, on the `*maintenance` in the client's `Maintenance` field. The client's
constructor provides the logger and connection, and package initialization
owns the retry bound. The caller supplies neither a stream nor a reader. -/
theorem Client.SnapshotWithVersion.wp_proof (cl mp : Loc) (ep : GoString) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF))
    (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (hreq : streamReqModelOf GF etcdserverpb.SnapshotRequest.ty = some pbSnapshotRequestT)
    (hrep : streamRepModelOf GF etcdserverpb.SnapshotResponse.ty = some pbSnapshotResponseT)
    (finish : Completion GF := none) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      clientF cl go!"Maintenance" ↦□
        (interface.mkOk (go.GoType.PointerType maintenance.ty) #mp : GoInterface) ∗
      isMaintenanceClient cl ep ∗ registered [ep] accept digest finish ∗
      ctxOk ci cd ∗ ctxErrClient ci cd }}
    (App (Val (mp @!! go.GoType.PointerType maintenance.ty @!!
      go!"SnapshotWithVersion")) (Val #(GoInterface.ok ci)))
  {{ (out : Loc) (err : GoInterface), RET (PairV #out #err); levelTok 0 ∗
    ((⌜err = GoInterface.nil⌝ ∗ versionedPipe out ci accept digest noRefine finish) ∨
    (⌜out = null ∧ err ≠ GoInterface.nil ∧ clientErr err⌝ ∗ statusErrOk err)) }} := by
  iintro %Φ ⟨#Hpkg, Hl, #Hmp, #Hcl, #Hreg, #Hctx, #Hce⟩ HΦ
  ihave ⟨%nr, #Hnr⟩ := streamMaxRetries_of_init $$ Hpkg
  ihave #Hctx' := Hctx
  iunfold ctxOk at Hctx'
  icases Hctx' with ⟨-, #Hmd⟩
  iunfold metadata.outgoingCtxOkC at Hmd
  icases Hmd with ⟨%om, #Hmd⟩
  ihave ⟨%mp', #Hmp', Hcall⟩ := versioned_of_client cl ep nr ci cd om accept digest hreq hrep finish
    $$ [$Hpkg $Hnr $Hcl $Hreg $Hctx $Hmd $Hce]
  ihave %Hmpe := typedPointsto_agree_wand _ _ _ _ _ $$ Hmp Hmp'
  simp only [interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq, true_and] at Hmpe
  obtain rfl := GoGlobalContext.intoVal_inj_loc Hmpe
  iapply Hcall $$ Hl
  inext
  iintro %out %err Hres
  iapply HΦ
  iexact Hres

omit [HasExt reflectExt] [HasExt clockExt] in
/-- The Snapshot field supplies the copy source. Close and Version remain available. -/
theorem versionedPipe.forCopy (out : Loc) (ci : GoInterfaceOk)
    (accept : Data → Nat → Prop) (digest : List w8 → List w8) (E : GoInterface → IProp GF)
    (finish : Completion GF := none) :
    versionedPipe out ci accept digest E finish ⊢
    ∃ (rc first ph : Loc) (c : SnapshotRespC),
      out.[go_etcd_io.etcd.client.v3.SnapshotResponse, go!"Snapshot"] ↦
        (interface.mkOk (go.GoType.PointerType snapshotReadCloser.ty) #rc : GoInterface) ∗
      out.[go_etcd_io.etcd.client.v3.SnapshotResponse, go!"Header"] ↦ ph ∗
      out.[go_etcd_io.etcd.client.v3.SnapshotResponse, go!"Version"] ↦ c.version ∗
      optHdr ph c.header ∗ snapshotRespSend first c ∗ ⌜Progress accept digest [] c⌝ ∗
      io.rcCloseOk (interface.mkOk (go.GoType.PointerType snapshotReadCloser.ty) #rc) ∗
      clientPipe rc ci accept digest E finish := by
  iintro H
  iunfold versionedPipe at H
  icases H with ⟨%rc, %first, %ph, %c, Hout, Hhdr, Hresp, %hp, Hpipe⟩
  ihave ⟨Hpipe, #Hclose⟩ := clientPipe.close rc ci accept digest E finish $$ Hpipe
  iStructNamed Hout
  iexists rc, first, ph, c
  iframe Snapshot Header Version Hhdr Hresp %hp Hclose Hpipe

end Perennial.EtcdGrove.backend.SnapshotPipe

module
public import Proof.go_etcd_io.etcd.client.v3.Link
public import Proof.go_etcd_io.etcd.client.v3.SnapshotVersionLinked
public import Proof.go_etcd_io.etcd.client.v3.SnapshotRetryLinked
public import Spec.google_golang_org.grpc.ClientConn__NewStream
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotStoreLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic EtcdPb io.PipeExact
open go_etcd_io.etcd.api.v3 etcd_dist
open go_etcd_io.etcd.cache.v3 (statusErrOk)
open _root_.Perennial.io (PipeReader)

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.client.v3.Assumptions]

/-- The protobuf client calls SendMsg once and then CloseSend. A retry
wrapper may keep the request for replay, so the caller gives it up.
Only a successful CloseSend needs to expose the receive cursor. -/
def starts (cs : GoInterface) (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (E : GoInterface → IProp GF) (finish : Completion GF := none) : IProp GF :=
  iprop(∃ (si : GoInterfaceOk) (fresh sent : IProp GF),
    ⌜cs = GoInterface.ok si⌝ ∗ fresh ∗
    (∀ l : Loc, {{ levelTok 0 ∗ fresh ∗ l ↦ (zeroValDef : etcdserverpb.SnapshotRequest) }}
      (App (Val #(methods si.ty go!"SendMsg" si.v))
        (Val #(interface.mkOk (go.GoType.PointerType etcdserverpb.SnapshotRequest.ty) #l : GoInterface)))
      {{ (err : GoInterface), RET #err; levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗ sent) ∨ cliOpenErr err) }}) ∗
    {{ levelTok 0 ∗ sent }}
      (App (Val #(methods si.ty go!"CloseSend" si.v)) (Val #()))
      {{ (err : GoInterface), RET #err; levelTok 0 ∗
        ((⌜err = GoInterface.nil⌝ ∗ ∀ p : Loc,
          structFieldRef (google_golang_org.grpc.GenericClientStream etcdserverpb.SnapshotRequest
            etcdserverpb.SnapshotResponse) go!"ClientStream" p ↦□ (GoInterface.ok si) -∗
          opened (interface.mkOk (go.GoType.PointerType (google_golang_org.grpc.GenericClientStream.ty
            etcdserverpb.SnapshotRequest.ty etcdserverpb.SnapshotResponse.ty)) #p) accept digest E finish) ∨
          cliOpenErr err) }})

/-- Get the actual stream descriptor from the package initializer. We
can handle a client-streaming descriptor too, since in that case the
interceptor may return an opening error. -/
theorem descriptor :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ⊢
      ∃ (sl : GoSlice) (sds : List google_golang_org.grpc.StreamDesc),
        structFieldRef google_golang_org.grpc.ServiceDesc go!"Streams"
          (globalAddr etcdserverpb.Maintenance_ServiceDesc) ↦□ sl ∗ sl ↦*□ sds ∗
        ⌜0 < sds.length ∧ ∀ sd ∈ sds, sd.ClientStreams' = true ∨ sd.ServerStreams' = true⌝ := by
  iintro #Hp
  ihave Hi : (go_etcd_io.etcd.cache.v3.etcdserverpbInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hp
  icases Hi with ⟨-, -, -, -, -, -, -, -, ⟨%mds, %sds, Hd, %hf⟩, -⟩
  iunfold go_etcd_io.etcd.cache.v3.pbDescIs at Hd
  icases Hd with ⟨%msl, %ssl, -, -, -, -, #Hs, #Hsds, -⟩
  iexists ssl, sds
  iframe Hs Hsds
  ipureintro
  exact ⟨by cases sds <;> simp_all, hf.2.2.2⟩

theorem maintenanceClient.Snapshot.wp_proofStream (conn : Loc) (ci : GoInterfaceOk)
    (accept : Data → Nat → Prop) (digest : List w8 → List w8) (E : GoInterface → IProp GF)
    (R : IProp GF)
    (finish : Completion GF)
    (wp_StaticMethod : grpc.StaticMethod.spec (GF := GF) (hG := hG))
    (hnew : ∀ (desc : Loc) (opts : GoSlice) (vs : List GoInterface),
      {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ levelTok 0 ∗ R ∗
         (∃ sd : google_golang_org.grpc.StreamDesc, desc ↦□ sd ∗
            ⌜sd.ClientStreams' = true ∨ sd.ServerStreams' = true⌝ ∗
            ∃ (dsl : GoSlice) (sds : List google_golang_org.grpc.StreamDesc),
             structFieldRef google_golang_org.grpc.ServiceDesc go!"Streams"
               (globalAddr etcdserverpb.Maintenance_ServiceDesc) ↦□ dsl ∗ dsl ↦*□ sds ∗
             ⌜sds[0]? = some sd⌝) ∗
         opts ↦*□ vs ∗ streamCallOptsOk vs }}
        (App (App (App (App
          (Val (conn @!! go.GoType.PointerType google_golang_org.grpc.ClientConn.ty @!! go!"NewStream"))
          (Val #(GoInterface.ok ci))) (Val #desc)) (Val #go!"/etcdserverpb.Maintenance/Snapshot")) (Val #opts))
      {{ (cs err : GoInterface), RET (PairV #cs #err); levelTok 0 ∗
        ((⌜err = GoInterface.nil⌝ ∗ starts cs accept digest E finish) ∨ cliOpenErr err) }}) :
    ∀ (r l : Loc) (sl : GoSlice) (vs : List GoInterface),
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
        maintenanceStubAt r conn ∗ levelTok 0 ∗ R ∗
        l ↦ (zeroValDef : etcdserverpb.SnapshotRequest) ∗
        sl ↦*□ vs ∗ streamCallOptsOk vs }}
        (App (App (App (Val (r @!! go.GoType.PointerType etcdserverpb.maintenanceClient.ty
          @!! go!"Snapshot")) (Val #(GoInterface.ok ci))) (Val #l)) (Val #sl))
      {{ (st err : GoInterface), RET (PairV #st #err); levelTok 0 ∗
          ((⌜err = GoInterface.nil⌝ ∗ opened st accept digest E finish) ∨
           (⌜err ≠ GoInterface.nil ∧ clientErr err⌝ ∗ statusErrOk err)) }} := by
  intro mc inp opts vs
  wp_start as ⟨#Hstub, Hlt, HR, Hinp, #Hopts, #Hok⟩
  ihave #Hgrpc : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc $$ []
  · iPkgInit
  ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_StaticMethod as %sm ⟨#Hsm, -⟩
  wp_apply wp_slice_literal (V := GoInterface) [sm]
  isplitr
  · ipureintro; rfl
  iintro %sl_ptr ⟨Hsl, Hcap⟩
  wp_auto
  wp_apply wp_slice_append $$ [$Hsl $Hcap $Hopts] as %copts ⟨Hco, -, -⟩
  ipersist Hco
  ihave #Hs1 := callOptsOk_singleton sm $$ Hsm
  ihave #Hs2 := streamCallOptsOk_of _ $$ Hs1
  ihave #Hok2 := streamCallOptsOk_app [sm] vs $$ [Hs2 Hok]
  · iframe #
  ihave ⟨%dsl, %sds, #Hdsl, #Hsds, %Hlen⟩ := descriptor $$ Hpb
  iunfold maintenanceStubAt at Hstub
  wp_auto
  ihave %Hdl := ownSlice_len dsl _ sds $$ Hsds
  obtain ⟨sd0, hsd0⟩ : ∃ sd0, sds[(0 : Int).toNat]? = some sd0 := by
    cases sds with
    | nil => simp at Hlen
    | cons x _ => exact ⟨x, rfl⟩
  have hss := Hlen.2 sd0 (List.mem_of_getElem? hsd0)
  have hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z dsl.len := by
    constructor
    · word
    · have := Hdl.1; word
  simp only [hb, and_self, ↓reduceIte]
  ihave ⟨#Hd0, -⟩ := ownSlice_elem_acc (0 : Int) sd0 dsl _ sds (by omega) hsd0 $$ Hsds
  wp_auto
  wp_bind (App (App (App (App (Val _) _) _) _) _)
  iapply (hnew _ copts ([sm] ++ vs)) $$ [Hlt HR]
  · iframe Hgrpc Hlt HR Hco Hok2
    iexists sd0
    simp only [show sint.Z (W64 0) = 0 from rfl]
    iframe Hd0 %hss
    iexists dsl, sds
    iframe Hdsl Hsds
    ipureintro; exact hsd0
  inext
  iintro %cs %err ⟨Hlt, Hres⟩
  wp_auto
  icases Hres with (⟨%he, Hs⟩ | #Herr)
  · subst err
    iunfold starts at Hs
    icases Hs with ⟨%si, %fresh, %sent, %hcs, Hfresh, Hsend, Hclose⟩
    subst cs
    wp_auto
    iStructNamed «$r0»
    ipersist ClientStream
    try wp_auto
    wp_bind (App (Val #(methods si.ty go!"SendMsg" si.v)) _)
    iapply Hsend $$ %inp [Hlt Hfresh Hinp]
    · iframe
    iintro !> %e1 ⟨Hlt, Hres⟩
    icases Hres with (⟨%he1, Hsent⟩ | #Herr)
    · subst e1
      wp_auto
      wp_bind (App (Val #(methods si.ty go!"CloseSend" si.v)) _)
      iapply Hclose $$ [Hlt Hsent]
      · iframe
      iintro !> %e2 ⟨Hlt, Hres⟩
      icases Hres with (⟨%he2, Hrecv⟩ | #Herr)
      · subst e2
        wp_auto
        iapply HΦ
        iframe Hlt
        ileft
        isplitr
        · ipureintro; rfl
        iapply Hrecv $$ ClientStream
      · iunfold cliOpenErr at Herr
        icases Herr with ⟨%hne, #Hse, -⟩
        cases e2
        case nil => exact absurd rfl hne.1
        wp_auto
        iapply HΦ
        iframe Hlt
        iright; iframe %hne Hse
    · iunfold cliOpenErr at Herr
      icases Herr with ⟨%hne, #Hse, -⟩
      cases e1
      case nil => exact absurd rfl hne.1
      wp_auto
      iapply HΦ
      iframe Hlt
      iright; iframe %hne Hse
  · iunfold cliOpenErr at Herr
    icases Herr with ⟨%hne, #Hse, -⟩
    cases err
    case nil => exact absurd rfl hne.1
    wp_auto
    iapply HΦ
    iframe Hlt
    iright; iframe %hne Hse

/-- A stream dispatch supplies the response specification only at the
selected address and metadata. Specialize it when the response arrives. -/
theorem stream_delivery (cs : GoInterface) (γ : StreamNames)
    (Up : Nat → SnapshotReqC → IProp GF) (Md : GoString → GrpcMd → IProp GF)
    (Dn : GoString → GrpcMd → Nat → SnapshotRespC → IProp GF)
    (cd : context.ContextDesc (IProp GF)) (Ok : IProp GF → Prop) (E : GoInterface → IProp GF)
    (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    [∀ a md, Persistent (Md a md)] :
    cliStreamIs cs γ pbSnapshotRequestT.toStreamMsg pbSnapshotResponseT.toStreamMsg Up Md Dn cd Ok E ∗
      (□ ∀ a md, Md a md -∗ ⌜Dn a md = delivery γ accept digest⌝) ⊢
    cliStreamIs cs γ pbSnapshotRequestT.toStreamMsg pbSnapshotResponseS Up Md
      (fun _ _ => delivery γ accept digest) cd Ok E := by
  iintro ⟨Hs, #Hspec⟩
  iunfold cliStreamIs at Hs
  icases Hs with ⟨%si, %he, #Hsend, #Hrecv, #Hclose, #Hctx⟩
  unfold cliStreamIs
  iexists si
  iframe %he Hsend Hclose Hctx
  iintro !> %xs %out %R %Φ !> ⟨%hok, HR, Htok, Hout⟩ HΦ
  iapply Hrecv $$ %xs %out %R [HR Htok Hout]
  · iframe %hok HR Hout
    simp only [cliRecvTok, pbSnapshotResponseT]; iexact Htok
  iintro !> %err ⟨HR, Hres⟩
  iapply HΦ
  iframe HR
  icases Hres with (⟨%hn, %a, %md, %c, #Hmd, Hdisp, Hc, Hd, Htok⟩ | Herr)
  · ihave %heq := Hspec $$ %a %md Hmd
    isimp only [heq] at Hd
    ileft
    iframe %hn
    iexists a, md, c
    iframe Hmd Hdisp Hc Hd
    simp only [cliRecvTok, pbSnapshotResponseT]; iexact Htok
  · iright
    isimp only [cliRecvTok, downClosed, pbSnapshotResponseT] at Herr
    simp only [cliRecvTok, downClosed, pbSnapshotResponseT]
    iexact Herr

/-- The unwrapped path pays for exactly one request. The request
literal has zero wire length. No other SendMsg or CloseSend is needed. -/
theorem starts_of_raw [HasExt reflectExt] (cs : GoInterface) (γ : StreamNames)
    (Up : Nat → SnapshotReqC → IProp GF) (Md : GoString → GrpcMd → IProp GF)
    (cd : context.ContextDesc (IProp GF)) (Ok : IProp GF → Prop) (E : GoInterface → IProp GF)
    (accept : Data → Nat → Prop) (digest : List w8 → List w8) (hok : Ok (levelTok 0))
    (wp_Send : grpc.GenericClientStream.Send.spec (GF := GF) (hG := hG))
    (wp_Recv : grpc.GenericClientStream.Recv.spec (GF := GF) (hG := hG))
    (wp_CloseSend : grpc.GenericClientStream.CloseSend.spec (GF := GF) (hG := hG))
    (wp_Context : grpc.GenericClientStream.Context.spec (GF := GF) (hG := hG)) :
    cliStreamIs cs γ pbSnapshotRequestT.toStreamMsg pbSnapshotResponseS Up Md
        (fun _ _ => delivery γ accept digest) cd Ok E ∗
      Up 0 ⟨[]⟩ ∗ cliSendTok (Req := pbSnapshotRequestT.toStreamMsg) γ [] ∗
      cliRecvTok (Rep := pbSnapshotResponseS) γ [] ⊢ starts cs accept digest E := by
  iintro ⟨#Hs, Hup, Hst, Hrt⟩
  ihave #Hraw := Hs
  iunfold cliStreamIs at Hs
  icases Hs with ⟨%si, %he, #Hsend, -, #Hclose, -⟩
  subst cs
  iunfold starts
  iexists si, iprop(Up 0 ⟨[]⟩ ∗ cliSendTok (Req := pbSnapshotRequestT.toStreamMsg) γ [] ∗
    cliRecvTok (Rep := pbSnapshotResponseS) γ []),
    iprop(cliSendTok (Req := pbSnapshotRequestT.toStreamMsg) γ [⟨[]⟩] ∗
      cliRecvTok (Rep := pbSnapshotResponseS) γ [])
  isplitr
  · ipureintro; rfl
  iframe Hup Hst Hrt
  isplitr
  · iintro %l %Φ !> ⟨Hl, ⟨Hup, Hst, Hrt⟩, Hreq⟩ HΦ
    ihave Hreq := snapshotRequestLiteral l $$ Hreq
    have hty : msgAny (pbSnapshotRequestT (GF := GF)).ty l =
        interface.mkOk (go.GoType.PointerType etcdserverpb.SnapshotRequest.ty) #l := rfl
    rw [← hty]
    iapply Hsend $$ %([] : List SnapshotReqC) %l %(⟨[]⟩ : SnapshotReqC) %(levelTok 0) [Hl Hst Hreq Hup]
    · iframe %hok Hl Hst Hreq
      isplitl [Hup]
      · iexact Hup
      ipureintro; exact Nat.zero_lt_succ _
    iintro !> %err ⟨Hl, -, Hres⟩
    iapply HΦ
    iframe Hl
    icases Hres with (⟨%hn, Hst⟩ | ⟨#Herr, -⟩)
    · isimp only [List.nil_append] at Hst
      ileft; iframe %hn Hrt; iexact Hst
    · iright; iapply cliOpenErr_of_cliStreamErr $$ Herr
  iintro %Φ !> ⟨Hl, Hst, Hrt⟩ HΦ
  iapply Hclose $$ %([⟨[]⟩] : List SnapshotReqC) %(levelTok 0) [Hl Hst]
  · iframe %hok Hl Hst
  iintro !> %err ⟨Hl, -, Hres⟩
  iapply HΦ
  iframe Hl
  icases Hres with (%hn | #Herr)
  · ileft
    iframe %hn
    iintro %p #Hf
    have hRep : (pbSnapshotResponseS (GF := GF)).ty = etcdserverpb.SnapshotResponse.ty := rfl
    have hReq : (pbSnapshotRequestT (GF := GF)).ty = etcdserverpb.SnapshotRequest.ty := rfl
    haveI : IntoValTyped (GF := GF) etcdserverpb.SnapshotResponse
        (pbSnapshotResponseS (GF := GF)).ty := hRep ▸ inferInstance
    haveI : TypeRepr (pbSnapshotResponseS (GF := GF)).ty etcdserverpb.SnapshotResponse :=
      hRep ▸ inferInstance
    haveI : TypeRepr (pbSnapshotRequestT (GF := GF)).ty etcdserverpb.SnapshotRequest :=
      hReq ▸ inferInstance
    have hw := cliBidiStreamIs_of_raw (GF := GF) (Req := pbSnapshotRequestT.toStreamMsg)
      (Rep := pbSnapshotResponseS) etcdserverpb.SnapshotRequest etcdserverpb.SnapshotResponse
      wp_Send wp_Recv wp_CloseSend wp_Context p (GoInterface.ok si) γ Up Md
        (fun _ _ => delivery γ accept digest) cd Ok E
    rw [hReq, hRep] at hw
    ihave #Hcli := hw $$ []
    · iframe Hf Hraw
      iintro !> %l Hl
      unfold pbSnapshotResponseS snapshotRespAny
      iexists _
      iexact Hl
    iapply opened_of_cli (Req := pbSnapshotRequestT.toStreamMsg) _ γ accept digest Up Md cd Ok E hok
    iframe Hcli Hrt
  · iright; iapply cliOpenErr_of_cliStreamErr $$ Herr

/-- A Snapshot uses the interceptor installed when this connection was
dialed. The interceptor may need an application resource R for the call.
Its streamer is the one provided by grpc, including on replay. -/
def connection (conn : Loc) (addrs : List GoString) (ics : List GoFunc)
    (ci : GoInterfaceOk) (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (E : GoInterface → IProp GF) (R : IProp GF) (finish : Completion GF := none) : IProp GF :=
  iprop(grpcConn conn addrs ics [] clientRes ∗
    ∃ (d : GrpcConnOpts) (ic : GoFunc), grpcConnOpts conn d ∗ ⌜d.streamIc = some ic⌝ ∗ R ∗
    □ ∀ (str : GoFunc) (desc : Loc) (opts : GoSlice) (vs : List GoInterface),
      {{ grpcStreamerOk streamCallOptsOk conn addrs clientRes str ∗
        grpcStreamerEndOk streamCallOptsOk conn addrs clientRes str ∗ levelTok 0 ∗ R ∗
        (∃ sd : google_golang_org.grpc.StreamDesc, desc ↦□ sd ∗
          ⌜sd.ClientStreams' = true ∨ sd.ServerStreams' = true⌝ ∗
            ∃ (dsl : GoSlice) (sds : List google_golang_org.grpc.StreamDesc),
             structFieldRef google_golang_org.grpc.ServiceDesc go!"Streams"
               (globalAddr etcdserverpb.Maintenance_ServiceDesc) ↦□ dsl ∗ dsl ↦*□ sds ∗
             ⌜sds[0]? = some sd⌝) ∗ opts ↦*□ vs ∗ streamCallOptsOk vs }}
        (streamIcCall ic #(GoInterface.ok ci) #desc #conn #go!"/etcdserverpb.Maintenance/Snapshot" str #opts)
      {{ (cs err : GoInterface), RET (PairV #cs #err); levelTok 0 ∗
        ((⌜err = GoInterface.nil⌝ ∗ starts cs accept digest E finish) ∨ cliOpenErr err) }})

theorem open_connection [HasExt reflectExt]
    (conn : Loc) (ci : GoInterfaceOk)
    (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (E : GoInterface → IProp GF) (R : IProp GF) (addrs : List GoString) (ics : List GoFunc)
    (hnew : grpc.ClientConn.NewStream.spec (GF := GF) (hG := hG))
    (finish : Completion GF := none) :
    ∀ (r l : Loc) (sl : GoSlice) (vs : List GoInterface),
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
        retryMaintenanceAt r conn ∗ levelTok 0 ∗ connection conn addrs ics ci accept digest E R finish ∗
        l ↦ (zeroValDef : etcdserverpb.SnapshotRequest) ∗
        sl ↦*□ vs ∗ ownSliceCap (V := GoInterface) sl (DFrac.own 1) ∗ streamCallOptsOk vs }}
        (App (App (App (Val (r @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.retryMaintenanceClient.ty
          @!! go!"Snapshot")) (Val #(GoInterface.ok ci))) (Val #l)) (Val #sl))
      {{ (st err : GoInterface), RET (PairV #st #err); levelTok 0 ∗
          ((⌜err = GoInterface.nil⌝ ∗ opened st accept digest E finish) ∨
           (⌜err ≠ GoInterface.nil ∧ clientErr err⌝ ∗ statusErrOk err)) }} := by
  apply retryMaintenanceClient.Snapshot.wp_proofStream
  apply maintenanceClient.Snapshot.wp_proofStream _ _ _ _ _ _ finish client.grpc.wp_StaticMethod
  intro desc opts vs
  iintro %Ψ ⟨#Hgrpc, Hl, Hconn, Hd, #Hsl, #Hok⟩ HΨ
  iunfold connection at Hconn
  icases Hconn with ⟨#Hcc, %d, %ic, #Hco, %hic, HR, #Hic⟩
  iapply (hnew conn addrs ics clientRes d (GoInterface.ok ci) desc
    go!"/etcdserverpb.Maintenance/Snapshot" opts)
  iframe Hgrpc Hcc Hco
  iintro %str #Hstr #HendStr
  simp only [hic]
  iapply Hic $$ %str %desc %opts %vs [Hl HR Hd] HΨ
  iframe Hstr HendStr Hl HR Hd Hsl Hok

/-- Compose the generated stub, the policy wrapper, the receive loop
and grpc's NewStream. The remaining stream obligation is on the
interceptor, which alone decides whether to buffer and replay. -/
theorem maintenance.Snapshot.wp_proofConnection [HasExt reflectExt]
    (mp conn : Loc) (nr : w64) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (E : GoInterface → IProp GF) (R : IProp GF) (addrs : List GoString) (ics : List GoFunc)
    (hnew : grpc.ClientConn.NewStream.spec (GF := GF) (hG := hG))
    (finish : Completion GF := none) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      globalAddr go_etcd_io.etcd.client.v3.defaultStreamMaxRetries ↦□ nr ∗
      maintenanceRemoteAt mp conn ∗ maintenanceLogger mp ∗ ctxErrClient ci cd ∗
      connection conn addrs ics ci accept digest E R finish }}
    (App (Val (mp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.maintenance.ty @!!
      go!"Snapshot")) (Val #(GoInterface.ok ci)))
  {{ (out err : GoInterface), RET (PairV #out #err); levelTok 0 ∗
    ((∃ rc : Loc, ⌜out = interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.client.v3.snapshotReadCloser.ty) #rc ∧ err = GoInterface.nil⌝ ∗
      clientPipe rc ci accept digest E finish) ∨
    (⌜out = GoInterface.nil ∧ err ≠ GoInterface.nil ∧ clientErr err⌝ ∗ statusErrOk err)) }} := by
  apply maintenance.Snapshot.wp_proofStream mp conn nr ci cd accept digest E
    (connection conn addrs ics ci accept digest E R finish) finish
  exact open_connection conn ci accept digest E R addrs ics hnew finish

theorem maintenance.SnapshotWithVersion.wp_proofConnection [HasExt reflectExt]
    (mp conn : Loc) (nr : w64) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (E : GoInterface → IProp GF) (R : IProp GF) (addrs : List GoString) (ics : List GoFunc)
    (hnew : grpc.ClientConn.NewStream.spec (GF := GF) (hG := hG))
    (finish : Completion GF := none) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      globalAddr go_etcd_io.etcd.client.v3.defaultStreamMaxRetries ↦□ nr ∗
      maintenanceRemoteAt mp conn ∗ maintenanceLogger mp ∗ ctxErrClient ci cd ∗
      connection conn addrs ics ci accept digest E R finish }}
    (App (Val (mp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.maintenance.ty @!!
      go!"SnapshotWithVersion")) (Val #(GoInterface.ok ci)))
  {{ (out : Loc) (err : GoInterface), RET (PairV #out #err); levelTok 0 ∗
    ((⌜err = GoInterface.nil⌝ ∗ versionedPipe out ci accept digest E finish) ∨
    (⌜out = null ∧ err ≠ GoInterface.nil ∧ clientErr err⌝ ∗ statusErrOk err)) }} := by
  apply maintenance.SnapshotWithVersion.wp_proofStream mp conn nr ci cd accept digest E
    (connection conn addrs ics ci accept digest E R finish) finish
  exact open_connection conn ci accept digest E R addrs ics hnew finish

end Perennial.EtcdGrove.backend.SnapshotPipe

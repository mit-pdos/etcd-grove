/- The same generated Snapshot client works with the direct stream
and with the server-streaming retry wrapper. -/
module

public import Proof.go_etcd_io.etcd.client.v3.SnapshotPhysicalLinked
public import Proof.go_etcd_io.etcd.client.v3.SnapshotVersionLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic EtcdPb go_etcd_io.etcd.api.v3
open _root_.Perennial.go_etcd_io.etcd.client.v3 (serverStreamingRetryingStream)

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.client.v3.Assumptions] [HasExt reflectExt]

def raw (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (cs : GoInterface) : IProp GF :=
  iprop(∃ (γ : StreamNames) (Md : GoString → GrpcMd → IProp GF)
      (cd : context.ContextDesc (IProp GF)),
    cliStreamIs cs γ req pbSnapshotResponseS (fun _ _ => iprop(True)) Md
      (fun _ _ => delivery γ accept digest) cd clientRes noRefine ∗
    cliSendTok (Req := req) γ [] ∗ cliRecvTok (Rep := pbSnapshotResponseS) γ [])

abbrev svcSpec (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (_ : GoString) (_ : GrpcMd) : StreamSpec (pbSnapshotResponseT (GF := GF)).toStreamMsg :=
  fun γ Dn => iprop(⌜Dn = delivery γ accept digest⌝)

theorem physical_raw (conn : Loc) (addrs : List GoString) (om : GrpcMd)
    (accept : Data → Nat → Prop) (digest : List w8 → List w8) (cs : GoInterface) :
    retryPhysical (GF := GF) conn addrs om pbSnapshotRequestT pbSnapshotResponseT
        (svcSpec accept digest) cs ⊢ raw accept digest cs := by
  iintro Hr
  iunfold retryPhysical at Hr
  icases Hr with ⟨%l, %γ, %Dn, %cd, %he, #Hcs, Hst, Hrt, #Hspec⟩
  subst cs
  let Md := fun a md => iprop(⌜a ∈ addrs⌝ ∗ grpcAttemptMd (GF := GF) conn om md)
  ihave #Hcs' := cliStreamIs_forgetCx _ _ _ _ _ _ _ _ _ _ _ $$ Hcs
  ihave #Hs := stream_delivery _ γ (fun _ _ => iprop(True)) Md Dn cd clientRes grpcErrShape
    accept digest $$ []
  · iframe Hcs'
    iintro !> %a %md ⟨%ha, -⟩
    iapply Hspec $$ %a %md %ha
  unfold raw
  iexists γ, Md, cd
  isplitr
  · iapply (cliStreamIs_mono _ γ req pbSnapshotResponseS _ Md Md _ cd clientRes
      grpcErrShape noRefine) $$ [] [] Hs
    · iintro !> %a %md Hmd; iexact Hmd
    · iintro !> %e -; itrivial
  iframe Hst
  simp only [cliRecvTok, pbSnapshotResponseT]
  iexact Hrt

theorem raw_fresh (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (cs : GoInterface) :
    raw (GF := GF) accept digest cs ⊢ freshCall accept digest cs := by
  unfold raw freshCall retryFresh
  iintro ⟨%γ, %Md, %cd, #Hcs, Hst, Hrt⟩
  iexists γ, Md, (fun _ _ => delivery γ accept digest), cd, clientRes, noRefine, (fun _ => True)
  isplitr
  · ipureintro; rfl
  iframe Hcs Hst
  iintro -
  unfold physical
  iexists γ, Md, cd, noRefine
  iframe Hcs Hrt

theorem raw_direct (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (cs : GoInterface) :
    raw (GF := GF) accept digest cs ⊢ starts cs accept digest noRefine := by
  unfold raw
  iintro ⟨%γ, %Md, %cd, #Hcs, Hst, Hrt⟩
  iapply (starts_of_raw cs γ (fun _ _ => iprop(True)) Md cd clientRes noRefine accept digest rfl
    client.grpc.GenericClientStream.wp_Send client.grpc.GenericClientStream.wp_Recv
    client.grpc.GenericClientStream.wp_CloseSend client.grpc.GenericClientStream.wp_Context)
  iframe Hcs Hst Hrt

variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

theorem starts_retry (s : Loc) (accept : Data → Nat → Prop) (digest : List w8 → List w8) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      retryAllocated s (raw accept digest) ⊢
    starts (GoInterface.ok (retryIface s)) accept digest noRefine := by
  iintro ⟨#Hpkg, Ha⟩
  iunfold retryAllocated at Ha
  icases Ha with ⟨%cs, %f, %ci, %cd, %c, %co, #Honce, Hmu, Hb, Hfield, Hclosed, Hgood,
    #Hctx, #Hcd, #Hc, #Hlg, #Ho, #Hco, #Hf, Hraw, #Hcall⟩
  ihave #Hcb : callback (GF := GF) s ci accept digest $$ []
  · unfold callback
    iframe Honce
    iexists f
    iframe Hf
    iintro !> %Φ !> Hl HΦ
    iapply Hcall $$ Hl
    inext
    iintro %st %e ⟨Hl, Hres⟩
    iapply HΦ
    iframe Hl
    icases Hres with (⟨%he, Hr⟩ | #Herr)
    · ileft; iframe %he; iapply raw_fresh $$ Hr
    · iright; iexact Herr
  ihave Hfresh := raw_fresh accept digest cs $$ Hraw
  let S : IProp GF := iprop(retryMu s ∗ s.[serverStreamingRetryingStream, go!"ClientStream"] ↦ cs ∗
    s.[serverStreamingRetryingStream, go!"wasClosedSend"] ↦ false ∗
    s.[serverStreamingRetryingStream, go!"receivedGood"] ↦ false)
  unfold starts
  iexists retryIface s, iprop(S ∗ retryBuffer s [] ∗ freshCall accept digest cs),
    iprop(S ∗ (∃ l : Loc, request s l) ∗ retrySent req pbSnapshotResponseS ⟨[]⟩
      (levelTok 0) (physical accept digest []) cs)
  isplitr
  · ipureintro; rfl
  isplitl [Hmu Hfield Hclosed Hgood Hb Hfresh]
  · unfold S; iframe
  isplitr
  · iintro %l %Φ !> ⟨Hl, ⟨HS, Hb, Hfresh⟩, Hreq⟩ HΦ
    iunfold S at HS
    icases HS with ⟨Hmu, Hfield, Hclosed, Hgood⟩
    ihave Hreq := snapshotRequestLiteral l $$ Hreq
    iapply (serverStreamingRetryingStream.SendMsg.wp_proofFresh s cs req pbSnapshotResponseS
      l ⟨[]⟩ (Nat.zero_lt_succ _) (levelTok 0) (physical accept digest []))
      $$ [$Hpkg $Hmu $Hfield $Hb $Hreq $Hl $Hfresh]
    inext
    iintro %e ⟨Hmu, Hfield, Hb, Hreq, Hl, Hres⟩
    iapply HΦ
    iframe Hl
    icases Hres with (⟨%he, Hsent⟩ | #Herr)
    · ileft
      unfold S
      iframe %he Hmu Hfield Hclosed Hgood Hsent
      iexists l
      unfold request
      iframe
    · iright; iexact Herr
  iintro %Φ !> ⟨Hl, HS, ⟨%l, Hreq⟩, Hsent⟩ HΦ
  iunfold S at HS
  icases HS with ⟨Hmu, Hfield, Hclosed, Hgood⟩
  iapply (serverStreamingRetryingStream.CloseSend.wp_proofSent s cs req pbSnapshotResponseS
    ⟨[]⟩ (levelTok 0) (physical accept digest [])) $$ [$Hpkg $Hmu $Hfield $Hclosed $Hl $Hsent]
  inext
  iintro %e ⟨Hmu, Hfield, -, Hl, Hres⟩
  iapply HΦ
  iframe Hl
  icases Hres with (⟨%he, Hp⟩ | #Herr)
  · ileft
    iframe %he
    iintro %p #Hgen
    iapply (opened_retry s l p c co ci cd accept digest)
    iframe Hpkg Hc Hlg Ho Hco Hctx Hcd Hcb Hgen
    unfold cursorAt
    simp only [List.isEmpty_nil, Bool.not_true]
    iframe Hreq Hmu Hgood
    iexists cs
    iframe Hfield Hp
  · iright; iexact Herr

/-- For every server attempt the Snapshot request carries no linear
resource. Each physical stream receives its own response cursor. -/
abbrev snapshotServers (addrs : List GoString) (accept : Data → Nat → Prop)
    (digest : List w8 → List w8) : IProp GF :=
  isGrpcStreamsMd (Req := req) (Rep := pbSnapshotResponseT.toStreamMsg) addrs
    go!"/etcdserverpb.Maintenance/Snapshot" (fun _ _ _ => iprop(True)) (svcSpec accept digest)

theorem connection_of_retry (conn : Loc) (addrs : List GoString) (ics : List GoFunc)
    (d : GrpcConnOpts) (si : GoFunc) (hsi : d.streamIc = some si)
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (om : GrpcMd)
    (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (hreq : streamReqModelOf GF etcdserverpb.SnapshotRequest.ty = some pbSnapshotRequestT)
    (hrep : streamRepModelOf GF etcdserverpb.SnapshotResponse.ty = some pbSnapshotResponseT) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      grpcConn conn addrs ics [] clientRes ∗ grpcConnOpts conn d ∗ retryInterceptor si ∗
      snapshotServers addrs accept digest ∗ ctxOk ci cd ∗ metadata.outMD ci om ⊢
    connection conn addrs ics ci accept digest noRefine iprop(True) := by
  iintro ⟨#Hpkg, #Hconn, #Hco, Hic, #Hreg, #Hctx, #Hmd⟩
  iunfold retryInterceptor at Hic
  icases Hic with #Hic
  unfold connection
  iframe Hconn
  iexists d, si
  iframe Hco %hsi
  isplitr
  · itrivial
  iintro !> %str %desc %sl %vs %Φ !> ⟨#Hstr, Hl, -, ⟨%sd, #Hsd, %hsd⟩, #Hsl, #Hok⟩ HΦ
  iapply Hic $$ %conn %go!"/etcdserverpb.Maintenance/Snapshot"
    %ci %cd %om %desc %sl %vs %str %(raw accept digest)
    %(fun cs => starts cs accept digest noRefine) [Hl]
  · iframe Hl Hctx Hmd Hsl Hok
    isplitr
    · iexists sd; iexact Hsd
    isplitr
    · iintro !> %ci' %cd' %om' %g %gs #Hctx' #Hmd' #Hg #Hgok !> %Ξ !> Htok HΞ
      iunfold grpcStreamerOk at Hstr
      iapply Hstr $$ %go!"/etcdserverpb.Maintenance/Snapshot" %pbSnapshotRequestT
        %pbSnapshotResponseT %hreq %hrep %(fun _ (_ : req.M) => (iprop(True) : IProp GF))
        %(svcSpec accept digest) %ci' %cd' %om' %desc %g %gs %(levelTok 0) [Htok]
      · iframe Htok Hreg Hctx' Hmd' Hg Hgok
        isplitr
        · ipureintro; rfl
        iexists sd
        iframe Hsd %hsd
      iintro !> %st %err ⟨Htok, Hres⟩
      iapply HΞ
      iframe Htok
      icases Hres with (⟨%he, Hphys⟩ | ⟨%he, #Herr⟩)
      · ileft
        iframe %he
        iapply physical_raw conn addrs om' accept digest st
        iunfold retryPhysical
        iexact Hphys
      iright
      iframe %he
      iapply cliOpenErr_of_cliStreamErr $$ Herr
    isplitr
    · iintro !> %cs Hr; iapply raw_direct $$ Hr
    iintro !> %s Ha
    iapply starts_retry $$ [$Hpkg $Ha]
  iintro !> %cs %e ⟨Hl, Hres⟩
  iapply HΦ
  iframe Hl
  icases Hres with (⟨%he, Hs⟩ | ⟨-, #Herr⟩)
  · ileft; iframe %he Hs
  · iright; iexact Herr

end Perennial.EtcdGrove.backend.SnapshotPipe

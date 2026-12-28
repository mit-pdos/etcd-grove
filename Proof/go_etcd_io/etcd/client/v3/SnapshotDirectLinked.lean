/- The direct Snapshot stream sends its request once and carries the
same response cursor through every call of the generated Recv method. -/
module

public import Proof.go_etcd_io.etcd.client.v3.SnapshotPhysicalLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic EtcdPb go_etcd_io.etcd.api.v3

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.client.v3.Assumptions] [HasExt reflectExt]

/-- A direct call to the generated Recv uses the physical stream's
receive rule with its current history. No replay can change streams. -/
theorem opened_direct (p : Loc) (si : GoInterfaceOk) (accept : Data → Nat → Prop)
    (digest : List w8 → List w8) (finish : Completion GF) :
    physical finish accept digest [] (GoInterface.ok si) ∗
      structFieldRef (google_golang_org.grpc.GenericClientStream etcdserverpb.SnapshotRequest
        etcdserverpb.SnapshotResponse) go!"ClientStream" p ↦□ (GoInterface.ok si) ⊢
    opened (GoInterface.ok (generic p)) accept digest noRefine finish := by
  iintro ⟨Hcur, #Hf⟩
  unfold opened
  iexists generic p, (fun xs => physical finish accept digest xs (GoInterface.ok si))
  iframe Hcur
  isplitr
  · ipureintro; rfl
  unfold receives
  iintro !> %xs %Φ !> ⟨#Hio, Hl, Hcur⟩ HΦ
  iapply (client.grpc.GenericClientStream.wp_Recv etcdserverpb.SnapshotRequest.ty
    etcdserverpb.SnapshotResponse.ty etcdserverpb.SnapshotRequest etcdserverpb.SnapshotResponse
    p si Φ)
  iframe Hf
  iintro %out Hout
  ihave Hrecv := recv_physical finish accept digest si xs out $$ Hio
  iunfold retryCall at Hrecv
  iapply Hrecv $$ [Hl Hcur Hout]
  · iframe Hl Hcur
    unfold snapshotRespAny
    iexists _
    iexact Hout
  inext
  iintro %e ⟨Hl, Hres, -⟩
  iexists e
  isplitr
  · ipureintro; rfl
  iunfold seen at Hres
  icases Hres with (⟨%he, %x, Hnext, %hp, Hout⟩ | ⟨%γ, #Hend, -⟩)
  · subst e
    simp only [↓reduceIte]
    iapply HΦ
    iframe Hl
    ileft
    isplitr
    · ipureintro; rfl
    iexists x
    iframe Hnext %hp Hout
  · ihave #Hbase := recvEndWith.base finish _ noRefine _ _ $$ Hend
    iunfold recvEnd at Hbase
    icases Hbase with ⟨%hne, -⟩
    simp only [hne, ↓reduceIte]
    iapply HΦ
    iframe Hl
    iright; iexists γ; iexact Hend

/-- Send the empty request and close the send side, keeping the
physical receive cursor and its optional completion rule for Recv. -/
theorem starts_of_raw_end (cs : GoInterface) (γ : StreamNames)
    (Md : GoString → GrpcMd → IProp GF) (cd : context.ContextDesc (IProp GF))
    (E : GoInterface → IProp GF) (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (finish : Completion GF) :
    cliStreamIs cs γ req pbSnapshotResponseS (fun _ _ => iprop(True)) Md
        (fun _ _ => delivery γ accept digest) cd clientRes E ∗
      physicalEnd finish cs γ Md (fun _ _ => delivery γ accept digest) E ∗
      cliSendTok (Req := req) γ [] ∗ cliRecvTok (Rep := pbSnapshotResponseS) γ [] ⊢
    starts cs accept digest noRefine finish := by
  iintro ⟨#Hs, #Hmore, Hst, Hrt⟩
  ihave #Hraw := Hs
  iunfold cliStreamIs at Hs
  icases Hs with ⟨%si, %he, #Hsend, -, #Hclose, -⟩
  subst cs
  let cur := physical finish accept digest [] (GoInterface.ok si)
  ihave Hcur : cur $$ [Hrt]
  · unfold cur physical
    iexists γ, Md, cd, E
    iframe Hraw Hmore Hrt
  iunfold starts
  iexists si, iprop(cliSendTok (Req := req) γ [] ∗ cur),
    iprop(cliSendTok (Req := req) γ [⟨[]⟩] ∗ cur)
  isplitr
  · ipureintro; rfl
  iframe Hst Hcur
  isplitr
  · iintro %l %Φ !> ⟨Hl, ⟨Hst, Hcur⟩, Hreq⟩ HΦ
    ihave Hreq := snapshotRequestLiteral l $$ Hreq
    have hty : msgAny (pbSnapshotRequestT (GF := GF)).ty l =
        interface.mkOk (go.GoType.PointerType etcdserverpb.SnapshotRequest.ty) #l := rfl
    rw [← hty]
    iapply Hsend $$ %([] : List SnapshotReqC) %l %(⟨[]⟩ : SnapshotReqC) %(levelTok 0) [Hl Hst Hreq]
    · iframe Hl Hst Hreq
      isplitr
      · ipureintro; rfl
      isplitr
      · itrivial
      ipureintro; exact Nat.zero_lt_succ _
    iintro !> %err ⟨Hl, -, Hres⟩
    iapply HΦ
    iframe Hl
    icases Hres with (⟨%hn, Hst⟩ | ⟨#Herr, -⟩)
    · isimp only [List.nil_append] at Hst
      ileft; iframe %hn Hcur; iexact Hst
    · iright; iapply cliOpenErr_of_cliStreamErr $$ Herr
  iintro %Φ !> ⟨Hl, Hst, Hcur⟩ HΦ
  iapply Hclose $$ %([⟨[]⟩] : List SnapshotReqC) %(levelTok 0) [Hl Hst]
  · iframe Hl Hst
    ipureintro; rfl
  iintro !> %err ⟨Hl, -, Hres⟩
  iapply HΦ
  iframe Hl
  icases Hres with (%hn | #Herr)
  · ileft
    iframe %hn
    iintro %p #Hf
    iapply (opened_direct p si accept digest finish)
    iframe Hcur Hf
  · iright; iapply cliOpenErr_of_cliStreamErr $$ Herr

end Perennial.EtcdGrove.backend.SnapshotPipe

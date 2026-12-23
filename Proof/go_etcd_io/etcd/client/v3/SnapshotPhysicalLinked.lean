/- Snapshot attempts share an immutable request value and a private
response buffer. An attempt may replace the physical stream only if its
receive history is empty. -/
module

public import Proof.go_etcd_io.etcd.client.v3.SnapshotReplayLinked
public import Proof.go_etcd_io.etcd.client.v3.SnapshotRetryOnceLinked
public import Proof.google_golang_org.grpc.GenericClientStream__Recv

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

abbrev req := (pbSnapshotRequestT (GF := GF)).toStreamMsg
abbrev noRefine (_ : GoInterface) : IProp GF := iprop(True)
abbrev reqMsg (l : Loc) : GoInterface := msgAny etcdserverpb.SnapshotRequest.ty l
abbrev respMsg (out : Loc) : GoInterface := msgAny etcdserverpb.SnapshotResponse.ty out

def physical (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (xs : List SnapshotRespC) (cs : GoInterface) : IProp GF :=
  iprop(∃ (γ : StreamNames) (Md : GoString → GrpcMd → IProp GF)
      (cd : context.ContextDesc (IProp GF)) (E : GoInterface → IProp GF),
    cliStreamIs cs γ req pbSnapshotResponseS (fun _ _ => iprop(True)) Md
      (fun _ _ => delivery γ accept digest) cd clientRes E ∗
    cliRecvTok (Rep := pbSnapshotResponseS) γ xs)

/-- Preserve the request and its buffered pointer throughout a replay. -/
def request (s l : Loc) : IProp GF :=
  iprop(retryBuffer s [reqMsg l] ∗ (req (GF := GF)).send l ⟨[]⟩)

def cursorAt (s l : Loc) (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (xs : List SnapshotRespC) : IProp GF :=
  iprop(request s l ∗ retryMu s ∗
    s.[serverStreamingRetryingStream, go!"receivedGood"] ↦ (!xs.isEmpty) ∗
    ∃ cs : GoInterface, s.[serverStreamingRetryingStream, go!"ClientStream"] ↦ cs ∗
      physical accept digest xs cs)

def response (next : List SnapshotRespC → IProp GF) (accept : Data → Nat → Prop)
    (digest : List w8 → List w8) (xs : List SnapshotRespC) (out : Loc) (e : GoInterface) : IProp GF :=
  iprop((⌜e = GoInterface.nil⌝ ∗ ∃ c : SnapshotRespC, next (xs ++ [c]) ∗
    ⌜Progress accept digest xs c⌝ ∗ snapshotRespRecv out c) ∨
    (∃ γ : StreamNames, recvEnd γ noRefine xs e))

def toReplay (s l out : Loc) (xs : List SnapshotRespC) : IProp GF :=
  iprop(⌜xs = []⌝ ∗ request s l ∗ s.[serverStreamingRetryingStream, go!"receivedGood"] ↦ false ∗
    snapshotRespAny out)

def seen (accept : Data → Nat → Prop) (digest : List w8 → List w8) (si : GoInterfaceOk)
    (xs : List SnapshotRespC) (out : Loc) (e : GoInterface) : IProp GF :=
  iprop((⌜e = GoInterface.nil⌝ ∗ ∃ c : SnapshotRespC,
    physical accept digest (xs ++ [c]) (GoInterface.ok si) ∗
    ⌜Progress accept digest xs c⌝ ∗ snapshotRespRecv out c) ∨
    (∃ γ : StreamNames, recvEnd γ noRefine xs e ∗ snapshotRespAny out))

theorem recv_physical (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (si : GoInterfaceOk) (xs : List SnapshotRespC) (out : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.io ⊢
      retryCall si go!"RecvMsg" #(respMsg out)
        iprop(levelTok 0 ∗ physical accept digest xs (GoInterface.ok si) ∗ snapshotRespAny out)
        (fun e => iprop(levelTok 0 ∗ seen accept digest si xs out e ∗
          (⌜e = GoInterface.nil⌝ ∨ eofIs e ∨ cliOpenErr e))) := by
  iintro #Hio
  iunfold retryCall
  iintro %Φ !> ⟨Hl, Hp, Hout⟩ HΦ
  iunfold physical at Hp
  icases Hp with ⟨%γ, %Md, %cd, %E, #Hcs, Htok⟩
  ihave #Hs := Hcs
  iunfold cliStreamIs at Hs
  icases Hs with ⟨%si', %he, -, #Hrecv, -⟩
  cases he
  ihave ⟨Htok, #Hlb⟩ := cliRecvTok_lb (Rep := pbSnapshotResponseS) γ xs $$ Htok
  iapply Hrecv $$ %xs %out %(levelTok 0) [Hl Htok Hout]
  · iframe Hl Htok Hout
    ipureintro; rfl
  iintro !> %e ⟨Hl, Hres⟩
  iapply HΦ
  try dsimp only
  iframe Hl
  unfold seen
  icases Hres with (⟨%hn, %a, %md, %c, -, -, Hc, Hd, Htok⟩ |
      ⟨#Heof, %hne, -, #Hend, Hout⟩ | ⟨#Herr, Hout⟩)
  · ihave ⟨Htok, %hp⟩ := delivery_recv γ accept digest xs c $$ [Htok Hd]
    · iframe Htok Hd
    isplitl [Htok Hc]
    · ileft; iframe %hn
      iexists c
      iframe %hp Hc
      unfold physical
      iexists γ, Md, cd, E
      iframe Hcs Htok
    ileft; ipureintro; exact hn
  · isplitl [Hout]
    · iright; iexists γ
      iframe Hout
      ihave #Hstatus := eof_statusErrOk e $$ [$Hio $Heof]
      unfold recvEnd
      iframe %hne Hstatus Hlb
      ileft; iframe Heof Hend
    iright; ileft; iexact Heof
  · isplitl [Hout]
    · iright; iexists γ
      iframe Hout
      ihave #He := Herr
      iunfold cliStreamErr at He
      icases He with ⟨%hne, #Hstatus, -⟩
      unfold recvEnd
      iframe Hstatus Hlb
      isplitr
      · ipureintro; exact hne.1
      iright; ileft; iapply cliStreamErr_forget $$ Herr
    iright; iright; iapply cliOpenErr_of_cliStreamErr $$ Herr

abbrev freshCall (accept : Data → Nat → Prop) (digest : List w8 → List w8) :=
  retryFresh (GF := GF) req pbSnapshotResponseS ⟨[]⟩ (levelTok 0) (physical accept digest [])

def callback (s : Loc) (ci : GoInterfaceOk) (accept : Data → Nat → Prop)
    (digest : List w8 → List w8) : IProp GF :=
  iprop(retryOnceAt s ∗ ∃ f : GoFunc, s.[serverStreamingRetryingStream, go!"streamerCall"] ↦□ f ∗
    □ {{ levelTok 0 }} (App (Val #f) (Val #(GoInterface.ok ci)))
      {{ (st e : GoInterface), RET (PairV #st #e); levelTok 0 ∗
        ((⌜e = GoInterface.nil⌝ ∗ freshCall accept digest st) ∨ cliOpenErr e) }})

instance callback_persistent (s : Loc) (ci : GoInterfaceOk) (accept : Data → Nat → Prop)
    (digest : List w8 → List w8) : Persistent (callback (GF := GF) s ci accept digest) := by
  unfold callback; infer_instance

theorem once (s l out : Loc) (ci : GoInterfaceOk) (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (xs : List SnapshotRespC) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      callback s ci accept digest ∗ cursorAt s l accept digest xs ∗ snapshotRespAny out }}
      (App (Val (s @!! go.GoType.PointerType serverStreamingRetryingStream.ty
        @!! go!"receiveMsgAndIndicateRetry")) (Val #(respMsg out)))
    {{ (again : Bool) (err : GoInterface), RET (PairV #again #err);
      levelTok 0 ∗ retryStep s iprop(callback s ci accept digest ∗ toReplay s l out xs)
        (response (cursorAt s l accept digest) accept digest xs out) again err }} := by
  iintro %Φ ⟨#Hpkg, Hl, #Hcb, Hcur, Hout⟩ HΦ
  ihave #Hcb2 := Hcb
  iunfold callback at Hcb2
  icases Hcb2 with ⟨#Honce, -⟩
  ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  iunfold cursorAt at Hcur
  icases Hcur with ⟨Hreq, Hmu, Hgood, %cs, Hfield, Hp⟩
  ihave ⟨%si, %hcs, Hp⟩ : (∃ si : GoInterfaceOk,
      ⌜cs = GoInterface.ok si⌝ ∗ physical accept digest xs cs : IProp GF) $$ [Hp]
  · unfold physical
    icases Hp with ⟨%γ, %Md, %cd, %E, #Hcs, Htok⟩
    ihave #Hs := Hcs
    iunfold cliStreamIs at Hs
    icases Hs with ⟨%si, %he, -⟩
    iexists si
    iframe %he
    iexists γ, Md, cd, E
    iframe Hcs Htok
  subst cs
  iapply (serverStreamingRetryingStream.receiveMsgAndIndicateRetry.wp_proof s si
    (!xs.isEmpty) (respMsg out)
    iprop(physical accept digest xs (GoInterface.ok si) ∗ snapshotRespAny out)
    (seen accept digest si xs out)) $$ [Hl Hmu Hfield Hgood Hp Hout]
  · iframe Hpkg Honce Hmu Hfield Hgood Hl Hp Hout
    iapply recv_physical $$ Hio
  inext
  iintro %again %err ⟨Hmu, Hfield, Hl, Hseen, Hchoice⟩
  iapply HΦ
  iframe Hl
  iunfold seen at Hseen
  unfold retryStep
  icases Hseen with (⟨%hn, %c, Hp, %hp, Hc⟩ | ⟨%γ, #Hend, Hout⟩)
  · subst err
    icases Hchoice with (⟨%ha, Hgood, -⟩ | ⟨-, -, #Herr, -⟩)
    · subst again
      simp only [Bool.false_eq_true, ↓reduceIte]
      isplitl
      · unfold response
        ileft
        isplitr
        · ipureintro; rfl
        iexists c
        iframe %hp Hc
        unfold cursorAt
        simp only [List.isEmpty_append, List.isEmpty_cons, Bool.and_false, Bool.not_false]
        iframe Hreq Hmu Hgood
        iexists GoInterface.ok si
        iframe Hfield Hp
      itrivial
    · iunfold cliOpenErr at Herr
      icases Herr with ⟨%hne, -⟩
      exact absurd rfl hne.1
  · isplitr
    · unfold response; iright; iexists γ; iexact Hend
    cases again with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    | true =>
      simp only [↓reduceIte]
      icases Hchoice with (⟨%ha, -⟩ | ⟨Hgood, %hgood, -⟩)
      · cases ha
      have hx : xs = [] := by
        have := hgood trivial
        cases xs with
        | nil => rfl
        | cons _ _ => cases this
      subst xs
      simp only [List.isEmpty_nil, Bool.not_true]
      iframe Hmu
      isplitl [Hreq Hout Hgood]
      · iframe Hcb
        unfold toReplay
        iframe Hreq Hout Hgood
        ipureintro; rfl
      isplitl [Hfield]
      · iexists GoInterface.ok si; iexact Hfield
      iunfold recvEnd at Hend
      icases Hend with ⟨-, -, #Hlb, -⟩
      iintro !> %e #He
      unfold response
      iright
      iexists γ
      unfold recvEnd
      ihave #H := He
      iunfold cliOpenErr at H
      icases H with ⟨%hne, #Hse, -⟩
      iframe Hse Hlb
      isplitr
      · ipureintro; exact hne.1
      iright; iright
      iframe He
      isplitr
      · ipureintro; rfl
      imodintro; itrivial

/-- Calling the saved streamer and repeating exactly one send and
close gives the same initial cursor, even with a new stream name. -/
theorem replay (s l out : Loc) (ci : GoInterfaceOk) (accept : Data → Nat → Prop)
    (digest : List w8 → List w8) (xs : List SnapshotRespC) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
       levelTok 0 ∗ (callback s ci accept digest ∗ toReplay s l out xs) ∗ retryMu s }}
      (App (Val (s @!! go.GoType.PointerType serverStreamingRetryingStream.ty
        @!! go!"reestablishStreamAndResendBuffer")) (Val #(GoInterface.ok ci)))
    {{ (st err : GoInterface), RET (PairV #st #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ retryMu s ∗
        (retryMu s -∗ s.[serverStreamingRetryingStream, go!"ClientStream"] ↦ st -∗
          callback s ci accept digest ∗ cursorAt s l accept digest xs ∗ snapshotRespAny out)) ∨
        cliOpenErr err) }} := by
  iintro %Φ ⟨#Hpkg, Hl, ⟨#Hcb, Hr⟩, Hmu⟩ HΦ
  ihave #Hcb2 := Hcb
  iunfold callback at Hcb2
  icases Hcb2 with ⟨-, %f, #Hf, #Hcall⟩
  iunfold toReplay at Hr
  icases Hr with ⟨%hx, Hreq, Hgood, Hout⟩
  subst xs
  iunfold request at Hreq
  icases Hreq with ⟨Hb, Hreq⟩
  iapply (serverStreamingRetryingStream.reestablishStreamAndResendBuffer.wp_proof s f ci req
    pbSnapshotResponseS l ⟨[]⟩ (Nat.zero_lt_succ _) (levelTok 0) (levelTok 0)
    (physical accept digest [])) $$ [Hmu Hb Hreq Hl]
  · iframe Hpkg Hmu Hf Hb Hreq Hl
    iexact Hcall
  inext
  iintro %st %e ⟨Hmu, Hb, Hreq, Hl, Hres⟩
  iapply HΦ
  iframe Hl
  icases Hres with (⟨%hn, Hphys⟩ | ⟨-, #Herr⟩)
  · ileft
    iframe %hn Hmu
    iintro Hmu Hfield
    iframe Hcb Hout
    unfold cursorAt request
    simp only [List.isEmpty_nil, Bool.not_true]
    iframe Hb Hreq Hmu Hgood
    iexists st
    iframe Hfield Hphys
  · iright; iexact Herr

variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

theorem recv_retry (s l out c co : Loc) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (accept : Data → Nat → Prop) (digest : List w8 → List w8) (xs : List SnapshotRespC) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      s.[serverStreamingRetryingStream, go!"client"] ↦□ c ∗ isClientLogger c ∗
      s.[serverStreamingRetryingStream, go!"callOpts"] ↦□ co ∗ retryOptsAt co ∗
      s.[serverStreamingRetryingStream, go!"ctx"] ↦□ (GoInterface.ok ci) ∗ ctxOk ci cd ∗
      levelTok 0 ∗ callback s ci accept digest ∗ cursorAt s l accept digest xs ∗ snapshotRespAny out }}
      (App (Val (s @!! go.GoType.PointerType serverStreamingRetryingStream.ty
        @!! go!"RecvMsg")) (Val #(respMsg out)))
    {{ (e : GoInterface), RET #e; levelTok 0 ∗
       response (cursorAt s l accept digest) accept digest xs out e }} := by
  exact serverStreamingRetryingStream.RecvMsg.wp_proofLoop s c co ci cd (respMsg out)
    iprop(callback s ci accept digest ∗ cursorAt s l accept digest xs ∗ snapshotRespAny out)
    iprop(callback s ci accept digest ∗ toReplay s l out xs)
    (response (cursorAt s l accept digest) accept digest xs out)
    client.v3.wp_waitRetryBackoff client.v3.Client.wp_GetLogger client.zap.wp_Error
    client.zap.Logger.wp_Error client.zap.Logger.wp_Warn
    (once s l out ci accept digest xs) (replay s l out ci accept digest xs)

abbrev retryIface (s : Loc) : GoInterfaceOk :=
  ⟨go.GoType.PointerType serverStreamingRetryingStream.ty, #s⟩

abbrev generic (p : Loc) : GoInterfaceOk :=
  ⟨go.GoType.PointerType (google_golang_org.grpc.GenericClientStream.ty
    etcdserverpb.SnapshotRequest.ty etcdserverpb.SnapshotResponse.ty), #p⟩

theorem opened_retry (s l p c co : Loc) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (accept : Data → Nat → Prop) (digest : List w8 → List w8) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      s.[serverStreamingRetryingStream, go!"client"] ↦□ c ∗ isClientLogger c ∗
      s.[serverStreamingRetryingStream, go!"callOpts"] ↦□ co ∗ retryOptsAt co ∗
      s.[serverStreamingRetryingStream, go!"ctx"] ↦□ (GoInterface.ok ci) ∗ ctxOk ci cd ∗
      callback s ci accept digest ∗ cursorAt s l accept digest [] ∗
      structFieldRef (google_golang_org.grpc.GenericClientStream etcdserverpb.SnapshotRequest
        etcdserverpb.SnapshotResponse) go!"ClientStream" p ↦□ (GoInterface.ok (retryIface s)) ⊢
    opened (GoInterface.ok (generic p)) accept digest noRefine := by
  iintro ⟨#Hpkg, #Hc, #Hlg, #Ho, #Hco, #Hctx, #Hcd, #Hcb, Hcur, #Hf⟩
  unfold opened
  iexists generic p, cursorAt s l accept digest
  iframe Hcur
  isplitr
  · ipureintro; rfl
  unfold receives
  iintro !> %xs %Φ !> ⟨-, Hl, Hcur⟩ HΦ
  iapply (grpc.GenericClientStream.Recv.wp_proof etcdserverpb.SnapshotRequest.ty
    etcdserverpb.SnapshotResponse.ty etcdserverpb.SnapshotRequest etcdserverpb.SnapshotResponse
    p (retryIface s) Φ)
  iframe Hf
  iintro %out Hout
  iapply (recv_retry s l out c co ci cd accept digest xs) $$ [Hl Hcur Hout]
  · iframe Hpkg Hc Hlg Ho Hco Hctx Hcd Hcb Hl Hcur
    unfold snapshotRespAny
    iexists _
    iexact Hout
  inext
  iintro %e ⟨Hl, Hres⟩
  iexists e
  isplitr
  · ipureintro; rfl
  iunfold response at Hres
  icases Hres with (⟨%he, %x, Hnext, %hp, Hout⟩ | ⟨%γ, #Hend⟩)
  · subst e
    simp only [↓reduceIte]
    iapply HΦ
    iframe Hl
    ileft
    isplitr
    · ipureintro; rfl
    iexists x
    iframe Hnext %hp Hout
  · ihave #Hend' := Hend
    iunfold recvEnd at Hend'
    icases Hend' with ⟨%hne, -⟩
    simp only [hne, ↓reduceIte]
    iapply HΦ
    iframe Hl
    iright; iexists γ; iexact Hend

end Perennial.EtcdGrove.backend.SnapshotPipe

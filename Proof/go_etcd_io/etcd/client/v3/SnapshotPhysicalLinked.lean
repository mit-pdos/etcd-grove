/- Snapshot attempts share an immutable request value and a private
response buffer. An attempt may replace the physical stream only if its
receive history is empty. -/
module

public import Proof.go_etcd_io.etcd.client.v3.SnapshotReplayLinked
public import Proof.go_etcd_io.etcd.client.v3.SnapshotRetryOnceLinked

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

/-- Only a stream registered for completion has the stronger receive rule.
The metadata, response content and error predicate are those of this attempt. -/
def physicalEnd (finish : Completion GF) (cs : GoInterface) (γ : StreamNames)
    (Md : GoString → GrpcMd → IProp GF)
    (Dn : GoString → GrpcMd → Nat → SnapshotRespC → IProp GF)
    (E : GoInterface → IProp GF) : IProp GF :=
  match finish with
  | none => iprop(True)
  | some f => cliRecvEndIs cs γ pbSnapshotResponseS Md Dn clientRes E f

instance physicalEnd_persistent (finish : Completion GF) (cs : GoInterface) (γ : StreamNames)
    (Md : GoString → GrpcMd → IProp GF)
    (Dn : GoString → GrpcMd → Nat → SnapshotRespC → IProp GF)
    (E : GoInterface → IProp GF) :
    Persistent (physicalEnd finish cs γ Md Dn E) := by
  cases finish <;> unfold physicalEnd <;> infer_instance

def physical (finish : Completion GF) (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (xs : List SnapshotRespC) (cs : GoInterface) : IProp GF :=
  iprop(∃ (γ : StreamNames) (Md : GoString → GrpcMd → IProp GF)
      (cd : context.ContextDesc (IProp GF)) (E : GoInterface → IProp GF),
    cliStreamIs cs γ req pbSnapshotResponseS (fun _ _ => iprop(True)) Md
      (fun _ _ => delivery γ accept digest) cd clientRes E ∗
    physicalEnd finish cs γ Md (fun _ _ => delivery γ accept digest) E ∗
    cliRecvTok (Rep := pbSnapshotResponseS) γ xs)

/-- Preserve the request and its buffered pointer throughout a replay. -/
def request (s l : Loc) : IProp GF :=
  iprop(retryBuffer s [reqMsg l] ∗ (req (GF := GF)).send l ⟨[]⟩)

def cursorAt (finish : Completion GF) (s l : Loc) (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (xs : List SnapshotRespC) : IProp GF :=
  iprop(request s l ∗ retryMu s ∗
    s.[serverStreamingRetryingStream, go!"receivedGood"] ↦ (!xs.isEmpty) ∗
    ∃ cs : GoInterface, s.[serverStreamingRetryingStream, go!"ClientStream"] ↦ cs ∗
      physical finish accept digest xs cs)

def response (finish : Completion GF) (next : List SnapshotRespC → IProp GF) (accept : Data → Nat → Prop)
    (digest : List w8 → List w8) (xs : List SnapshotRespC) (out : Loc) (e : GoInterface) : IProp GF :=
  iprop((⌜e = GoInterface.nil⌝ ∗ ∃ c : SnapshotRespC, next (xs ++ [c]) ∗
    ⌜Progress accept digest xs c⌝ ∗ snapshotRespRecv out c) ∨
    (∃ γ : StreamNames, recvEndWith finish γ noRefine xs e))

def toReplay (s l out : Loc) (xs : List SnapshotRespC) : IProp GF :=
  iprop(⌜xs = []⌝ ∗ request s l ∗ s.[serverStreamingRetryingStream, go!"receivedGood"] ↦ false ∗
    snapshotRespAny out)

def seen (finish : Completion GF) (accept : Data → Nat → Prop) (digest : List w8 → List w8) (si : GoInterfaceOk)
    (xs : List SnapshotRespC) (out : Loc) (e : GoInterface) : IProp GF :=
  iprop((⌜e = GoInterface.nil⌝ ∗ ∃ c : SnapshotRespC,
    physical finish accept digest (xs ++ [c]) (GoInterface.ok si) ∗
    ⌜Progress accept digest xs c⌝ ∗ snapshotRespRecv out c) ∨
    (∃ γ : StreamNames, recvEndWith finish γ noRefine xs e ∗ snapshotRespAny out))

omit [go_etcd_io.etcd.client.v3.Assumptions] [HasExt reflectExt] in
/-- A failed replay can report EOF with no server run. The extra
completion obligation is vacuous before receiving the first reply. -/
theorem recvEndWith.basic (finish : Completion GF) (γ : StreamNames)
    (xs : List SnapshotRespC) (e : GoInterface) (h : finish = none ∨ xs = []) :
    recvEnd γ noRefine xs e ⊢ recvEndWith finish γ noRefine xs e := by
  cases finish with
  | none => unfold recvEndWith; iintro H; iexact H
  | some f =>
    simp only [recvEndWith]
    iintro H
    iframe H
    iintro !> - %hne
    exact absurd (h.resolve_left (by simp)) hne

theorem recv_physical (finish : Completion GF) (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (si : GoInterfaceOk) (xs : List SnapshotRespC) (out : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.io ⊢
      retryCall si go!"RecvMsg" #(respMsg out)
        iprop(levelTok 0 ∗ physical finish accept digest xs (GoInterface.ok si) ∗ snapshotRespAny out)
        (fun e => iprop(levelTok 0 ∗ seen finish accept digest si xs out e ∗
          (⌜e = GoInterface.nil⌝ ∨ eofIs e ∨ cliOpenErr e))) := by
  iintro #Hio
  iunfold retryCall
  iintro %Φ !> ⟨Hl, Hp, Hout⟩ HΦ
  iunfold physical at Hp
  icases Hp with ⟨%γ, %Md, %cd, %E, #Hcs, #Hmore, Htok⟩
  ihave #Hs := Hcs
  iunfold cliStreamIs at Hs
  icases Hs with ⟨%si', %he, -, #Hrecv, -⟩
  cases he
  ihave ⟨Htok, #Hlb⟩ := cliRecvTok_lb (Rep := pbSnapshotResponseS) γ xs $$ Htok
  -- Both receive rules give the same per-message resources. At the end
  -- the chosen rule supplies the extra obligation, if any, for this cursor.
  ihave Hk : iprop(▷ ∀ e : GoInterface, levelTok 0 -∗
      ((⌜e = GoInterface.nil⌝ ∗ ∃ c : SnapshotRespC, snapshotRespRecv out c ∗
        delivery γ accept digest xs.length c ∗ cliRecvTok (Rep := pbSnapshotResponseS) γ (xs ++ [c])) ∨
       (snapshotRespAny out ∗
        ((eofIs e ∗ ⌜e ≠ GoInterface.nil⌝ ∗ downClosed (Rep := pbSnapshotResponseS) γ xs) ∨
          cliStreamErr e E) ∗
        (recvEnd γ noRefine xs e -∗ recvEndWith finish γ noRefine xs e))) -∗ Φ #e) $$ [HΦ]
  · inext
    iintro %e Hl Hres
    iapply HΦ
    try dsimp only
    iframe Hl
    unfold seen
    icases Hres with (⟨%hn, %c, Hc, Hd, Htok⟩ | ⟨Hout, Hwhy, Hextra⟩)
    · ihave ⟨Htok, %hp⟩ := delivery_recv γ accept digest xs c $$ [Htok Hd]
      · iframe Htok Hd
      isplitl [Htok Hc]
      · ileft; iframe %hn
        iexists c
        iframe %hp Hc
        unfold physical
        iexists γ, Md, cd, E
        iframe Hcs Hmore Htok
      ileft; ipureintro; exact hn
    icases Hwhy with (⟨#Heof, %hne, #Hend⟩ | #Herr)
    · isplitl [Hout Hextra]
      · iright; iexists γ
        iframe Hout
        iapply Hextra
        ihave #Hstatus := eof_statusErrOk e $$ [$Hio $Heof]
        unfold recvEnd
        iframe %hne Hstatus Hlb
        ileft; iframe Heof Hend
      iright; ileft; iexact Heof
    · isplitl [Hout Hextra]
      · iright; iexists γ
        iframe Hout
        iapply Hextra
        ihave #He := Herr
        iunfold cliStreamErr at He
        icases He with ⟨%hne, #Hstatus, -⟩
        unfold recvEnd
        iframe Hstatus Hlb
        isplitr
        · ipureintro; exact hne.1
        iright; ileft; iapply cliStreamErr_forget $$ Herr
      iright; iright; iapply cliOpenErr_of_cliStreamErr $$ Herr
  by_cases h : finish = none ∨ xs = []
  · iapply Hrecv $$ %xs %out %(levelTok 0) [Hl Htok Hout]
    · iframe Hl Htok Hout
      ipureintro; rfl
    iintro !> %e ⟨Hl, Hres⟩
    iapply Hk $$ %e Hl
    icases Hres with (⟨%hn, %a, %md, %c, -, -, Hc, Hd, Htok⟩ |
        ⟨#Heof, %hne, -, #Hend, Hout⟩ | ⟨#Herr, Hout⟩)
    · ileft; iframe %hn; iexists c; iframe Hc Hd Htok
    · iright; iframe Hout
      isplitr
      · ileft; iframe Heof %hne Hend
      iintro H; iapply (recvEndWith.basic finish γ xs e h) $$ H
    · iright; iframe Hout
      isplitr
      · iright; iexact Herr
      iintro H; iapply (recvEndWith.basic finish γ xs e h) $$ H
  cases finish with
  | none => exact absurd (Or.inl rfl) h
  | some f =>
    iunfold physicalEnd at Hmore
    iunfold cliRecvEndIs at Hmore
    icases Hmore with ⟨%si', %he, #HrecvEnd⟩
    cases he
    iapply HrecvEnd $$ %xs %out %(levelTok 0) [Hl Htok Hout]
    · iframe Hl Htok Hout
      isplitr
      · ipureintro; exact fun hx => h (Or.inr hx)
      ipureintro; rfl
    iintro !> %e ⟨Hl, Hres⟩
    iapply Hk $$ %e Hl
    icases Hres with (⟨%hn, %a, %md, %c, -, -, Hc, Hd, Htok⟩ |
        ⟨#Heof, %hne, -, #Hend, Hout, #Hfinish⟩ | ⟨#Herr, Hout, #Hne⟩)
    · ileft; iframe %hn; iexists c; iframe Hc Hd Htok
    · iright; iframe Hout
      isplitr
      · ileft; iframe Heof %hne Hend
      iintro H
      simp only [recvEndWith]
      iframe H
      iintro !> - -; iexact Hfinish
    · iright; iframe Hout
      isplitr
      · iright; iexact Herr
      iintro H
      simp only [recvEndWith]
      iframe H
      iintro !> #Heof -
      iunfold srvNotEof at Hne
      ihave %hne := Hne $$ %e Heof
      exact absurd rfl hne

abbrev freshCall (finish : Completion GF) (accept : Data → Nat → Prop) (digest : List w8 → List w8) :=
  retryFresh (GF := GF) req pbSnapshotResponseS ⟨[]⟩ (levelTok 0) (physical finish accept digest [])

def callback (s : Loc) (ci : GoInterfaceOk) (accept : Data → Nat → Prop)
    (digest : List w8 → List w8) (finish : Completion GF := none) : IProp GF :=
  iprop(retryOnceAt s ∗ ∃ f : GoFunc, s.[serverStreamingRetryingStream, go!"streamerCall"] ↦□ f ∗
    □ {{ levelTok 0 }} (App (Val #f) (Val #(GoInterface.ok ci)))
      {{ (st e : GoInterface), RET (PairV #st #e); levelTok 0 ∗
        ((⌜e = GoInterface.nil⌝ ∗ freshCall finish accept digest st) ∨ cliOpenErr e) }})

instance callback_persistent (s : Loc) (ci : GoInterfaceOk) (accept : Data → Nat → Prop)
    (digest : List w8 → List w8) (finish : Completion GF) :
    Persistent (callback (GF := GF) s ci accept digest finish) := by
  unfold callback; infer_instance

theorem once [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (finish : Completion GF) (s l out : Loc) (ci : GoInterfaceOk)
    (accept : Data → Nat → Prop) (digest : List w8 → List w8) (xs : List SnapshotRespC) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      callback s ci accept digest finish ∗ cursorAt finish s l accept digest xs ∗ snapshotRespAny out }}
      (App (Val (s @!! go.GoType.PointerType serverStreamingRetryingStream.ty
        @!! go!"receiveMsgAndIndicateRetry")) (Val #(respMsg out)))
    {{ (again : Bool) (err : GoInterface), RET (PairV #again #err);
      levelTok 0 ∗ retryStep s iprop(callback s ci accept digest finish ∗ toReplay s l out xs)
        (response finish (cursorAt finish s l accept digest) accept digest xs out) again err }} := by
  iintro %Φ ⟨#Hpkg, Hl, #Hcb, Hcur, Hout⟩ HΦ
  ihave #Hcb2 := Hcb
  iunfold callback at Hcb2
  icases Hcb2 with ⟨#Honce, -⟩
  ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  iunfold cursorAt at Hcur
  icases Hcur with ⟨Hreq, Hmu, Hgood, %cs, Hfield, Hp⟩
  ihave ⟨%si, %hcs, Hp⟩ : (∃ si : GoInterfaceOk,
      ⌜cs = GoInterface.ok si⌝ ∗ physical finish accept digest xs cs : IProp GF) $$ [Hp]
  · unfold physical
    icases Hp with ⟨%γ, %Md, %cd, %E, #Hcs, #Hmore, Htok⟩
    ihave #Hs := Hcs
    iunfold cliStreamIs at Hs
    icases Hs with ⟨%si, %he, -⟩
    iexists si
    iframe %he
    iexists γ, Md, cd, E
    iframe Hcs Hmore Htok
  subst cs
  iapply (serverStreamingRetryingStream.receiveMsgAndIndicateRetry.wp_proof s si
    (!xs.isEmpty) (respMsg out)
    iprop(physical finish accept digest xs (GoInterface.ok si) ∗ snapshotRespAny out)
    (seen finish accept digest si xs out)) $$ [Hl Hmu Hfield Hgood Hp Hout]
  · iframe Hpkg Honce Hmu Hfield Hgood Hl Hp Hout
    iapply recv_physical finish $$ Hio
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
      ihave #Hbase := recvEndWith.base finish _ noRefine _ _ $$ Hend
      iunfold recvEnd at Hbase
      icases Hbase with ⟨-, -, #Hlb, -⟩
      iintro !> %e #He
      unfold response
      iright
      iexists γ
      iapply recvEndWith.basic finish γ [] e (Or.inr rfl)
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

omit [HasExt reflectExt] in
/-- Calling the saved streamer and repeating exactly one send and
close gives the same initial cursor, even with a new stream name. -/
theorem replay (finish : Completion GF) (s l out : Loc) (ci : GoInterfaceOk) (accept : Data → Nat → Prop)
    (digest : List w8 → List w8) (xs : List SnapshotRespC) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
       levelTok 0 ∗ (callback s ci accept digest finish ∗ toReplay s l out xs) ∗ retryMu s }}
      (App (Val (s @!! go.GoType.PointerType serverStreamingRetryingStream.ty
        @!! go!"reestablishStreamAndResendBuffer")) (Val #(GoInterface.ok ci)))
    {{ (st err : GoInterface), RET (PairV #st #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ retryMu s ∗
        (retryMu s -∗ s.[serverStreamingRetryingStream, go!"ClientStream"] ↦ st -∗
          callback s ci accept digest finish ∗ cursorAt finish s l accept digest xs ∗ snapshotRespAny out)) ∨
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
    (physical finish accept digest [])) $$ [Hmu Hb Hreq Hl]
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

theorem recv_retry (finish : Completion GF) (s l out c co : Loc) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (xs : List SnapshotRespC) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      s.[serverStreamingRetryingStream, go!"client"] ↦□ c ∗ isClientLogger c ∗
      s.[serverStreamingRetryingStream, go!"callOpts"] ↦□ co ∗ retryOptsAt co ∗
      s.[serverStreamingRetryingStream, go!"ctx"] ↦□ (GoInterface.ok ci) ∗ ctxOk ci cd ∗
      levelTok 0 ∗ callback s ci accept digest finish ∗ cursorAt finish s l accept digest xs ∗ snapshotRespAny out }}
      (App (Val (s @!! go.GoType.PointerType serverStreamingRetryingStream.ty
        @!! go!"RecvMsg")) (Val #(respMsg out)))
    {{ (e : GoInterface), RET #e; levelTok 0 ∗
       response finish (cursorAt finish s l accept digest) accept digest xs out e }} := by
  exact serverStreamingRetryingStream.RecvMsg.wp_proofLoop s c co ci cd (respMsg out)
    iprop(callback s ci accept digest finish ∗ cursorAt finish s l accept digest xs ∗ snapshotRespAny out)
    iprop(callback s ci accept digest finish ∗ toReplay s l out xs)
    (response finish (cursorAt finish s l accept digest) accept digest xs out)
    client.v3.wp_waitRetryBackoff client.v3.Client.wp_GetLogger client.zap.wp_Error
    client.zap.Logger.wp_Error client.zap.Logger.wp_Warn
    (once finish s l out ci accept digest xs) (replay finish s l out ci accept digest xs)

abbrev retryIface (s : Loc) : GoInterfaceOk :=
  ⟨go.GoType.PointerType serverStreamingRetryingStream.ty, #s⟩

abbrev generic (p : Loc) : GoInterfaceOk :=
  ⟨go.GoType.PointerType (google_golang_org.grpc.GenericClientStream.ty
    etcdserverpb.SnapshotRequest.ty etcdserverpb.SnapshotResponse.ty), #p⟩

theorem opened_retry (s l p c co : Loc) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (accept : Data → Nat → Prop) (digest : List w8 → List w8) (finish : Completion GF := none) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      s.[serverStreamingRetryingStream, go!"client"] ↦□ c ∗ isClientLogger c ∗
      s.[serverStreamingRetryingStream, go!"callOpts"] ↦□ co ∗ retryOptsAt co ∗
      s.[serverStreamingRetryingStream, go!"ctx"] ↦□ (GoInterface.ok ci) ∗ ctxOk ci cd ∗
      callback s ci accept digest finish ∗ cursorAt finish s l accept digest [] ∗
      structFieldRef (google_golang_org.grpc.GenericClientStream etcdserverpb.SnapshotRequest
        etcdserverpb.SnapshotResponse) go!"ClientStream" p ↦□ (GoInterface.ok (retryIface s)) ⊢
    opened (GoInterface.ok (generic p)) accept digest noRefine finish := by
  iintro ⟨#Hpkg, #Hc, #Hlg, #Ho, #Hco, #Hctx, #Hcd, #Hcb, Hcur, #Hf⟩
  unfold opened
  iexists generic p, cursorAt finish s l accept digest
  iframe Hcur
  isplitr
  · ipureintro; rfl
  unfold receives
  iintro !> %xs %Φ !> ⟨-, Hl, Hcur⟩ HΦ
  iapply (client.grpc.GenericClientStream.wp_Recv etcdserverpb.SnapshotRequest.ty
    etcdserverpb.SnapshotResponse.ty etcdserverpb.SnapshotRequest etcdserverpb.SnapshotResponse
    p (retryIface s) Φ)
  iframe Hf
  iintro %out Hout
  iapply (recv_retry finish s l out c co ci cd accept digest xs) $$ [Hl Hcur Hout]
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
  · ihave #Hend' := recvEndWith.base finish _ noRefine _ _ $$ Hend
    iunfold recvEnd at Hend'
    icases Hend' with ⟨%hne, -⟩
    simp only [hne, ↓reduceIte]
    iapply HΦ
    iframe Hl
    iright; iexists γ; iexact Hend

end Perennial.EtcdGrove.backend.SnapshotPipe

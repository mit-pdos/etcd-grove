/-
**grpc's streamer and the stream interceptor's contract** (phase7-s3-interceptor, S3.4, 2026-11-26;
`notes/phase7-endstate.md` §1.4, SpecPlan's `streamerOk`). Lean-first (no Rocq counterpart).

`(*ClientConn).NewStream` (grpc-go v1.84 `stream.go`) calls the connection's stream interceptor, if
one was dialed, with grpc's streamer, and the streamer itself otherwise (`ClientConn.NewStream`'s
axiom, interceptor-generic since this branch, like `Invoke`'s). (#94 7753660214, 2026-12-15) grpc's
streamer is the interceptor chain's last, `defaultStreamInterceptor` over `newClientStream`, whose
stream is a `*clientStreamWrapper` (`grpcStreamerOk`'s docstring; `notes/axiom-review/
grpc-streamer-wrapper.md`). This module states:

* `grpcStreamerOk Opts conn addrs Ok str`: what grpc's streamer `str` of the connection `conn` does
  (trusted text, the claim `NewStream`'s axiom makes of the streamer it passes): it opens one client
  stream of a streaming method registered at the addresses `addrs`, delivering the caller's outgoing
  metadata (`grpcAttemptMd`), its errors grpc's own shape (`grpcErrShape`). `Opts` is the call-option
  predicate the streamer accepts (the axiom fixes it at etcd's client's, `streamCallOptsOk`; a
  parameter here so that the client's own modules below `InvRetry` can name the contract);
* `grpcStreamerEndOk` adds an opt-in contract for server streaming. After a first response,
  EOF certifies the complete list of responses under the method's registered `finish` predicate.
* `streamIcOk Opts Ok F si`: a stream interceptor's contract over such a streamer (a definition: no
  trusted text): for a client-streaming descriptor it returns what grpc's streamer would, its attempt
  metadata `F`-related to the caller's (`streamAttemptMd`), its stream's errors anything, and its own
  failures client errors (`cliOpenErr`). etcd's (`Client.streamClientInterceptor`) is proved to meet
  it at `etcdVersionMd`;
* `cliOpenErr`: an error a stream's opening may return (`cliStreamErr` without `streamErr`: etcd's
  interceptor returns `getToken`'s errors and a status error of its own, of which no fact gives the
  error tree `streamErr` states; ledger, 2026-11-26).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcStream

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- A call of the streamer `str` (a `grpc.Streamer`): `str(ctx, desc, cc, method, opts...)`. -/
abbrev streamerCall (str : GoFunc) (ctx desc cc method opts : val) : Expr :=
  App (App (App (App (App (Val #str) (Val ctx)) (Val desc)) (Val cc)) (Val method)) (Val opts)

/-- A call of the stream interceptor `si` (a `grpc.StreamClientInterceptor`):
`si(ctx, desc, cc, method, streamer, opts...)`. -/
abbrev streamIcCall (si : GoFunc) (ctx desc cc method : val) (str : GoFunc) (opts : val) : Expr :=
  App (App (App (App (App (App (Val #si) (Val ctx)) (Val desc)) (Val cc)) (Val method)) (Val #str))
    (Val opts)

/-- **An error a stream's opening returns** (persistent): a non-nil client error (`clientErr`)
grpc's `status` accepts (`statusErrOk`), no caller's `errors.New` value (`errCellOk`). A stream
error (`cliStreamErr`) without the error tree (`streamErr`). -/
def cliOpenErr (err : GoInterface) : IProp GF :=
  iprop(⌜err ≠ GoInterface.nil ∧ clientErr err⌝ ∗ go_etcd_io.etcd.cache.v3.statusErrOk err ∗
    go_etcd_io.etcd.cache.v3.errCellOk err)

instance cliOpenErr_persistent (err : GoInterface) : Persistent (cliOpenErr (GF := GF) err) := by
  unfold cliOpenErr; infer_instance

theorem cliOpenErr_of_cliStreamErr (err : GoInterface) (E : GoInterface → IProp GF) :
    cliStreamErr (GF := GF) err E ⊢ cliOpenErr err := by
  unfold cliStreamErr cliOpenErr
  iintro ⟨%h, #Hs, #Hc, -⟩
  iframe Hs Hc
  ipureintro; exact h

/-- An opening error may close a client watch (`closeErrOk`), as a stream error. -/
theorem cliOpenErr_closeErrOk (err : GoInterface) : cliOpenErr (GF := GF) err ⊢ closeErrOk err := by
  unfold cliOpenErr
  iintro ⟨%h, #Hs, #Hc⟩
  ihave %hp := errPtrOk_of_cell err $$ Hc
  iapply (closeErrOk_intro err ⟨fun _ => h.2, hp⟩) $$ Hs

theorem cliStreamErr_mono (err : GoInterface) (E E' : GoInterface → IProp GF) :
    (□ ∀ e, E e -∗ E' e) ⊢ cliStreamErr (GF := GF) err E -∗ cliStreamErr err E' := by
  unfold cliStreamErr
  iintro #HE ⟨%h, #Hs, #Hc, #Ht, #He⟩
  iframe Hs Hc Ht
  isplitr
  · ipureintro; exact h
  imodintro
  iapply HE $$ He

/-- **A client end, weakened**: its dispatch family and its errors' refinement. -/
theorem cliStreamIs_mono (cs : GoInterface) (γ : StreamNames) (Req Rep : StreamMsg GF)
    (Up : Nat → Req.M → IProp GF) (Md Md' : GoString → GrpcMd → IProp GF)
    (Dn : GoString → GrpcMd → Nat → Rep.M → IProp GF)
    (cd : context.ContextDesc (IProp GF)) (Ok : IProp GF → Prop) (E E' : GoInterface → IProp GF) :
    (□ ∀ a md, Md a md -∗ Md' a md) ⊢ (□ ∀ e, E e -∗ E' e) -∗
      cliStreamIs cs γ Req Rep Up Md Dn cd Ok E -∗ cliStreamIs cs γ Req Rep Up Md' Dn cd Ok E' := by
  iintro #HM #HE Hcs
  unfold cliStreamIs
  icases Hcs with ⟨%ci, %Hci, #Hs, #Hr, #Hc, #Hx⟩
  iexists ci
  isplitr
  · ipureintro; exact Hci
  isplitr
  · iintro !> %L %l %m %R %Φ !> Hpre HΦ
    iapply Hs $$ Hpre
    inext
    iintro %err ⟨HR, Hsend, Hres⟩
    iapply HΦ
    iframe HR Hsend
    icases Hres with (Hok | ⟨#Herr, Ht⟩)
    · ileft; iexact Hok
    · iright
      iframe Ht
      iapply cliStreamErr_mono err E E' $$ HE Herr
  isplitr
  · iintro !> %L %out %R %Φ !> Hpre HΦ
    iapply Hr $$ Hpre
    inext
    iintro %err ⟨HR, Hres⟩
    iapply HΦ
    iframe HR
    icases Hres with (⟨%Hn, %a, %md, %m, Hmd, Hrest⟩ | Heof | ⟨#Herr, Ht⟩)
    · ileft
      isplitr
      · ipureintro; exact Hn
      iexists a, md, m
      iframe Hrest
      iapply HM $$ Hmd
    · iright; ileft; iexact Heof
    · iright; iright
      iframe Ht
      iapply cliStreamErr_mono err E E' $$ HE Herr
  isplitr
  · iintro !> %L %R %Φ !> Hpre HΦ
    iapply Hc $$ Hpre
    inext
    iintro %err ⟨HR, Hup, Hres⟩
    iapply HΦ
    iframe HR Hup
    icases Hres with (Hn | #Herr)
    · ileft; iexact Hn
    · iright
      iapply cliStreamErr_mono err E E' $$ HE Herr
  iexact Hx

/-- **The dynamic type of the context grpc's client stream's `Context()` returns** (pure; #94 pinS,
2026-12-16): a `*context.valueCtx`, `*context.cancelCtx` or `*context.timerCtx`. The streamer's stream is a
`*clientStreamWrapper` whose `Context` is promoted from its embedded `ClientStream`, a `*clientStream`
(grpc-go v1.84.0 `stream.go:231-237`; the model's `models/grpc/stream.go`, same lines), whose `Context()`
returns the committed attempt's transport stream's context if it has one, else `cs.ctx` (v1.84.0
`stream.go:920-928`; model `stream.go:649-657`):
* the transport stream's context is `peer.NewContext(ctx, …)` = `context.WithValue` (v1.84.0
  `internal/transport/http2_client.go:779,509`, `peer/peer.go:75-76`; model `model_transport.go:241,250,782-784`,
  `models/grpc/peer/peer.go:75-76`), never reassigned on the client side: a `*valueCtx` (go1.27.3
  `context/context.go:738`);
* `cs.ctx` is `context.WithCancel(ctx)` (a `*cancelCtx`, `context.go:241-243,274-281`) or, with a method
  config timeout, `context.WithTimeout(ctx, …)` (a `*timerCtx`, or `WithCancel`'s `*cancelCtx` when the
  parent's deadline is earlier: `WithDeadlineCause`) (v1.84.0 `stream.go:398-` `newClientStreamWithParams`;
  the model's `stream.go:337-342`, whose method config is empty: `WithCancel` only); never reassigned.

It holds because the client stream has no config-selector interceptor: in grpc-go v1.84.0
(`stream.go:378-391`) an xDS `rpcConfig.Interceptor` supplies its own `ClientStream`, whose `Context()` may be
of any type. The model (`models.lab` grpc) has no `SelectConfig`, so the claim is true of the code verified
(`models/README.md`, "No config selector"); if the model gains config selectors, the exclusion must become a
premise, as `srvOptsIs` is on the server side (coordinator-E #94 7761264727). -/
def cliStreamCtxTy [GooseExts] [GoGlobalContext] (cx : GoInterfaceOk) : Prop :=
  cx.ty = go.GoType.PointerType _root_.Perennial.context.valueCtx.ty ∨
    cx.ty = go.GoType.PointerType _root_.Perennial.context.cancelCtx.ty ∨
    cx.ty = go.GoType.PointerType _root_.Perennial.context.timerCtx.ty

/-- **grpc's streamer `str` of the connection `conn`** (persistent; trusted text, what
`ClientConn.NewStream`'s axiom claims of the streamer it passes the connection's stream interceptor,
or calls itself: the chain's last, `defaultStreamInterceptor` over `newClientStream`, below;
phase7-s3-interceptor, 2026-11-26): called with a
context (`ctxOk`, outgoing metadata `om`), a client- or server-streaming descriptor, a streaming
method registered at every address of `addrs` with one client content `Up` and a stream
specification per address (`isGrpcStreamsMd`), and call options it accepts (`Opts`), lent the
caller's resource `R` of the connection's family (`Ok R`, for the per-RPC credentials), it returns `R`
and a client stream (`cliStreamIs`, both tokens at `[]`) whose responses carry the dispatch `(a, md)`
(`a ∈ addrs`, `md` an attempt's metadata for `om`: `grpcAttemptMd`), its errors grpc's own shape
(`grpcErrShape`), with the stream specification `Spec a md γ (Dn a md)` at every address of `addrs`
and every metadata `md`; or a `nil` stream and a stream error of grpc's shape (`cliStreamErr`).
True of grpc-go v1.84 on the connections `grpcConn` describes (`ClientConn.NewStream`'s docstring has
the evidence, as the axiom's text before this branch, which stated this of `NewStream` at no stream
interceptor): every attempt takes one transport and runs one handler, a transparent retry happens
only of an unprocessed first attempt and may re-pick the address and call the per-RPC credentials
again, so the dispatch is known only from the responses. The stream specification holds at every
metadata, not only at the attempts': the content `Dn a md` is the address's table's for the
dispatch (`grpcStreamSvcAt`'s `dn₀ md γ`), which meets its specification at every `md`
(`grpcStreamSvcAt`'s `□ ∀ md γ, spec₀ md γ (dn₀ md γ)`); until this branch the axiom stated it only
at the attempts' metadata, which a stream interceptor whose metadata is known up to a relation
(etcd's `withVersion`: some API version) cannot carry over to the caller's.

**The stream is a `*clientStreamWrapper`** (#94 7753660214, 2026-12-15; until then the text said the
streamer was `newClientStream`, and the stream's type was not fixed). `NewClient` always chains the
stream interceptors (grpc-go v1.84.0 `clientconn.go:223`), and the chain always ends with
`defaultStreamInterceptor` (`clientconn.go:549-567`): with no interceptor dialed, `NewStream` calls
`defaultStreamInterceptor` with `newClientStream`; with one, `si`, it calls `si` with the streamer
`getChainStreamer(…, 0, newClientStream)`, which calls `defaultStreamInterceptor` over
`newClientStream`. That interceptor returns `&clientStreamWrapper{ClientStream: cs, desc: desc}` on
every success (`stream.go:225-237`). The model is the same (`models/grpc/clientconn.go:358-376`, called
at `:161`; `models/grpc/stream.go:151-237`, v1.84.0's text), so the stream is stated as that value: the
four methods `cliStreamIs` calls are the model's translated `(*clientStreamWrapper)` methods
(`clientStreamWrapper.TypeAssumptions`, in `grpc.Assumptions`), `Context` promoted from the embedded
`*clientStream` (`newClientStream`'s, `stream.go:465`). Why `cliStreamIs` holds of the wrapper
(`stream.go:151-223`), per descriptor kind, the inner stream being `clientStream` (`stream.go:1053-1181`,
`:1262-1300`):
* client-streaming (`desc.ClientStreams`): `SendMsg` is the inner's;
* not client-streaming (a server-streaming RPC): an inner `io.EOF` is returned as `nil` (the inner's
  failed send leaves the token at the old or the new list, the transport's choice: here the new one,
  the stream being dead, its server seeing an error), and an inner success is followed by the wrapper's
  `CloseSend`, which closes the up queue after `L ++ [m]` (`upClosed γ (L ++ [m])`); the client keeps
  its token at `L ++ [m]`, from which a further `SendMsg` fails without delivering (the inner set
  `sentLast` at the first: `SendMsg called after CloseSend`, the token at the old list) and a `CloseSend`
  returns `nil` (`closeSendCalled`; the inner's repeated `CloseSend` is `nil` too) with `upClosed` at the
  token's list;
* server-streaming (`desc.ServerStreams`): `RecvMsg` is the inner's;
* not server-streaming (a client-streaming RPC): `RecvMsg` receives twice; after a first response, an
  `io.EOF` second receive decodes nothing (`out` keeps the first) and returns `nil`, the first's arm; a
  second response, or an error, returns an error with one or two responses consumed (grpc's server does not
  stop a handler from sending two responses on such a method), and `cliStreamIs`'s error arm gives no
  receiver's token back;
* `CloseSend` calls the inner's once (`closeSendCalled.Swap`); a second call is reachable only after the
  wrapper's own (above), the caller's token having been consumed by its own call. -/
def grpcStreamerOk (Opts : List GoInterface → IProp GF) (conn : Loc) (addrs : List GoString)
    (Ok : IProp GF → Prop) (str : GoFunc) : IProp GF :=
  iprop(□ ∀ (method : GoString) (Req Rep : StreamMsgT GF)
      (_ : streamReqModelOf GF Req.ty = some Req) (_ : streamRepModelOf GF Rep.ty = some Rep)
      (Up : Nat → Req.M → IProp GF) (Spec : GoString → GrpcMd → StreamSpec Rep.toStreamMsg)
      (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (om : GrpcMd) (desc : Loc)
      (opts : GoSlice) (vs : List GoInterface) (R : IProp GF),
    {{ ⌜Ok R⌝ ∗ R ∗ isGrpcStreamsMd addrs method (fun _ => Up) Spec ∗ ctxOk ctx cd ∗
        metadata.outMD ctx om ∗
        (∃ sd : google_golang_org.grpc.StreamDesc, desc ↦□ sd ∗
          ⌜sd.ClientStreams' = true ∨ sd.ServerStreams' = true⌝) ∗
        opts ↦*□ vs ∗ Opts vs }}
      (streamerCall str #(GoInterface.ok ctx) #desc #conn #method #opts)
    {{ (cs err : GoInterface), RET (PairV #cs #err); R ∗
        ((⌜err = GoInterface.nil⌝ ∗ ∃ (l : Loc) (γ : StreamNames)
            (Dn : GoString → GrpcMd → Nat → Rep.M → IProp GF) (cd' : context.ContextDesc (IProp GF)),
          ⌜cs = interface.mkOk (go.GoType.PointerType google_golang_org.grpc.clientStreamWrapper.ty) #l⌝ ∗
          cliStreamIs (interface.mkOk (go.GoType.PointerType google_golang_org.grpc.clientStreamWrapper.ty) #l)
            γ Req.toStreamMsg Rep.toStreamMsg Up
            (fun a md => iprop(⌜a ∈ addrs⌝ ∗ grpcAttemptMd conn om md)) Dn cd' Ok grpcErrShape
            cliStreamCtxTy ∗
          cliSendTok (Req := Req.toStreamMsg) γ [] ∗ cliRecvTok (Rep := Rep.toStreamMsg) γ [] ∗
          □ (∀ a md, ⌜a ∈ addrs⌝ -∗ Spec a md γ (Dn a md))) ∨
        (⌜cs = GoInterface.nil⌝ ∗ cliStreamErr err grpcErrShape)) }})

instance grpcStreamerOk_persistent (Opts : List GoInterface → IProp GF) (conn : Loc)
    (addrs : List GoString) (Ok : IProp GF → Prop) (str : GoFunc) :
    Persistent (grpcStreamerOk Opts conn addrs Ok str) := by
  unfold grpcStreamerOk; infer_instance

/-- Every possible dispatch of this method has the same completion predicate. The
per-message specification can still depend on the address and attempt metadata. -/
def isGrpcStreamsEndMd (Req Rep : StreamMsg GF) (addrs : List GoString) (name : GoString)
    (Up : Nat → Req.M → IProp GF) (Spec : GoString → GrpcMd → StreamSpec Rep)
    (finish : StreamNames → List Rep.M → IProp GF) : IProp GF :=
  iprop(□ ∀ a : GoString, ⌜a ∈ addrs⌝ -∗
    ∃ (_ : HasExt Net.netExt) (π : Net.NetProtoGS) (σ : Net.NetSlotGS),
      grpcStreamEndSvcAt (Gg := hG.goose_globalGS) (π := π) (σ := σ)
        a name Req.wire Rep.wire Up (Spec a) finish)

instance isGrpcStreamsEndMd_persistent (Req Rep : StreamMsg GF) (addrs : List GoString) (name : GoString)
    (Up : Nat → Req.M → IProp GF) (Spec : GoString → GrpcMd → StreamSpec Rep)
    (finish : StreamNames → List Rep.M → IProp GF) :
    Persistent (isGrpcStreamsEndMd Req Rep addrs name Up Spec finish) := by
  unfold isGrpcStreamsEndMd; infer_instance

/-- The additional receive rule applies after a successful receive. The ordinary
`cliStreamIs` rule handles the first receive, including a failed replay that reports
bare EOF (grpc/grpc-go#9443). Here `srvNotEof` expresses inequality with every value
of `io.EOF`, so an EOF comparison rules out the last arm. -/
def cliRecvEndIs (cs : GoInterface) (γ : StreamNames) (Rep : StreamMsg GF)
    (Md : GoString → GrpcMd → IProp GF) (Dn : GoString → GrpcMd → Nat → Rep.M → IProp GF)
    (Ok : IProp GF → Prop) (E : GoInterface → IProp GF)
    (finish : StreamNames → List Rep.M → IProp GF) : IProp GF :=
  iprop(∃ ci : GoInterfaceOk, ⌜cs = GoInterface.ok ci⌝ ∗
    □ (∀ (L : List Rep.M) (out : Loc) (R : IProp GF),
      {{ ⌜L ≠ []⌝ ∗ ⌜Ok R⌝ ∗ R ∗ cliRecvTok (Rep := Rep) γ L ∗ Rep.own out }}
        (App (Val #(methods ci.ty go!"RecvMsg" ci.v)) (Val #(msgAny Rep.ty out)))
      {{ (err : GoInterface), RET #err; R ∗
          ((⌜err = GoInterface.nil⌝ ∗ ∃ (a : GoString) (md : GrpcMd) (m : Rep.M), Md a md ∗
            streamDispIs γ a md ∗ Rep.recv out m ∗ Dn a md L.length m ∗
            cliRecvTok (Rep := Rep) γ (L ++ [m])) ∨
          (eofIs err ∗ ⌜err ≠ GoInterface.nil⌝ ∗ cliRecvTok (Rep := Rep) γ L ∗
            downClosed (Rep := Rep) γ L ∗ Rep.own out ∗ □ finish γ L) ∨
          (cliStreamErr err E ∗ Rep.own out ∗ srvNotEof err)) }}))

instance cliRecvEndIs_persistent (cs : GoInterface) (γ : StreamNames) (Rep : StreamMsg GF)
    (Md : GoString → GrpcMd → IProp GF) (Dn : GoString → GrpcMd → Nat → Rep.M → IProp GF)
    (Ok : IProp GF → Prop) (E : GoInterface → IProp GF)
    (finish : StreamNames → List Rep.M → IProp GF) :
    Persistent (cliRecvEndIs cs γ Rep Md Dn Ok E finish) := by
  unfold cliRecvEndIs; infer_instance

/-- **Completion of a server-streaming RPC** (#102, trusted CSL spec). The wrapper
passes each receive through (`models/grpc/stream.go:206-213`). A successful receive
commits the attempt (`:827-836`), so the next receive goes straight to that attempt
(`:659-669`). Its `recvMsg` translates EOF with a failing status to the status error
(`:925-936`). The client transport queues EOF at the trailers
(`models/grpc/model_transport.go:637`). With OK status the registered synchronous
run supplies `finish` for the list sent before the trailers, exactly the list received.
The client and server share the stream names and the same per-response content. -/
def grpcStreamerEndOk (Opts : List GoInterface → IProp GF) (conn : Loc) (addrs : List GoString)
    (Ok : IProp GF → Prop) (str : GoFunc) : IProp GF :=
  iprop(□ ∀ (method : GoString) (Req Rep : StreamMsgT GF)
      (_ : streamReqModelOf GF Req.ty = some Req) (_ : streamRepModelOf GF Rep.ty = some Rep)
      (Up : Nat → Req.M → IProp GF) (Spec : GoString → GrpcMd → StreamSpec Rep.toStreamMsg)
      (finish : StreamNames → List Rep.M → IProp GF)
      (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (om : GrpcMd) (desc : Loc)
      (opts : GoSlice) (vs : List GoInterface) (R : IProp GF),
    {{ ⌜Ok R⌝ ∗ R ∗ isGrpcStreamsEndMd Req.toStreamMsg Rep.toStreamMsg addrs method Up Spec finish ∗
        ctxOk ctx cd ∗
        metadata.outMD ctx om ∗
        (∃ sd : google_golang_org.grpc.StreamDesc, desc ↦□ sd ∗
          ⌜sd.ClientStreams' = false ∧ sd.ServerStreams' = true⌝) ∗
        opts ↦*□ vs ∗ Opts vs }}
      (streamerCall str #(GoInterface.ok ctx) #desc #conn #method #opts)
    {{ (cs err : GoInterface), RET (PairV #cs #err); R ∗
        ((⌜err = GoInterface.nil⌝ ∗ ∃ (l : Loc) (γ : StreamNames)
            (Dn : GoString → GrpcMd → Nat → Rep.M → IProp GF) (cd' : context.ContextDesc (IProp GF)),
          ⌜cs = interface.mkOk (go.GoType.PointerType google_golang_org.grpc.clientStreamWrapper.ty) #l⌝ ∗
          cliStreamIs (interface.mkOk (go.GoType.PointerType google_golang_org.grpc.clientStreamWrapper.ty) #l)
            γ Req.toStreamMsg Rep.toStreamMsg Up
            (fun a md => iprop(⌜a ∈ addrs⌝ ∗ grpcAttemptMd conn om md)) Dn cd' Ok grpcErrShape
            cliStreamCtxTy ∗
          cliRecvEndIs (interface.mkOk (go.GoType.PointerType google_golang_org.grpc.clientStreamWrapper.ty) #l)
            γ Rep.toStreamMsg (fun a md => iprop(⌜a ∈ addrs⌝ ∗ grpcAttemptMd conn om md))
            Dn Ok grpcErrShape finish ∗
          cliSendTok (Req := Req.toStreamMsg) γ [] ∗ cliRecvTok (Rep := Rep.toStreamMsg) γ [] ∗
          □ (∀ a md, ⌜a ∈ addrs⌝ -∗ Spec a md γ (Dn a md))) ∨
        (⌜cs = GoInterface.nil⌝ ∗ cliStreamErr err grpcErrShape)) }})

instance grpcStreamerEndOk_persistent (Opts : List GoInterface → IProp GF) (conn : Loc)
    (addrs : List GoString) (Ok : IProp GF → Prop) (str : GoFunc) :
    Persistent (grpcStreamerEndOk Opts conn addrs Ok str) := by
  unfold grpcStreamerEndOk; infer_instance

/-- **The stream interceptor `si`'s contract, at the metadata relation `F`** (persistent; a
definition, phase7-s3-interceptor, 2026-11-26): called on a connection `conn` to `addrs` with grpc's
streamer of it (`grpcStreamerOk`), a context (`ctxOk`, outgoing metadata `om`), a client-streaming
descriptor, a streaming method registered at `addrs`, call options `Opts` accepts, and the caller's
resource `R` (`Ok R`), it returns `R` and a client stream whose responses carry a dispatch `(a, md)`
of an attempt for some outgoing metadata `F`-related to `om` (`streamAttemptMd conn F om md`), its
errors anything, with the stream specification at every address and metadata; or a `nil` stream and
an opening error (`cliOpenErr`). What `etcdNewStream` derives `NewStream`'s etcd form from;
`Client.streamClientInterceptor` returns an interceptor meeting it at `etcdVersionMd`. (#101 item 7,
2026-12-21; I-N) `Srv` says at which call options the interceptor also takes a server-streaming
descriptor (`ServerStreams`); by default at none (client-streaming descriptors only, as before). -/
def streamIcOk (Opts : List GoInterface → IProp GF) (Ok : IProp GF → Prop)
    (F : GrpcMd → GrpcMd → Prop) (si : GoFunc)
    (Srv : List GoInterface → Prop := fun _ => False) : IProp GF :=
  iprop(□ ∀ (conn : Loc) (addrs : List GoString) (method : GoString) (Req Rep : StreamMsgT GF)
      (_ : streamReqModelOf GF Req.ty = some Req) (_ : streamRepModelOf GF Rep.ty = some Rep)
      (Up : Nat → Req.M → IProp GF) (Spec : GoString → GrpcMd → StreamSpec Rep.toStreamMsg)
      (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (om : GrpcMd) (desc : Loc)
      (opts : GoSlice) (vs : List GoInterface) (R : IProp GF) (str : GoFunc),
    {{ grpcStreamerOk Opts conn addrs Ok str ∗ ⌜Ok R⌝ ∗ R ∗
        isGrpcStreamsMd addrs method (fun _ => Up) Spec ∗ ctxOk ctx cd ∗ metadata.outMD ctx om ∗
        (∃ sd : google_golang_org.grpc.StreamDesc, desc ↦□ sd ∗
          ⌜sd.ClientStreams' = true ∨ (sd.ServerStreams' = true ∧ Srv vs)⌝) ∗
        opts ↦*□ vs ∗ Opts vs }}
      (streamIcCall si #(GoInterface.ok ctx) #desc #conn #method str #opts)
    {{ (cs err : GoInterface), RET (PairV #cs #err); R ∗
        ((⌜err = GoInterface.nil⌝ ∗ ∃ (γ : StreamNames)
            (Dn : GoString → GrpcMd → Nat → Rep.M → IProp GF) (cd' : context.ContextDesc (IProp GF)),
          cliStreamIs cs γ Req.toStreamMsg Rep.toStreamMsg Up
            (fun a md => iprop(⌜a ∈ addrs⌝ ∗ streamAttemptMd conn F om md)) Dn cd' Ok ∗
          cliSendTok (Req := Req.toStreamMsg) γ [] ∗ cliRecvTok (Rep := Rep.toStreamMsg) γ [] ∗
          □ (∀ a md, ⌜a ∈ addrs⌝ -∗ Spec a md γ (Dn a md))) ∨
        (⌜cs = GoInterface.nil⌝ ∗ cliOpenErr err)) }})

instance streamIcOk_persistent (Opts : List GoInterface → IProp GF) (Ok : IProp GF → Prop)
    (F : GrpcMd → GrpcMd → Prop) (si : GoFunc) (Srv : List GoInterface → Prop) :
    Persistent (streamIcOk Opts Ok F si Srv) := by
  unfold streamIcOk; infer_instance

end defs

end EtcdGrove
end Perennial

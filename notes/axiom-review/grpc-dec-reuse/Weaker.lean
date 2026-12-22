/- Each definition changed by d4-deccx-fix against its text at `lean` `14234ac57ad` (the `…Old` copies): the
contracts are implied by the old ones, `srvOptsSameBut` and `srvOptsIs` imply them. Kept as text: no `lean_lib`
builds it. To check it: put it at `Proof/google_golang_org/grpc/DeccxWeaker.lean` and build that module. -/
module

public import Proof.google_golang_org.grpc.InvGrpcStream
public import Proof.google_golang_org.grpc.InvGrpcServer

@[expose] public section
set_option linter.all false
noncomputable section
namespace Perennial
namespace EtcdGrove
open Iris Iris.BI Iris.ProofMode

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ctx_sem : _root_.Perennial.context.Assumptions]

def grpcDecOkOld (dec : GoFunc) (Req : ProtoMsg GF) (m : Req.M) : IProp GF :=
  iprop(∀ l : Loc, {{ Req.blank l }}
      (App (Val #dec) (Val #(interface.mkOk (go.GoType.PointerType Req.ty) #l : GoInterface)))
    {{ (err : GoInterface), RET #err;
        (⌜err = GoInterface.nil⌝ ∗ Req.recv l m ∗ Req.recvOwn l m) ∨
          (⌜srvStreamErrTy err⌝ ∗ notHandlerErr err ∗
            go_etcd_io.etcd.cache.v3.statusErrOk err ∗
            go_etcd_io.etcd.cache.v3.notDescIn go_etcd_io.etcd.cache.v3.refusalDescs err) }})

def srvRawStreamIsOld (st : GoInterface) (γ : StreamNames) (Req Rep : StreamMsg GF)
    (Up : Nat → Req.M → IProp GF) (Dn : Nat → Rep.M → IProp GF) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) : IProp GF :=
  iprop(∃ si : GoInterfaceOk, ⌜st = GoInterface.ok si⌝ ∗ ⌜rawStreamKey si⌝ ∗
    □ (∀ (L : List Req.M) (out : Loc),
      {{ srvRecvTok (Req := Req) γ L ∗ Req.own out }}
        (App (Val #(methods si.ty go!"RecvMsg" si.v)) (Val #(msgAny Req.ty out)))
      {{ (err : GoInterface), RET #err;
          (⌜err = GoInterface.nil⌝ ∗ ∃ m : Req.M, Req.recv out m ∗ Up L.length m ∗
            srvRecvTok (Req := Req) γ (L ++ [m])) ∨
          (eofIs err ∗ ⌜err ≠ GoInterface.nil⌝ ∗ srvRecvTok (Req := Req) γ L ∗
            upClosed (Req := Req) γ L ∗ Req.own out) ∨
          (⌜srvStreamErrTy err⌝ ∗ ⌜err ≠ GoInterface.nil⌝ ∗ streamErr err ∗
            go_etcd_io.etcd.cache.v3.statusErrOk err ∗
            srvRecvTok (Req := Req) γ L ∗ Req.own out ∗ srvNotEof err) }}) ∗
    □ (∀ (L : List Rep.M) (l : Loc) (m : Rep.M),
      {{ srvSendTok (Rep := Rep) γ L ∗ Rep.send l m ∗ Dn L.length m }}
        (App (Val #(methods si.ty go!"SendMsg" si.v)) (Val #(msgAny Rep.ty l)))
      {{ (err : GoInterface), RET #err; Rep.send l m ∗
          ((⌜err = GoInterface.nil⌝ ∗ srvSendTok (Rep := Rep) γ (L ++ [m])) ∨
          (⌜srvSendErrTy err⌝ ∗ ⌜err ≠ GoInterface.nil⌝ ∗ streamErr err ∗
            go_etcd_io.etcd.cache.v3.statusErrOk err ∗
            ∃ L' : List Rep.M, ⌜L' = L ∨ L' = L ++ [m]⌝ ∗ srvSendTok (Rep := Rep) γ L')) }}) ∗
    □ ({{ True }} (App (Val #(methods si.ty go!"Context" si.v)) (Val #()))
      {{ RET #(GoInterface.ok ci); True }}) ∗
    context.isContext ci cd ∗ grpcRunCtx ci ∗ context.libCtxOkC ci ∗ trace.spanCtxOkC ci ∗
    http.netCtxOkC ci ∗ _root_.Perennial.context.ctxValue ci traceutil.traceKeyVal (· = GoInterface.nil))

def srvRawStreamIsWOld (st : GoInterface) (γ : StreamNames) (Req Rep : StreamMsg GF)
    (Up : Nat → Req.M → IProp GF) (Dn : Nat → Rep.M → IProp GF) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) : IProp GF :=
  iprop(∃ si : GoInterfaceOk, ⌜st = GoInterface.ok si⌝ ∗
    □ (∀ (L : List Req.M) (out : Loc),
      {{ srvRecvTok (Req := Req) γ L ∗ Req.own out }}
        (App (Val #(methods si.ty go!"RecvMsg" si.v)) (Val #(msgAny Req.ty out)))
      {{ (err : GoInterface), RET #err;
          (⌜err = GoInterface.nil⌝ ∗ ∃ m : Req.M, Req.recv out m ∗ Up L.length m ∗
            srvRecvTok (Req := Req) γ (L ++ [m])) ∨
          (eofIs err ∗ ⌜err ≠ GoInterface.nil⌝ ∗ srvRecvTok (Req := Req) γ L ∗
            upClosed (Req := Req) γ L ∗ Req.own out) ∨
          (⌜err ≠ GoInterface.nil⌝ ∗ streamErr err ∗ go_etcd_io.etcd.cache.v3.statusErrOk err ∗
            srvRecvTok (Req := Req) γ L ∗ Req.own out ∗ srvNotEof err) }}) ∗
    □ (∀ (L : List Rep.M) (l : Loc) (m : Rep.M),
      {{ srvSendTok (Rep := Rep) γ L ∗ Rep.send l m ∗ Dn L.length m }}
        (App (Val #(methods si.ty go!"SendMsg" si.v)) (Val #(msgAny Rep.ty l)))
      {{ (err : GoInterface), RET #err; Rep.send l m ∗
          ((⌜err = GoInterface.nil⌝ ∗ srvSendTok (Rep := Rep) γ (L ++ [m])) ∨
          (⌜srvSendErrTy err⌝ ∗ ⌜err ≠ GoInterface.nil⌝ ∗ streamErr err ∗
            go_etcd_io.etcd.cache.v3.statusErrOk err ∗
            ∃ L' : List Rep.M, ⌜L' = L ∨ L' = L ++ [m]⌝ ∗ srvSendTok (Rep := Rep) γ L')) }}) ∗
    □ ({{ True }} (App (Val #(methods si.ty go!"Context" si.v)) (Val #()))
      {{ RET #(GoInterface.ok ci); True }}) ∗
    srvCtxWeak ci cd ∗ context.libCtxOk ci ∗ trace.spanCtxOk ci ∗ http.netCtxOkC ci ∗
    v3rpc.ctxCauseOk ci ∗ traceutil.ctxTraceIs ci none)

def srvStreamIsOld (st : GoInterface) (γ : StreamNames) (Req Rep : StreamMsg GF)
    (Up : Nat → Req.M → IProp GF) (Dn : Nat → Rep.M → IProp GF) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) : IProp GF :=
  iprop(∃ si : GoInterfaceOk, ⌜st = GoInterface.ok si⌝ ∗
    □ (∀ L : List Req.M,
      {{ srvRecvTok (Req := Req) γ L }}
        (App (Val #(methods si.ty go!"Recv" si.v)) (Val #()))
      {{ (req : Loc) (err : GoInterface), RET (PairV #req #err);
          (⌜err = GoInterface.nil⌝ ∗ ∃ m : Req.M, Req.recv req m ∗ Up L.length m ∗
            srvRecvTok (Req := Req) γ (L ++ [m])) ∨
          (eofIs err ∗ ⌜err ≠ GoInterface.nil⌝ ∗ srvRecvTok (Req := Req) γ L ∗
            upClosed (Req := Req) γ L) ∨
          (⌜err ≠ GoInterface.nil⌝ ∗ streamErr err ∗ go_etcd_io.etcd.cache.v3.statusErrOk err ∗
            srvRecvTok (Req := Req) γ L ∗ srvNotEof err) }}) ∗
    □ (∀ (L : List Rep.M) (l : Loc) (m : Rep.M),
      {{ srvSendTok (Rep := Rep) γ L ∗ Rep.send l m ∗ Dn L.length m }}
        (App (Val #(methods si.ty go!"Send" si.v)) (Val #l))
      {{ (err : GoInterface), RET #err;
          (⌜err = GoInterface.nil⌝ ∗ srvSendTok (Rep := Rep) γ (L ++ [m])) ∨
          (⌜srvSendErrTy err⌝ ∗ ⌜err ≠ GoInterface.nil⌝ ∗ streamErr err ∗
            go_etcd_io.etcd.cache.v3.statusErrOk err ∗
            ∃ L' : List Rep.M, ⌜L' = L ∨ L' = L ++ [m]⌝ ∗ srvSendTok (Rep := Rep) γ L') }}) ∗
    □ ({{ True }} (App (Val #(methods si.ty go!"Context" si.v)) (Val #()))
      {{ RET #(GoInterface.ok ci); True }}) ∗
    srvCtxWeak ci cd ∗ context.libCtxOk ci ∗ trace.spanCtxOk ci ∗ http.netCtxOkC ci ∗
    v3rpc.ctxCauseOk ci ∗ traceutil.ctxTraceIs ci none)

def cliStreamIsOld (cs : GoInterface) (γ : StreamNames) (Req Rep : StreamMsg GF)
    (Up : Nat → Req.M → IProp GF) (Md : GoString → GrpcMd → IProp GF)
    (Dn : GoString → GrpcMd → Nat → Rep.M → IProp GF)
    (cd : context.ContextDesc (IProp GF)) (Ok : IProp GF → Prop)
    (E : GoInterface → IProp GF := fun _ => iprop(True))
    (Cx : GoInterfaceOk → Prop := fun _ => True) : IProp GF :=
  iprop(∃ ci : GoInterfaceOk, ⌜cs = GoInterface.ok ci⌝ ∗
    □ (∀ (L : List Req.M) (l : Loc) (m : Req.M) (R : IProp GF),
      {{ ⌜Ok R⌝ ∗ R ∗ cliSendTok (Req := Req) γ L ∗ Req.send l m ∗ Up L.length m ∗
          ⌜Req.wireLen m < grpcMsgMax⌝ }}
        (App (Val #(methods ci.ty go!"SendMsg" ci.v)) (Val #(msgAny Req.ty l)))
      {{ (err : GoInterface), RET #err; R ∗ Req.send l m ∗
          ((⌜err = GoInterface.nil⌝ ∗ cliSendTok (Req := Req) γ (L ++ [m])) ∨
          (cliStreamErr err E ∗ ∃ L' : List Req.M,
            ⌜L' = L ∨ L' = L ++ [m]⌝ ∗ cliSendTok (Req := Req) γ L')) }}) ∗
    □ (∀ (L : List Rep.M) (out : Loc) (R : IProp GF),
      {{ ⌜Ok R⌝ ∗ R ∗ cliRecvTok (Rep := Rep) γ L ∗ Rep.own out }}
        (App (Val #(methods ci.ty go!"RecvMsg" ci.v)) (Val #(msgAny Rep.ty out)))
      {{ (err : GoInterface), RET #err; R ∗
          ((⌜err = GoInterface.nil⌝ ∗ ∃ (a : GoString) (md : GrpcMd) (m : Rep.M), Md a md ∗
            streamDispIs γ a md ∗ Rep.recv out m ∗ Dn a md L.length m ∗
            cliRecvTok (Rep := Rep) γ (L ++ [m])) ∨
          (eofIs err ∗ ⌜err ≠ GoInterface.nil⌝ ∗ cliRecvTok (Rep := Rep) γ L ∗
            downClosed (Rep := Rep) γ L ∗ Rep.own out) ∨
          (cliStreamErr err E ∗ (∃ L' : List Rep.M, ⌜L <+: L'⌝ ∗ cliRecvTok (Rep := Rep) γ L') ∗
            Rep.own out)) }}) ∗
    □ (∀ (L : List Req.M) (R : IProp GF),
      {{ ⌜Ok R⌝ ∗ R ∗ cliSendTok (Req := Req) γ L }}
        (App (Val #(methods ci.ty go!"CloseSend" ci.v)) (Val #()))
      {{ (err : GoInterface), RET #err; R ∗ upClosed (Req := Req) γ L ∗
          (⌜err = GoInterface.nil⌝ ∨ cliStreamErr err E) }}) ∗
    □ ({{ True }} (App (Val #(methods ci.ty go!"Context" ci.v)) (Val #()))
      {{ (cx : GoInterfaceOk), RET #(GoInterface.ok cx); ⌜Cx cx⌝ ∗ context.isContext cx cd }}))

def cliBidiStreamIsOld (cs : GoInterface) (γ : StreamNames) (Req Rep : StreamMsg GF)
    (Up : Nat → Req.M → IProp GF) (Md : GoString → GrpcMd → IProp GF)
    (Dn : GoString → GrpcMd → Nat → Rep.M → IProp GF)
    (cd : context.ContextDesc (IProp GF)) (Ok : IProp GF → Prop)
    (E : GoInterface → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(∃ ci : GoInterfaceOk, ⌜cs = GoInterface.ok ci⌝ ∗
    □ (∀ (L : List Req.M) (l : Loc) (m : Req.M) (R : IProp GF),
      {{ ⌜Ok R⌝ ∗ R ∗ cliSendTok (Req := Req) γ L ∗ Req.send l m ∗ Up L.length m ∗
          ⌜Req.wireLen m < grpcMsgMax⌝ }}
        (App (Val #(methods ci.ty go!"Send" ci.v)) (Val #l))
      {{ (err : GoInterface), RET #err; R ∗ Req.send l m ∗
          ((⌜err = GoInterface.nil⌝ ∗ cliSendTok (Req := Req) γ (L ++ [m])) ∨
          (cliStreamErr err E ∗ ∃ L' : List Req.M,
            ⌜L' = L ∨ L' = L ++ [m]⌝ ∗ cliSendTok (Req := Req) γ L')) }}) ∗
    □ (∀ (L : List Rep.M) (R : IProp GF),
      {{ ⌜Ok R⌝ ∗ R ∗ cliRecvTok (Rep := Rep) γ L }}
        (App (Val #(methods ci.ty go!"Recv" ci.v)) (Val #()))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); R ∗
          ((⌜err = GoInterface.nil⌝ ∗ ∃ (a : GoString) (md : GrpcMd) (m : Rep.M), Md a md ∗
            streamDispIs γ a md ∗ Rep.recv resp m ∗ Dn a md L.length m ∗
            cliRecvTok (Rep := Rep) γ (L ++ [m])) ∨
          (⌜resp = null⌝ ∗ eofIs err ∗ ⌜err ≠ GoInterface.nil⌝ ∗ cliRecvTok (Rep := Rep) γ L ∗
            downClosed (Rep := Rep) γ L) ∨
          (⌜resp = null⌝ ∗ cliStreamErr err E ∗
            ∃ L' : List Rep.M, ⌜L <+: L'⌝ ∗ cliRecvTok (Rep := Rep) γ L')) }}) ∗
    □ (∀ (L : List Req.M) (R : IProp GF),
      {{ ⌜Ok R⌝ ∗ R ∗ cliSendTok (Req := Req) γ L }}
        (App (Val #(methods ci.ty go!"CloseSend" ci.v)) (Val #()))
      {{ (err : GoInterface), RET #err; R ∗ upClosed (Req := Req) γ L ∗
          (⌜err = GoInterface.nil⌝ ∨ cliStreamErr err E) }}) ∗
    □ ({{ True }} (App (Val #(methods ci.ty go!"Context" ci.v)) (Val #()))
      {{ (cx : GoInterfaceOk), RET #(GoInterface.ok cx); context.isContext cx cd }}))

def srvOptsSameButOld (so so' : google_golang_org.grpc.serverOptions) : Prop :=
  so' = { so with
    codec' := so'.codec', chainUnaryInts' := so'.chainUnaryInts',
    chainStreamInts' := so'.chainStreamInts', statsHandlers' := so'.statsHandlers',
    maxConcurrentStreams' := so'.maxConcurrentStreams',
    maxReceiveMessageSize' := so'.maxReceiveMessageSize',
    maxSendMessageSize' := so'.maxSendMessageSize',
    keepaliveParams' := so'.keepaliveParams', keepalivePolicy' := so'.keepalivePolicy',
    initialWindowSize' := so'.initialWindowSize',
    initialConnWindowSize' := so'.initialConnWindowSize',
    writeBufferSize' := so'.writeBufferSize', readBufferSize' := so'.readBufferSize',
    sharedWriteBuffer' := so'.sharedWriteBuffer', connectionTimeout' := so'.connectionTimeout',
    maxHeaderListSize' := so'.maxHeaderListSize', headerTableSize' := so'.headerTableSize',
    numServerWorkers' := so'.numServerWorkers', waitForHandlers' := so'.waitForHandlers',
    staticWindowSize' := so'.staticWindowSize' }

def srvOptsIsOld (so : google_golang_org.grpc.serverOptions) (sh : GoInterface) (ics sics : List GoFunc) :
    IProp GF :=
  iprop(srvChainIs chainUnaryClosure so.unaryInt' so.chainUnaryInts' ics ∗
    srvChainIs chainStreamClosure so.streamInt' so.chainStreamInts' sics ∗
    (∃ hs : List GoInterface, srvStatsIs sh so.statsHandlers' hs) ∗
    ⌜so.creds' = GoInterface.nil ∧ so.cp' = GoInterface.nil ∧ so.dc' = GoInterface.nil ∧
      so.unknownStreamDesc' = null ∧ so.streamWrapper' = zero_val GoFunc ∧
      (so.codec' = GoInterface.nil ∨ ∃ c : GoInterface, grpcProtoCodec c ∧
        so.codec' = interface.mkOk google_golang_org.grpc.codecV0Bridge.ty
          #(google_golang_org.grpc.codecV0Bridge.mk c))⌝)

theorem grpcDecOk_weaker (dec : GoFunc) (Req : ProtoMsg GF) (m : Req.M) :
    grpcDecOkOld dec Req m ⊢ grpcDecOk dec Req m := by
  unfold grpcDecOkOld grpcDecOk
  iintro #H %l %Ψ Hb HΨ
  iapply H $$ %l %Ψ Hb
  inext
  iintro %err Hp
  iapply HΨ $$ %err Hp

theorem srvRawStreamIs_weaker (st : GoInterface) (γ : StreamNames) (Req Rep : StreamMsg GF)
    (Up : Nat → Req.M → IProp GF) (Dn : Nat → Rep.M → IProp GF) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) :
    srvRawStreamIsOld st γ Req Rep Up Dn ci cd ⊢ srvRawStreamIs st γ Req Rep Up Dn ci cd := by
  unfold srvRawStreamIsOld srvRawStreamIs
  iintro ⟨%si, #Hsi, #Hkey, #Hr, Hrest⟩
  iexists si
  iframe Hsi Hkey Hrest
  imodintro
  iintro %L %out !> %Φ Hpre HΦ
  iapply Hr $$ %L %out %Φ Hpre
  inext
  iintro %err Hp
  iapply HΦ $$ %err
  icases Hp with (H | H | ⟨H1, H2, H3, H4, -, H5, H6⟩)
  · ileft; iexact H
  · iright; ileft; iexact H
  · iright; iright; iframe H1 H2 H3 H4 H5 H6

theorem srvRawStreamIsW_weaker (st : GoInterface) (γ : StreamNames) (Req Rep : StreamMsg GF)
    (Up : Nat → Req.M → IProp GF) (Dn : Nat → Rep.M → IProp GF) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) :
    srvRawStreamIsWOld st γ Req Rep Up Dn ci cd ⊢ srvRawStreamIsW st γ Req Rep Up Dn ci cd := by
  unfold srvRawStreamIsWOld srvRawStreamIsW
  iintro ⟨%si, #Hsi, #Hr, Hrest⟩
  iexists si
  iframe Hsi Hrest
  imodintro
  iintro %L %out !> %Φ Hpre HΦ
  iapply Hr $$ %L %out %Φ Hpre
  inext
  iintro %err Hp
  iapply HΦ $$ %err
  icases Hp with (H | H | ⟨H1, H2, H3, -, H4, H5⟩)
  · ileft; iexact H
  · iright; ileft; iexact H
  · iright; iright; iframe H1 H2 H3 H4 H5

theorem srvStreamIs_weaker (st : GoInterface) (γ : StreamNames) (Req Rep : StreamMsg GF)
    (Up : Nat → Req.M → IProp GF) (Dn : Nat → Rep.M → IProp GF) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) :
    srvStreamIsOld st γ Req Rep Up Dn ci cd ⊢ srvStreamIs st γ Req Rep Up Dn ci cd := by
  unfold srvStreamIsOld srvStreamIs
  iintro ⟨%si, #Hsi, #Hr, Hrest⟩
  iexists si
  iframe Hsi Hrest
  imodintro
  iintro %L !> %Φ Hpre HΦ
  iapply Hr $$ %L %Φ Hpre
  inext
  iintro %req %err Hp
  iapply HΦ $$ %req %err
  icases Hp with (H | H | ⟨H1, H2, H3, -, H4⟩)
  · ileft; iexact H
  · iright; ileft; iexact H
  · iright; iright; iframe H1 H2 H3 H4

theorem cliStreamIs_weaker (cs : GoInterface) (γ : StreamNames) (Req Rep : StreamMsg GF)
    (Up : Nat → Req.M → IProp GF) (Md : GoString → GrpcMd → IProp GF)
    (Dn : GoString → GrpcMd → Nat → Rep.M → IProp GF) (cd : context.ContextDesc (IProp GF))
    (Ok : IProp GF → Prop) (E : GoInterface → IProp GF) (Cx : GoInterfaceOk → Prop) :
    cliStreamIsOld cs γ Req Rep Up Md Dn cd Ok E Cx ⊢ cliStreamIs cs γ Req Rep Up Md Dn cd Ok E Cx := by
  unfold cliStreamIsOld cliStreamIs
  iintro ⟨%ci, #Hci, #Hs, #Hr, Hrest⟩
  iexists ci
  iframe Hci Hs Hrest
  imodintro
  iintro %L %out %R !> %Φ Hpre HΦ
  iapply Hr $$ %L %out %R %Φ Hpre
  inext
  iintro %err ⟨HR, Hp⟩
  iapply HΦ $$ %err
  iframe HR
  icases Hp with (H | H | ⟨H1, -, H2⟩)
  · ileft; iexact H
  · iright; ileft; iexact H
  · iright; iright; iframe H1 H2

theorem cliBidiStreamIs_weaker (cs : GoInterface) (γ : StreamNames) (Req Rep : StreamMsg GF)
    (Up : Nat → Req.M → IProp GF) (Md : GoString → GrpcMd → IProp GF)
    (Dn : GoString → GrpcMd → Nat → Rep.M → IProp GF) (cd : context.ContextDesc (IProp GF))
    (Ok : IProp GF → Prop) (E : GoInterface → IProp GF) :
    cliBidiStreamIsOld cs γ Req Rep Up Md Dn cd Ok E ⊢ cliBidiStreamIs cs γ Req Rep Up Md Dn cd Ok E := by
  unfold cliBidiStreamIsOld cliBidiStreamIs
  iintro ⟨%ci, #Hci, #Hs, #Hr, Hrest⟩
  iexists ci
  iframe Hci Hs Hrest
  imodintro
  iintro %L %R !> %Φ Hpre HΦ
  iapply Hr $$ %L %R %Φ Hpre
  inext
  iintro %resp %err ⟨HR, Hp⟩
  iapply HΦ $$ %resp %err
  iframe HR
  icases Hp with (H | H | ⟨H1, H2, -⟩)
  · ileft; iexact H
  · iright; ileft; iexact H
  · iright; iright; iframe H1 H2

/-- The option whitelist: what the new one allows, the old one allowed. -/
theorem srvOptsSameBut_stronger (so so' : google_golang_org.grpc.serverOptions)
    (h : srvOptsSameBut so so') : srvOptsSameButOld so so' := by
  unfold srvOptsSameBut at h
  unfold srvOptsSameButOld
  have h1 : so'.keepaliveParams' = so.keepaliveParams' := by rw [h]
  have h2 : so'.writeBufferSize' = so.writeBufferSize' := by rw [h]
  have h3 : so'.readBufferSize' = so.readBufferSize' := by rw [h]
  rw [h1, h2, h3]; exact h

/-- The built server's options: the new form asks for more. -/
theorem srvOptsIs_stronger (so : google_golang_org.grpc.serverOptions) (sh : GoInterface)
    (ics sics : List GoFunc) : srvOptsIs (GF := GF) so sh ics sics ⊢ srvOptsIsOld so sh ics sics := by
  unfold srvOptsIs srvOptsIsOld
  iintro ⟨H1, H2, H3, -, H4⟩
  iframe H1 H2 H3 H4

/-- A built server's three settings are those of any value `defaultServerOptions` is known to hold. -/
theorem srvOptsIs_connOpts (so dso : google_golang_org.grpc.serverOptions) (sh : GoInterface)
    (ics sics : List GoFunc) :
    srvOptsIs (GF := GF) so sh ics sics ∗
      globalAddr google_golang_org.grpc.defaultServerOptions ↦□ dso ⊢ ⌜srvConnOptsAs so dso⌝ := by
  unfold srvOptsIs
  iintro ⟨⟨-, -, -, ⟨%dso', #H1, %H⟩, -⟩, #H2⟩
  icombine H1 H2 gives %He
  subst He
  ipureintro; exact H

#print axioms grpcDecOk_weaker
#print axioms srvRawStreamIs_weaker
#print axioms srvRawStreamIsW_weaker
#print axioms srvStreamIs_weaker
#print axioms cliStreamIs_weaker
#print axioms cliBidiStreamIs_weaker
#print axioms srvOptsSameBut_stronger
#print axioms srvOptsIs_stronger
#print axioms srvOptsIs_connOpts

end defs

end EtcdGrove
end Perennial

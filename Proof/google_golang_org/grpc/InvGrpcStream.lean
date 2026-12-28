/-
**gRPC streams: the generic specification of the stream wire** (the watch slice's unit W-W,
2026-10-15): both ends of a gRPC stream, the registration of a streaming method, and the
transport's claims, for any method and message types, in the style of the unary specification
(`InvGrpc.lean`, left untouched: its author deferred streams). Lean-first (no Rocq counterpart);
the design is `notes/grpc-stream-spec.md` (§2, §2a; §6 as built) and `notes/decisions.md`, "The
stream wire: both ends on grpc's raw streams, the generated wrappers proved, the registration as
the handler's premise".

**The model: two indexed FIFO queues per stream** (ghost mono lists, `StreamNames`): up (the
client's requests, `γ.up`; the client holds half its authority, `cliSendTok`, the transport the
other; the server's received prefix `srvRecvTok`, with its lower bound) and down (the server's
responses, `γ.down`; `srvSendTok` with the server, the client's received prefix `cliRecvTok`).
The `i`th request carries the client's content `Up i m` (what the server learns with it), the
`j`th response the server's content `Dn j m` (what the client learns with it). The ends of the
queues are persistent facts (`upClosed γ L`: the client closed the up queue after `L`;
`downClosed γ L`: the server's handler returned after sending `L`).

**The transport's claims** (the trust boundary; what the axioms below and the client's
`NewStream` assert, read them against grpc's `stream.go`/`server.go` and HTTP/2): while the
stream lives, each direction delivers the messages intact (the codec's copy of a message `send`
holds at `m` is one `recv` holds at `m`, the `StreamMsg` instance's wire model), in order, without
loss or duplication; a receive returns `io.EOF` only when the other side closed its direction
and everything it sent before was received (2026-11-14: was "exactly when"; the posts claim only
this direction: a client's receive gets `io.EOF` only once the handler returned `nil`); a send that fails may or may not have delivered its
message (the sender's token is at the old or the new list, which one being the transport's
knowledge, so the two ends never disagree); after a receive's error other than `io.EOF` nothing more is
promised: the receiver's token is gone (`srvRawStreamIs`, `cliStreamIs`). The server's
run starts when the client's `NewStream` returns (the handler may be entered later; no message is
lost in between).

**The server end, raw** (`srvRawStreamIs st γ Req Rep Up Dn ci cd`, persistent): grpc's
`ServerStream` the runtime passes to a `StreamDesc.Handler`: `RecvMsg(m any)` into an owned
message (`Req.own`), `SendMsg(m any)`, `Context()` (the run's context `ci`, `isContext ci cd ∗
grpcRunCtx ci`). **The server end, wrapped** (`srvStreamIs`, unit W-S's interface, moved here):
the generated handler's `grpc.GenericServerStream[Req, Res]` (`Recv()` allocating the request,
`Send(*Res)`, `Context()`), derived from the raw end (`srvStreamIs_of_raw`).

**The client end, raw** (`cliStreamIs cs γ Req Rep Up Dn cd`): grpc's `ClientStream` that
`ClientConn.NewStream` returns: `SendMsg`, `RecvMsg`, `CloseSend`, `Context`. **Wrapped**
(`cliBidiStreamIs`): the generated stub's `grpc.GenericClientStream[Req, Res]` (`Send(*Req)`,
`Recv()` allocating the response, `CloseSend()`, `Context()`), derived (`cliBidiStreamIs_of_raw`).

**The registration** (`grpcStreamMethodOk mh srv ics S Up Spec`): the method handler `mh` with
the service `srv`, under the server's stream interceptor chain `ics` (`srvStreamChainWP`, as
grpc's `chainStreamServerInterceptors` composes it), run by grpc with the run slot `S`, a fresh
raw server end, both tokens at `[]`, and the stream specification at the run's incoming metadata,
`grpcStreamSpecAt Spec ci γ Dn` (metadata-indexed since G2, 2026-10-30: `Spec : GrpcMd → StreamSpec`,
the handler's premise: the serving layer fixes `Dn` at the stream's creation); the run returns `S`
(per-type stage B, B1b: the stream adapter `grpcStreamRunOk_of_pools` borrows `S` from leveled pools
and gives it back; until B1b the run kept its slot and a pool `grpcSlotPool` took it back). `Spec` is
satisfiable per stream at every metadata (`□ ∀ md, streamSpecOk (Spec md)`): the transport picks `Dn` with `□ Spec md γ Dn`, at the stream's metadata `md`, and gives a
copy to each end. A run is a fork of grpc's `Server.Serve` (its trusted model), given the fork's
thread token without its top level (F4) and one later credit (`grpcStreamRunOk`, the run contract); since phase 7's switch (SW1,
2026-11-24) a registration is read off the address's service table (`isGrpcStreamMd addr name Up Spec`,
`grpcStreamSvcAt`; `grpc.start'` registers the streams of Go's configuration, `grpc.serveStream`,
`isGrpcStreamAt` and `grpcStreamServerAt` are deleted); `isGrpcStreamMd addr name Up Spec` is
what a client needs (`isGrpcStream`, its instance at a spec that ignores the metadata, the form of a registration with no auth).

**Per-type message models** (stage A; moved here from the prototype's `grpc/PerType.lean`, CP2;
today's `StreamMsg` and the trusted stream specs stay until CP3): `StreamMsgT`, a `StreamMsg` with
its normalizing store; the role-split registries `streamReqModelOf` (a stream's request, checked
against `StreamMsgT.ReqSat`) and `streamRepModelOf` (its reply, checked against
`StreamMsgT.RepSat`: a reply's `wireLen` is `grpcMsgMax` by default, so it must not take the
request's `wireLen` premise, `[v6]` §5 item 2); both `Sat`s the `own` form (`OwnAny`), with `send`
at `nil` false.
-/
module

public import Proof.google_golang_org.grpc.InvGrpc
public import Proof.google_golang_org.grpc.InvDial
public import Spec.google_golang_org.grpc.GenericServerStream__Recv
public import Spec.google_golang_org.grpc.GenericServerStream__Send
public import Spec.google_golang_org.grpc.GenericServerStream__Context
public import Spec.google_golang_org.grpc.GenericClientStream__Send
public import Spec.google_golang_org.grpc.GenericClientStream__Recv
public import Spec.google_golang_org.grpc.GenericClientStream__CloseSend
public import Spec.google_golang_org.grpc.GenericClientStream__Context
public import Perennial.Ghost.MonoList
public import Perennial.Ghost.DGhostVar
public import Perennial.Proof.context
public import Perennial.Proof.errors
public import Perennial.Proof.io
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SrvCtxWeak
public import Proof.net.http.NetCtx
public import Proof.go_etcd_io.etcd.pkg.v3.traceutil.Defs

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

/-! ## Stream messages -/

/-- **A message type of a stream** (as grpc's `ProtoMsg`, with the decoded copy owned): its Go
type, the model of its content (countable: the queues are ghost lists of models), the sender's
message `send l m` (given back by a send: the codec only reads it), `recv l m`, a decoded copy the
receiver owns, and `own l`, a message the receiver owns at any content, into which a receive
decodes (a fresh `new(T)`: `own` holds of it, a premise of the wrappers' lemmas). Each instance is
a trusted wire model of its Go type, as a `ProtoMsg`. -/
structure StreamMsg (GF : BundledGFunctors) where
  ty : go.GoType
  M : Type
  cnt : Pos.Countable M
  /-- **The message's stored form** (phase 7, SW1, 2026-11-24, `notes/phase7-endstate.md` §1.5 item
  8: moved here from `StreamMsgT`, unchanged, as `ProtoMsg.tree`): the tree of values `storeInto ty
  l` writes for a `*T` holding `m`. With `ty`, `M` and `cnt` it is the message's wire part
  (`StreamMsg.wire`, no heap). -/
  tree : M → VTree
  /-- **The encodings of a model** (K-a2, 2026-12-28; heap-free, part of the wire part, so that the two ends of
  a call agree on it): the bytes protobuf's marshal may produce for a message holding `m`. `none` (the default):
  not stated, and the model is trusted through its registration (`streamReqOk`). -/
  enc : Option (M → List w8 → Prop) := none
  send : Loc → M → IProp GF
  /-- **An upper bound on the length of the encoding** of every message `send` holds at `m`
  (as `ProtoMsg.wireLen`, read the same way: every wire field must be pinned by `send`, unknown fields
  included; `pbWatchRequest`'s `send` pins them nil at every level since 2026-12-05, #81 lead 12, the
  F10 sweep). `grpcMsgMax` or more: no bound known (the default; responses), so the
  message cannot be sent (`cliStreamIs`). Part of the instance's trusted wire model. -/
  wireLen : M → Nat := fun _ => grpcMsgMax
  recv : Loc → M → IProp GF
  own : Loc → IProp GF

attribute [instance] StreamMsg.cnt

/-- **A stream message type's wire part** (no heap: its Go type, its model, its stored form; phase 7,
SW1). -/
abbrev StreamMsg.wire {GF : BundledGFunctors} (T : StreamMsg GF) : ProtoWire := ⟨T.ty, T.M, T.tree, T.cnt, T.enc⟩

end defs

/-! ## Per-type message models: the stores and the role-split registries (stage A, CP2) -/

section pertype
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- A stream's message model with its normalizing store (its `tree` is `StreamMsg`'s since phase 7,
SW1). -/
structure StreamMsgT (GF : BundledGFunctors) extends StreamMsg GF

/-- **A stream request's store gives its decoded model** (the `own` form; with the request's
`wireLen` below `grpcMsgMax`, as `ReqSat`: `createReqOwn` needs the key's length bound). -/
def StreamMsgT.ReqStore (T : StreamMsgT GF) : Prop :=
  ∀ (ls l : Loc) (m : T.M),
    T.send ls m ∗ ⌜T.wireLen m < grpcMsgMax⌝ ∗ T.own l ⊢
      WP (storeInto T.ty l (T.tree m)) {{ _v, T.send ls m ∗ T.recv l m }}

/-- **A stream reply's store gives its decoded model** (no `wireLen` premise: a reply's `wireLen`
is `grpcMsgMax` by default, which would make the premise false). -/
def StreamMsgT.RepStore (T : StreamMsgT GF) : Prop :=
  ∀ (ls l : Loc) (m : T.M),
    T.send ls m ∗ T.own l ⊢ WP (storeInto T.ty l (T.tree m)) {{ _v, T.send ls m ∗ T.recv l m }}

/-- **A stream request model is satisfiable** (`[v5]`, the `own` form, with the request's bound). -/
def StreamMsgT.ReqSat (T : StreamMsgT GF) : Prop :=
  OwnAny T.ty T.own ∧ (∀ m, T.send null m ⊢ False) ∧ T.ReqStore

/-- **A stream reply model is satisfiable** (`[v5]`, the `own` form). -/
def StreamMsgT.RepSat (T : StreamMsgT GF) : Prop :=
  OwnAny T.ty T.own ∧ (∀ m, T.send null m ⊢ False) ∧ T.RepStore

/-- **The registry of stream request models** (`[v6]` §5 item 2: split by role; a registration's
`Sat` is `StreamMsgT.ReqSat`). -/
opaque streamReqModelOf {hlc : HasLC} (GF : BundledGFunctors) [GooseExts] [GooseSemantics]
    [GooseInterp] [GoGlobalContext] [hG : HeapGS hlc GF] [go.Semantics] :
    go.GoType → Option (StreamMsgT GF)

/-- **The registry of stream reply models** (a registration's `Sat` is `StreamMsgT.RepSat`). -/
opaque streamRepModelOf {hlc : HasLC} (GF : BundledGFunctors) [GooseExts] [GooseSemantics]
    [GooseInterp] [GoGlobalContext] [hG : HeapGS hlc GF] [go.Semantics] :
    go.GoType → Option (StreamMsgT GF)

end pertype

/-! ## A stream's message model that is protobuf's codec (K-a2) -/

section codec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The stream model reads only the wire part `wire m`** (`CodecAtW`'s side condition). -/
def StreamMsg.WireOnly (T : StreamMsg GF) {W : Type} (wire : T.M → W) : Prop :=
  ∀ m m' : T.M, wire m = wire m' →
    T.tree m = T.tree m' ∧ T.wireLen m = T.wireLen m' ∧ (∀ l, T.send l m ⊣⊢ T.send l m') ∧
    (∀ l, T.recv l m ⊣⊢ T.recv l m')

/-- **The stream model `T` is protobuf's codec at `I` (`O`) on its wire part** (`ProtoMsg.CodecAtW`'s text,
but: no `blank` clause, and a decoded message is the receiver's `recv`, which it owns). -/
def StreamMsg.CodecAtW (T : StreamMsg GF) {W : Type} (wire : T.M → W) (enc : W → List w8 → Prop)
    (I : PbTypeC GF) (O : PbOwned I) (toW : I.data.C → W) : Prop :=
  I.data.ty = T.ty ∧
  (∀ (w : W) (bs : List w8), enc w bs →
    ∃ c, toW c = w ∧ I.data.marshals (I.data.modelOf c) ∧ I.data.ufValid c ∧ bs = pbEncC I c) ∧
  (∀ (l : Loc) (m : T.M), T.send l m ⊢ ∃ (h : PbHold) (c : I.data.C),
    ⌜toW c = wire m ∧ (I.data.marshals (I.data.modelOf c) → enc (wire m) (pbEncC I c)) ∧
      (T.wireLen m < grpcMsgMax → I.data.size c ≤ T.wireLen m)⌝ ∗
    pbHeld I O h l c ∗ (pbHeld I O h l c -∗ T.send l m)) ∧
  (∀ l, T.own l ⊣⊢ O.anyC l) ∧
  (∀ (l : Loc) (c : I.data.C), I.data.ufValid c →
    (∀ c₀ : I.data.C, I.data.marshals (I.data.modelOf c₀) → I.data.ufValid c₀ →
      pbEncC I c₀ = pbEncC I c → c₀ = c) →
    enc (toW c) (pbEncC I c) →
    ∀ m : T.M, wire m = toW c → I.data.decC l c ⊢ |={⊤}=> T.recv l m) ∧
  T.WireOnly wire

/-- **A strict send clause: the sender's content marshals** (streams; `ProtoMsg.SendMarshalsW`). -/
def StreamMsg.SendMarshalsW (T : StreamMsg GF) {W : Type} (wire : T.M → W) (enc : W → List w8 → Prop)
    (I : PbTypeC GF) (O : PbOwned I) (toW : I.data.C → W) : Prop :=
  ∀ (l : Loc) (m : T.M), T.send l m ⊢ ∃ (h : PbHold) (c : I.data.C),
    ⌜toW c = wire m ∧ I.data.marshals (I.data.modelOf c) ∧ enc (wire m) (pbEncC I c) ∧
      (T.wireLen m < grpcMsgMax → I.data.size c ≤ T.wireLen m)⌝ ∗
    pbHeld I O h l c ∗ (pbHeld I O h l c -∗ T.send l m)

/-- **The stream message model `T` is protobuf's codec** (K-a2; #81's review F for the send alternative): `T` names the
encodings of its models (`T.enc`, shared by both ends of a call through the wire part), and they are those of
some instance of the type's generated `PbModel*` methods (`PbCodecOk`, `PbOwnedOk`: proved, never asserted),
read through a wire projection (`CodecAtW`: what a sender holds is a message the methods encode so and comes
back; what a decode of such bytes leaves is what a receiver gets; the size bound). The size and
append clauses of `PbCodecOk` and `PbOwnedOk` hold only below the declared `size`'s bounds, so the encoding is tied to
the methods without one too (`PbExactOk`, 2026-12-28: until then an instance could declare a content's `size` as
`2 ^ 63` and its encoding freely): whatever the size, a `nil` from the marshal means that the bytes are the content's
encoding. It means that the content marshals too, or no sender holds one that does not (`SendMarshalsW`).

For a type whose sub-messages have sub-messages (`TxnRequest`, `TxnResponse`), `PbExactOk`'s append, which holds whatever the caches
hold, is not provable. The third alternative ties the bytes to the calls of one marshal instead, in their order
(`PbExactSeqOk`): `PbModelSize(false)`, `PbModelSize(true)`, `PbModelAppend(b, true)`, on one goroutine, on one message nobody changes in
between. **That grpc calls them so is an assumption of its axioms, not proved.** The code: grpc v1.84.0's `codecV2.Marshal`
(`encoding/proto/proto.go:43-83`) calls `proto.Size(vv)`, then `Marshal(vv)` or `MarshalAppend(_, vv)` with `UseCachedSize`
(its comment: "We just computed the size", "We assume the message is not being mutated concurrently"); these are the three
calls (`modelMarshal`, `models/protobuf-go/proto/model.go:106-124`). Binary logging, when on, marshals the message once more
(`internal/binarylog/method_logger.go:243,283`: `proto.Marshal(m)`), starting with its own `PbModelSize(false)`, which any
state of the message allows.

That the `PbModel*` methods are protobuf-go's codec is trusted of the ones `models/protobuf/pbgen.py` generates, so `T` is of
a type it generates them for (`pbgenTys`; `etc/gen-pbgen-tys.py`): Go's type may also have hand-written ones. What it
decodes into is any struct of the type (`OwnAny`), so the clauses on what a receiver holds are not vacuous -/
def StreamMsg.CodecOk (T : StreamMsg GF) : Prop :=
  ∃ (W : Type) (wire : T.M → W) (enc : W → List w8 → Prop) (I : PbTypeC GF) (O : PbOwned I)
    (toW : I.data.C → W),
    T.enc = some (fun m => enc (wire m)) ∧ T.ty ∈ pbgenTys ∧ OwnAny T.ty T.own ∧ PbCodecOk I ∧ PbOwnedOk I O ∧
    (PbExactOk I O (fun c => I.data.marshals (I.data.modelOf c)) ∨
      (PbExactOk I O (fun _ => True) ∧ T.SendMarshalsW wire enc I O toW) ∨
      (PbExactSeqOk I O (fun _ => True) ∧ T.SendMarshalsW wire enc I O toW)) ∧
    T.CodecAtW wire enc I O toW

/-- **`T` is the model grpc may use for a request of its Go type**: the one registered for the type, if `T` names
no encodings (`enc = none`: a type not converted yet, its registration an axiom), or any model proved to be
protobuf's codec (`CodecOk`). The two never meet on one call: `enc` is in the wire part both ends share. -/
def streamReqOk (T : StreamMsgT GF) : Prop :=
  (T.enc = none ∧ streamReqModelOf GF T.ty = some T) ∨ T.CodecOk

/-- A registered model naming no encodings may be used. -/
theorem streamReqOk.of_reg {T : StreamMsgT GF} (he : T.enc = none) (h : streamReqModelOf GF T.ty = some T) :
    streamReqOk T := .inl ⟨he, h⟩

/-- **`T` is the model grpc may use for a reply of its Go type**: the one registered for the type, if `T` names
no encodings (`enc = none`: a type not converted yet, its registration an axiom), or any model proved to be
protobuf's codec (`CodecOk`). The two never meet on one call: `enc` is in the wire part both ends share. -/
def streamRepOk (T : StreamMsgT GF) : Prop :=
  (T.enc = none ∧ streamRepModelOf GF T.ty = some T) ∨ T.CodecOk

/-- A registered model naming no encodings may be used. -/
theorem streamRepOk.of_reg {T : StreamMsgT GF} (he : T.enc = none) (h : streamRepModelOf GF T.ty = some T) :
    streamRepOk T := .inl ⟨he, h⟩

end codec

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ctx_sem : _root_.Perennial.context.Assumptions]

/-! ## The stream's ghost state -/

/-! `StreamNames` is in `InvGrpcCall.lean` (phase 7, SW1). -/

/-- **The stream's auxiliary name, not yet set** (exclusive): the handler's run gets it with the
fresh stream (`grpcStreamMethodOk`) and sets it once (`streamAux_set`). -/
def streamAuxTok (γ : StreamNames) : IProp GF :=
  dghostVar γ.aux (DFrac.own 1) (none : Option (List GName))

end defs

section defsG
variable [GooseExts] [GooseInterp]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF]

/-! (#84 W(c), 2026-12-04: the definitions below read only the global ghost state, so they are
declared over `GooseGlobalGS`, as `mvccImage` (S2), for the watch stream's content in a service
table; meaning unchanged; under `[HeapGS]` the instance is `hG.goose_globalGS`.) -/

/-- **The stream's auxiliary name is set to `v`** (persistent; agreement: `streamAuxIs_agree`):
the handler's own ghost names for this stream. -/
def streamAuxIs (γ : StreamNames) (v : List GName) : IProp GF :=
  dghostVar γ.aux DFrac.discard (some v)

instance streamAuxIs_persistent (γ : StreamNames) (v : List GName) :
    Persistent (streamAuxIs (GF := GF) γ v) := by
  unfold streamAuxIs; infer_instance

end defsG

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ctx_sem : _root_.Perennial.context.Assumptions]

/-- The handler sets the auxiliary name, once. -/
theorem streamAux_set (γ : StreamNames) (v : List GName) :
    streamAuxTok (GF := GF) γ ⊢ |==> streamAuxIs γ v := by
  unfold streamAuxTok streamAuxIs
  iintro H
  imod dghostVar_update (some v) γ.aux none $$ H with H
  imod dghostVar_persist γ.aux 1 (some v) $$ H with H
  imodintro
  iexact H

/-- Two settings of the auxiliary name agree. -/
theorem streamAuxIs_agree (γ : StreamNames) (v v' : List GName) :
    streamAuxIs (GF := GF) γ v ∗ streamAuxIs γ v' ⊢ ⌜v = v'⌝ := by
  unfold streamAuxIs
  iintro ⟨H1, H2⟩
  ihave %H := dghostVar_agree γ.aux (some v) DFrac.discard (some v') DFrac.discard $$ H1 H2
  ipureintro
  cases H; rfl

/-- **The server's receiver token** at `L`: the requests received so far, a prefix of the up
queue. -/
def srvRecvTok {Req : StreamMsg GF} (γ : StreamNames) (L : List Req.M) : IProp GF :=
  iprop(dghostVar γ.upRcv (DFrac.own (1 : Qp).half) L ∗ monoListLbOwn γ.up L)

/-- The `i`th request the client sent on the stream is `m` (persistent). -/
def upAt {Req : StreamMsg GF} (γ : StreamNames) (i : Nat) (m : Req.M) : IProp GF :=
  monoListIdxOwn γ.up i m

omit [_root_.Perennial.context.Assumptions] in
instance upAt_persistent {Req : StreamMsg GF} (γ : StreamNames) (i : Nat) (m : Req.M) :
    Persistent (upAt (GF := GF) γ i m) := by
  unfold upAt; infer_instance

omit [_root_.Perennial.context.Assumptions] in
instance upAt_timeless {Req : StreamMsg GF} (γ : StreamNames) (i : Nat) (m : Req.M) :
    Timeless (upAt (GF := GF) γ i m) := by
  unfold upAt; infer_instance

omit [_root_.Perennial.context.Assumptions] in
/-- One position of the up queue holds one request. -/
theorem upAt_agree {Req : StreamMsg GF} (γ : StreamNames) (i : Nat) (m m' : Req.M) :
    upAt (GF := GF) (Req := Req) γ i m ∗ upAt (Req := Req) γ i m' ⊢ ⌜m = m'⌝ := by
  unfold upAt
  iintro ⟨H1, H2⟩
  iapply (mono_list_idx_agree (GF := GF) γ.up i m m') $$ H1 H2

/-- The requests `L` were sent up, in order, first (persistent). -/
def upLb {Req : StreamMsg GF} (γ : StreamNames) (L : List Req.M) : IProp GF :=
  monoListLbOwn γ.up L

instance upLb_persistent {Req : StreamMsg GF} (γ : StreamNames) (L : List Req.M) :
    Persistent (upLb (GF := GF) γ L) := by
  unfold upLb; infer_instance

/-- The receiver's token knows the request at each position it received: the last one, `q` at
`L.length`. -/
theorem srvRecvTok_upAt {Req : StreamMsg GF} (γ : StreamNames) (L : List Req.M) (q : Req.M) :
    srvRecvTok (GF := GF) (Req := Req) γ (L ++ [q]) ⊢
      srvRecvTok (Req := Req) γ (L ++ [q]) ∗ upAt (Req := Req) γ L.length q := by
  unfold srvRecvTok upAt monoListIdxOwn
  iintro ⟨H1, #H2⟩
  iframe H1 H2
  ipureintro
  simp

/-- The client closed the up queue after the requests `L` (persistent). -/
def upClosed {Req : StreamMsg GF} (γ : StreamNames) (L : List Req.M) : IProp GF :=
  dghostVar γ.upEnd DFrac.discard L

instance upClosed_persistent {Req : StreamMsg GF} (γ : StreamNames) (L : List Req.M) :
    Persistent (upClosed (GF := GF) γ L) := by
  unfold upClosed; infer_instance

/-- **The server's sender token** at `L`: the responses sent so far (half the down queue's
authority; the transport holds the other). -/
def srvSendTok {Rep : StreamMsg GF} (γ : StreamNames) (L : List Rep.M) : IProp GF :=
  monoListAuthOwn γ.down (1 : Qp).half L

/-- The responses `L` were sent down, in order, first (persistent). -/
def downLb {Rep : StreamMsg GF} (γ : StreamNames) (L : List Rep.M) : IProp GF :=
  monoListLbOwn γ.down L

instance downLb_persistent {Rep : StreamMsg GF} (γ : StreamNames) (L : List Rep.M) :
    Persistent (downLb (GF := GF) γ L) := by
  unfold downLb; infer_instance

omit [_root_.Perennial.context.Assumptions] in
/-- The empty lower bound of the down queue holds of any stream. -/
theorem downLb_nil {Rep : StreamMsg GF} (γ : StreamNames) :
    ⊢ |==> downLb (GF := GF) (Rep := Rep) γ [] := by
  unfold downLb; exact monoListLbOwn_nil γ.down

omit [_root_.Perennial.context.Assumptions] in
/-- Two lower bounds of the down queue are comparable: one is a prefix of the other. -/
theorem downLb_comparable {Rep : StreamMsg GF} (γ : StreamNames) (L1 L2 : List Rep.M) :
    ⊢ downLb (GF := GF) (Rep := Rep) γ L1 -∗ downLb (Rep := Rep) γ L2 -∗ ⌜L1 <+: L2 ∨ L2 <+: L1⌝ := by
  unfold downLb; exact mono_list_lb_valid γ.down L1 L2

/-- The server's handler returned after sending the responses `L`: the down queue is closed
(persistent). -/
def downClosed {Rep : StreamMsg GF} (γ : StreamNames) (L : List Rep.M) : IProp GF :=
  dghostVar γ.downEnd DFrac.discard L

instance downClosed_persistent {Rep : StreamMsg GF} (γ : StreamNames) (L : List Rep.M) :
    Persistent (downClosed (GF := GF) γ L) := by
  unfold downClosed; infer_instance

/-- **The client's sender token** at `L`: the requests sent so far (half the up queue's
authority; the transport holds the other). -/
def cliSendTok {Req : StreamMsg GF} (γ : StreamNames) (L : List Req.M) : IProp GF :=
  monoListAuthOwn γ.up (1 : Qp).half L

/-- **The client's receiver token** at `L`: the responses received so far, a prefix of the down
queue. -/
def cliRecvTok {Rep : StreamMsg GF} (γ : StreamNames) (L : List Rep.M) : IProp GF :=
  iprop(dghostVar γ.downRcv (DFrac.own (1 : Qp).half) L ∗ monoListLbOwn γ.down L)

/-- The server knows what it sent: its token's lower bound. -/
theorem srvSendTok_lb {Rep : StreamMsg GF} (γ : StreamNames) (L : List Rep.M) :
    srvSendTok (GF := GF) (Rep := Rep) γ L ⊢ srvSendTok γ L ∗ downLb γ L := by
  unfold srvSendTok downLb
  iintro H
  ihave #Hlb := monoListLbOwn_get γ.down (1 : Qp).half L $$ H
  isplitl [H]
  · iexact H
  · iexact Hlb

/-- The client knows what it sent: its token's lower bound. -/
theorem cliSendTok_lb {Req : StreamMsg GF} (γ : StreamNames) (L : List Req.M) :
    cliSendTok (GF := GF) (Req := Req) γ L ⊢ cliSendTok γ L ∗ upLb γ L := by
  unfold cliSendTok upLb
  iintro H
  ihave #Hlb := monoListLbOwn_get γ.up (1 : Qp).half L $$ H
  isplitl [H]
  · iexact H
  · iexact Hlb

/-- What a lower bound of the up queue says of a position. -/
theorem upLb_at {Req : StreamMsg GF} (γ : StreamNames) (L : List Req.M) (i : Nat) (m : Req.M)
    (h : L[i]? = some m) : upLb (GF := GF) γ L ⊢ upAt γ i m := by
  unfold upLb upAt
  iintro H
  iapply (monoListIdxOwn_get (GF := GF) i m h) $$ H

omit [_root_.Perennial.context.Assumptions] in
/-- The client's sender token knows every request sent: the one at `i` is `L`'s. -/
theorem cliSendTok_upAt {Req : StreamMsg GF} (γ : StreamNames) (L : List Req.M) (i : Nat) (m : Req.M) :
    cliSendTok (GF := GF) (Req := Req) γ L ∗ upAt (Req := Req) γ i m ⊢
      cliSendTok (Req := Req) γ L ∗ ⌜L[i]? = some m⌝ := by
  unfold cliSendTok upAt
  iintro ⟨Ht, #Hu⟩
  ihave %H := mono_list_auth_idx_lookup (GF := GF) γ.up (1 : Qp).half L i m $$ Ht Hu
  iframe
  ipureintro; exact H

/-- The client knows what it received: its token's lower bound of the down queue. -/
theorem cliRecvTok_lb {Rep : StreamMsg GF} (γ : StreamNames) (L : List Rep.M) :
    cliRecvTok (GF := GF) (Rep := Rep) γ L ⊢ cliRecvTok γ L ∗ downLb γ L := by
  unfold cliRecvTok downLb
  iintro ⟨H1, #H2⟩
  iframe
  iframe #

/-! ## The stream's errors -/

/-- **An error of the stream** (`Recv`'s, `Send`'s; persistent): a typed error (the gRPC status
error or a context error grpc returns), in an error tree for every pointer target as `errors.Is`
needs it (`errors.errorIsTree`; `errors.TreeTyped` of a target that is `nil` or a pointer error,
the server's `ptrTarget`). (pinE grpcerr, 2026-12-16, #94) The tree is the error alone (`Eq err`:
a leaf), so that the methods its walk claims (`Is`, `Unwrap`) are the error's own, of the type a
statement fixes beside it (`srvStreamErrTy`; until then a tree `S` of the producer's choice, whose
nodes no type fact reaches). True of every producer: the errors of grpc's streams in the model are
leaves (`*status.Error`, `*errors.errorString`, the model's `connectionError`: none has `Unwrap`,
`models/grpc/internal/status/status.go:207-229`, go1.27.3 `src/errors/errors.go:69-75`,
`models/grpc/model_transport.go:108-116`), and so are the client's (`clientErr`'s
`errors.isLeafError`). Consumers read the former shape through `streamErr_tree`. -/
def streamErr (err : GoInterface) : IProp GF :=
  iprop(⌜context.isTypedErr err⌝ ∗
    □ ∀ target : GoInterface, ∃ (M : GoInterfaceOk → Prop),
      _root_.Perennial.errors.errorIsTree (GF := GF) (Eq err) M target ∗
      ⌜(∀ tii, target = GoInterface.ok tii → _root_.Perennial.errors.IsPointerError tii) →
        _root_.Perennial.errors.TreeTyped (Eq err) target⌝)

instance streamErr_persistent (err : GoInterface) : Persistent (streamErr (GF := GF) err) := by
  unfold streamErr; infer_instance

/-- A stream error's tree, in the form `errors.Is`'s specs take: some tree `S` holding `err`. -/
theorem streamErr_tree (err : GoInterface) :
    streamErr (GF := GF) err ⊢ iprop(⌜context.isTypedErr err⌝ ∗
      □ ∀ target : GoInterface, ∃ (S : GoInterface → Prop) (M : GoInterfaceOk → Prop),
        _root_.Perennial.errors.errorIsTree (GF := GF) S M target ∗
        ⌜S err ∧ ((∀ tii, target = GoInterface.ok tii → _root_.Perennial.errors.IsPointerError tii) →
          _root_.Perennial.errors.TreeTyped S target)⌝) := by
  unfold streamErr
  iintro ⟨%Hty, #Ht⟩
  isplitr
  · ipureintro; exact Hty
  iintro !> %target
  ihave ⟨%M, #Htree, %HT⟩ := Ht $$ %target
  iexists (Eq err), M
  iframe Htree
  ipureintro; exact ⟨rfl, HT⟩

/-- **An error of the client's end** (persistent): a non-nil stream error that is a client error
(`clientErr`: a leaf, possibly an `EtcdError`) grpc's `status` accepts (`statusErrOk`): a gRPC status
error, a context error, or `io.EOF` (a `SendMsg` on a stream the server ended), as the unary
attempt's errors (`grpcInvokerOk`). Since k8s 7e-1 (2026-11-10, approved by etcd-grove-81) its
dynamic type is one of `clientErrTys` (through `clientErr`), with the bounds `grpcInvokerOk` names:
no dial option beyond `GrpcDialOpt`'s, per-RPC credentials that return no error, no retry policy.

Since k8s 7f-5 (T-CE, approved by etcd-grove-81 2026-11-16) the error is no caller's `errors.New` value
(`errCellOk`: if it is an `*errors.errorString`, it is `io.EOF`'s or `context.Canceled`'s, its cell
holding `"EOF"` or `"context canceled"`), as the unary attempt's (`grpcInvokerOk`, D37), from the same
grpc code (v1.84, `stream.go`): `clientStream`'s `SendMsg`, `RecvMsg` and `CloseSend` return what
`withRetry` returns, `toRPCErr(op(...))` once committed (`:939`), an attempt's error, which is
`io.EOF` (`:1254`, `:1298`), a status error (`status.Errorf`, `:1065`, `:1090`; `prepareMsg`'s, `encode`/`compress`'s) or
`toRPCErr`'s (`:1301`), or a retry's (`newAttemptLocked`: `toRPCErr(ctx.Err())`,
`ErrClientConnClosing`; `shouldRetry` with no retry policy returns the attempt's error);
`newClientStream`'s errors are status errors or `toRPCErr`'s (`:359-552`, `waitForResolvedAddrs`:
`status.FromContextError`, `ErrClientConnClosing`); `toRPCErr` (`rpc_util.go:1133-1157`) passes only
`nil` and `io.EOF` through and turns `context.Canceled`/`DeadlineExceeded` into status errors.
etcd's stream interceptor (`retry_interceptor.go`, `withMax(0)`: no retrying stream) adds only
`getToken`'s errors, the unary `Authenticate`'s (which carry `errCellOk`). Checked by
`examples/k8s/etcd3`'s `TestStreamErrorCells` (Watch and LeaseKeepAlive streams' `NewStream`, `Send`,
`Recv`, `CloseSend` errors under partitions, cancellations, deadlines, stopped members and a closed
client: only `*status.Error` and `io.EOF`'s value; 20 runs).

Since grpc-trusted-T (T5, 2026-11-24) it takes a refinement `E` of the error (`□ E err`; default
`True`, every statement before T5): `ClientConn.NewStream` gives the stream's errors grpc's own shape
(`grpcErrShape`) on a connection with no stream interceptor, and nothing more with one (etcd's adds
its token refresh's errors). -/
def cliStreamErr (err : GoInterface) (E : GoInterface → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(⌜err ≠ GoInterface.nil ∧ clientErr err⌝ ∗ go_etcd_io.etcd.cache.v3.statusErrOk err ∗
    go_etcd_io.etcd.cache.v3.errCellOk err ∗ streamErr err ∗ □ E err)

instance cliStreamErr_persistent (err : GoInterface) (E : GoInterface → IProp GF) :
    Persistent (cliStreamErr (GF := GF) err E) := by
  unfold cliStreamErr; infer_instance

/-- **grpc's own error shape** (persistent; grpc-trusted-T, T5, 2026-11-24): a status error
(`hasGRPCStatus`: grpc's `*status.Error`) or `io.EOF`'s value (`eofIs`). What every error of grpc's
`clientStream` is (the paths above, `toRPCErr`); a stream interceptor may return others (etcd's
returns its token refresh's, an `rpctypes.EtcdError` among them), so a stream's errors have it only on
a connection with no stream interceptor (`ClientConn.NewStream`'s `streamErrShape`).
(pinE grpcerr, 2026-12-16, #94) Each case with its dynamic type, stated as the value (so that the
methods `cliStreamErr` claims of the error, `statusErrOk`'s `Error` and `Is` and `streamErr`'s tree,
are that type's): the status error is a `*status.Error` (in the model, and in grpc-go v1.84.0, the only
type with `GRPCStatus() *Status`, `models/grpc/internal/status/status.go:216`; `(*Status).Err` returns
`&Error{…}`, `:125-130`), `io.EOF`'s value an `*errors.errorString` (go1.27.3 `src/io/io.go:44`,
`errors.New`, `src/errors/errors.go:64-66`). -/
def grpcErrShape (err : GoInterface) : IProp GF :=
  iprop((∃ l : Loc, ⌜err = interface.mkOk
      (go.GoType.PointerType google_golang_org.grpc.internal.status.Error.ty) #l ∧
      go_etcd_io.etcd.cache.v3.hasGRPCStatus err⌝) ∨
    ((∃ l : Loc, ⌜err = interface.mkOk
      (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #l⌝) ∗ eofIs err))

instance grpcErrShape_persistent (err : GoInterface) : Persistent (grpcErrShape (GF := GF) err) := by
  unfold grpcErrShape; infer_instance

/-- grpc's error shape without the types: a status error or `io.EOF`'s value. -/
theorem grpcErrShape_old (err : GoInterface) :
    grpcErrShape (GF := GF) err ⊢ iprop(⌜go_etcd_io.etcd.cache.v3.hasGRPCStatus err⌝ ∨ eofIs err) := by
  unfold grpcErrShape
  iintro (⟨%l, %h⟩ | ⟨-, #He⟩)
  · ileft; ipureintro; exact h.2
  · iright; iexact He

/-- **The errors of a stream on a connection with the options `d`** (grpc-trusted-T, T5): grpc's own
shape (`grpcErrShape`) with no stream interceptor; nothing more with one. -/
def streamErrShape (d : GrpcConnOpts) (err : GoInterface) : IProp GF :=
  match d.streamIc with
  | none => grpcErrShape err
  | some _ => iprop(True)

instance streamErrShape_persistent (d : GrpcConnOpts) (err : GoInterface) :
    Persistent (streamErrShape (GF := GF) d err) := by
  unfold streamErrShape; split <;> infer_instance

/-- A stream error with a refinement is one without. -/
theorem cliStreamErr_forget (err : GoInterface) (E : GoInterface → IProp GF) :
    cliStreamErr (GF := GF) err E ⊢ cliStreamErr err := by
  unfold cliStreamErr
  iintro ⟨%h, #Hs, #Hc, #Hst, -⟩
  iframe #
  isplitr
  · ipureintro; exact h
  iintro !>
  dsimp only
  itrivial

open Iris.ProofMode in
/-- A stream error may close a client watch (`closeErrOk`). -/
theorem cliStreamErr_closeErrOk (err : GoInterface) (E : GoInterface → IProp GF := fun _ => iprop(True)) :
    cliStreamErr (GF := GF) err E ⊢ closeErrOk err := by
  unfold cliStreamErr
  iintro ⟨%h, #Hs, #Hc, -⟩
  ihave %hp := errPtrOk_of_cell err $$ Hc
  iapply (closeErrOk_intro err ⟨fun _ => h.2, hp⟩) $$ Hs

namespace client

/-- **`io.EOF` is a client error grpc's `status` accepts** (a package fact of `io`, persistent): a
leaf error (`errors.New("EOF")`) whose `Error()` returns. (Moved here from the client's
`InvWatch.lean` on 2026-10-18, for the lessor's keep-alive loop.) -/
def eofOk : IProp GF :=
  iprop(□ ∀ err : GoInterface, eofIs err -∗ ⌜err ≠ GoInterface.nil ∧ clientErr err⌝ ∗
    go_etcd_io.etcd.cache.v3.statusErrOk err)

instance eofOk_persistent : Persistent (eofOk (GF := GF)) := by
  unfold eofOk; infer_instance

end client

/-- A message `l` of the Go type `T` passed as `any` (grpc's `SendMsg(m any)`, `RecvMsg(m any)`). -/
abbrev msgAny (T : go.GoType) (l : Loc) : GoInterface :=
  interface.mkOk (go.GoType.PointerType T) #l

/-! ## The server end -/

/-- **A server stream's receive error is not `io.EOF`** (persistent; grpc-trusted-T, T12, 2026-11-25;
interim, retired with the stream contract by S3's proofs over the model): no value `io.EOF` holds is
`err`. grpc's `serverStream.RecvMsg` returns `io.EOF` only at the client's end of the up queue (its
`EOF` arm, with `upClosed`): grpc-go v1.84 and the model (`models/grpc/stream.go`, `serverStream.RecvMsg`:
`recv`'s `io.EOF` is returned only from the stream's reader, which the transport gives it only for the
client's END_STREAM, `model_transport.go`'s `frameClose`; every other end of the stream is a
context status (a connection's failure included, since 2026-12-16, as grpc-go's `Close` cancels) or `io.ErrUnexpectedEOF` (a message cut short), each a value of
another type than `io.EOF`, mostly made a status by `toRPCErr` (the internal second read of a
non-client-streaming method returns its error unconverted, and maps `io.EOF` to `nil`); real grpc-go
v1.84 queues `io.EOF` only on END_STREAM, `http2_server.go` `operateHeaders`, `handleData`). So a
handler's `err == io.EOF` tells the two arms apart. Of `Server.Serve`'s transport only:
`Server.ServeHTTP`'s returns `io.EOF` at the end of `net/http`'s request body. Review:
`notes/axiom-review/grpc-driver-interim.md`, T12. -/
def srvNotEof (err : GoInterface) : IProp GF :=
  iprop(□ ∀ e : GoInterface, eofIs e -∗ ⌜err ≠ e⌝)

instance srvNotEof_persistent (err : GoInterface) : Persistent (srvNotEof (GF := GF) err) := by
  unfold srvNotEof; infer_instance

/-- **A raw server stream is a pointer** (k8s 7f-4, T-c; strengthened by Addendum T-g, Q1): its dynamic
type is a pointer type and its value a location, so that the stream is a comparable map key (Go's
`==` on two such interface values compares the types, then the pointers). Go stores a
pointer-typed dynamic value directly in the interface's data word
(`examples/premisefix/streamctx` `TestRawStreamKey`). -/
def rawStreamKey (si : GoInterfaceOk) : Prop :=
  ∃ (t' : go.GoType) (ls : Loc), si = interface.mk (go.GoType.PointerType t') #ls

/-- **The server end of a stream, raw** (persistent): grpc's `ServerStream` `st` the runtime
passes to a stream handler. `RecvMsg(&out)` into an owned message (`Req.own out`) decodes the next
request into it (`Req.recv out m`, owned) with the client's content `Up i m` for its position `i`
(the receiver's token grown), or returns `io.EOF` once the client closed the up queue after the
requests received (`upClosed`), or another error (`out` back owned, the receiver's token not: below), a status error
(`statusErrOk`: grpc's `serverStream.RecvMsg` returns `io.EOF` or `toRPCErr`'s, a `*status.Error`;
premise fixes 7, `examples/premisefix/ctxvalue` `TestRealStreamErrors`); `SendMsg(&l)` of a message
`Rep.send l m` (given back) with the handler's content `Dn j m` for its position `j` grows the
sender's token, or fails, the message delivered or not (the token at the old or the new list),
with an error grpc's `status` accepts (`statusErrOk`; prove-grpcext, 2026-11-20, for
`v3rpc.isClientCtxErr`'s premise: grpc v1.84.0 `stream.go:1808-1860`, `serverStream.SendMsg` returns
`prepareMsg`'s errors, `encode`'s and `compress`'s `status.Errorf`, `status.Errorf(codes.ResourceExhausted,
...)` for an oversized message, or `toRPCErr` of the transport's `Write` error, which passes `io.EOF`
through and turns the rest into `*status.Error`s, as for `RecvMsg`; grpc-prometheus's
`monitoredServerStream.SendMsg` returns the wrapped stream's error unchanged);
`Context()` returns the run's context `ci` (`isContext ci cd`, `grpcRunCtx ci`).
(k8s 7f-4, T-c, T-g) It is a pointer (`rawStreamKey`: a pointer type, its value a location), so that it is a comparable map
key (etcd's `monitorLeader` keys a map by it): grpc passes a `*serverStream` (`server.go`
`processStreamingRPC`), grpc-prometheus's interceptor a `*monitoredServerStream`
(go-grpc-middleware v2.3.4 `interceptors/server.go:36`), through `Serve` (grpc-go's `ServeHTTP` also reaches
`processStreamingRPC`, but is stuck in the model, and its peer is not `peer.peerHeld`'s) and with otelgrpc's stats handler, which does not wrap the stream; grpc's only
wrapper hook is the xDS-internal stream wrapper (`xdsFilterWrapperOption`, grpc v1.84.0 `server.go:666-672,
1433-1436`), which only the xDS server sets, never etcd. (k8s 7f-4, T-a) `ci`'s library values and its
span also in the chain form (`context.libCtxOkC`, `trace.spanCtxOkC`), which `WithCancel` carries to a
child (`ctxValueFrom`): grpc's run context is a chain of `*valueCtx` links (`NewIncomingContext`,
`peer.NewContext`, grpc's internal keys, otelgrpc's `ContextWithSpan`) over the transport's
`WithCancel`/`WithTimeout` of `Background()`, which `context.value()` walks. (Revision 1, m1) Of
etcd's configuration: the server's options are etcd's own (`v3rpc/grpc.go`), with no
`GRPCAdditionalServerOptions` (`server/embed/etcd.go:789`, appended by `v3rpc.Server`) adding stream
interceptors or stats handlers, as in the etcd binary (`etcdmain` never sets it): such an option
could wrap the stream in a non-pointer value or store values at grpc's or otel's keys. (k8s 7f-4,
Addendum T-h0) `ci` holds nothing at net/http's keys (`http.netCtxOkC`, the chain form:
`httptrace`'s `clientEventContextKey{}`, `nettrace.TraceKey{}`, `nettrace.LookupIPAltResolverKey{}`,
which a `*http.Transport` reads of a request's context): those keys are unexported types of the
standard library, stored only by `httptrace.WithClientTrace`, by `net`'s tests, and by `net`'s
`Dialer.DialContext` on a context it derives internally (go1.27.3 `net/dial.go:539`, never the
caller's), which neither grpc's server, otelgrpc's stats handler nor etcd's interceptors call; the run context's
chain holds only grpc's, otel's and the transport's links (`TestRunCtxChain`). (k8s 7f-4, Addendum
T-k) `ci`'s causes are context errors (`v3rpc.ctxCauseOk ci`, a part of `grpcRunCtx ci`). (pinE
grpcerr, 2026-12-16, #94) The error of a failed `RecvMsg` or `SendMsg` is of one of `srvStreamErrTy`'s
dynamic types (a `*status.Error`, an `*errors.errorString`, the model's `connectionError`), stated
first in the arm: grpc's `*serverStream`'s errors (`srvStreamErrTy` has the model's file:line); a
failed `SendMsg`'s is a `*status.Error` (`srvSendErrTy`, #101 item 7, 2026-12-21);
`srvRawStreamIs_old` gives the arms without it. (#101 item 7, 2026-12-21, approved by coordinator-E,
#101 7911565260) `ci` holds nothing at etcd's `traceutil.TraceKey{}`, in the chain form
(`context.ctxValue ci traceutil.traceKeyVal (· = nil)`): what `grpcRunCtx ci` already says at `ci` of
every key of a `go.etcd.io/etcd/...` named type, in the form `context.value()` walks, so that etcd's
stream interceptor's `WithCancel` child carries it (`v3rpc.wrapperTrace`); grpc, its transport and
otelgrpc build the run context (grpc-go v1.84.0 `internal/transport/http2_server.go:544,1519`,
`server.go:1072-1075,1306,1429,1538-1590`) and none stores under that key (etcd stores one only after
the handler starts); `TestRunCtxChain` and `TestRunCtxChainEtcdInterceptor` check `Value(TraceKey{})`
is `nil` at a real handler's context, raw and through etcd's stream interceptor
(`srvRawStreamIs_trace` gives it).

**No receive after an error** (d4-deccx, 2026-12-22): a `RecvMsg` that fails with anything but `io.EOF`
does not give the receiver's token back; until then it did, which was false of grpc-go (`examples/
axiomcx/deccx`, `TestServerStreamRecvAgain`). For a message over `MaxRecvMsgSize`, `parser.recvMsg`
(grpc-go v1.84.0 `rpc_util.go:797`) returns its error after reading the 5-byte header only, so the next
receive parses the body, bytes the peer chose, as a header and a message. After an error found once the
message is read (its payload format, its unmarshaling: `rpc_util.go:952,1064`) the next receive is at a
message boundary, but the failed message is consumed, so a token at `L` would give the next one the
wrong position. grpc's interface says the stream is aborted (`stream.go:1706-1708`). After `io.EOF` the
token stays: the end is sticky (`internal/transport/transport.go:240,465`), so every later receive
returns `io.EOF` (`TestServerRecvAfterEOF`). The token being exclusive, two goroutines cannot receive at once, which grpc forbids
(`stream.go:1710-1712`). `notes/axiom-review/grpc-dec-reuse.md`. -/
def srvRawStreamIs (st : GoInterface) (γ : StreamNames) (Req Rep : StreamMsg GF)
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
            Req.own out ∗ srvNotEof err) }}) ∗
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

instance srvRawStreamIs_persistent (st : GoInterface) (γ : StreamNames) (Req Rep : StreamMsg GF)
    (Up : Nat → Req.M → IProp GF) (Dn : Nat → Rep.M → IProp GF) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) :
    Persistent (srvRawStreamIs st γ Req Rep Up Dn ci cd) := by
  unfold srvRawStreamIs; infer_instance

/-- **The raw server end without its errors' types** (pinE grpcerr): `srvRawStreamIs`'s body with
the `RecvMsg`/`SendMsg` error arms before the type fact (`srvStreamErrTy`), what its consumers read. -/
theorem srvRawStreamIs_old (st : GoInterface) (γ : StreamNames) (Req Rep : StreamMsg GF)
    (Up : Nat → Req.M → IProp GF) (Dn : Nat → Rep.M → IProp GF) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) :
    srvRawStreamIs st γ Req Rep Up Dn ci cd ⊢
  iprop(∃ si : GoInterfaceOk, ⌜st = GoInterface.ok si⌝ ∗ ⌜rawStreamKey si⌝ ∗
    □ (∀ (L : List Req.M) (out : Loc),
      {{ srvRecvTok (Req := Req) γ L ∗ Req.own out }}
        (App (Val #(methods si.ty go!"RecvMsg" si.v)) (Val #(msgAny Req.ty out)))
      {{ (err : GoInterface), RET #err;
          (⌜err = GoInterface.nil⌝ ∗ ∃ m : Req.M, Req.recv out m ∗ Up L.length m ∗
            srvRecvTok (Req := Req) γ (L ++ [m])) ∨
          (eofIs err ∗ ⌜err ≠ GoInterface.nil⌝ ∗ srvRecvTok (Req := Req) γ L ∗
            upClosed (Req := Req) γ L ∗ Req.own out) ∨
          (⌜err ≠ GoInterface.nil⌝ ∗ streamErr err ∗ go_etcd_io.etcd.cache.v3.statusErrOk err ∗
            Req.own out ∗ srvNotEof err) }}) ∗
    □ (∀ (L : List Rep.M) (l : Loc) (m : Rep.M),
      {{ srvSendTok (Rep := Rep) γ L ∗ Rep.send l m ∗ Dn L.length m }}
        (App (Val #(methods si.ty go!"SendMsg" si.v)) (Val #(msgAny Rep.ty l)))
      {{ (err : GoInterface), RET #err; Rep.send l m ∗
          ((⌜err = GoInterface.nil⌝ ∗ srvSendTok (Rep := Rep) γ (L ++ [m])) ∨
          (⌜err ≠ GoInterface.nil⌝ ∗ streamErr err ∗ go_etcd_io.etcd.cache.v3.statusErrOk err ∗
            ∃ L' : List Rep.M, ⌜L' = L ∨ L' = L ++ [m]⌝ ∗ srvSendTok (Rep := Rep) γ L')) }}) ∗
    □ ({{ True }} (App (Val #(methods si.ty go!"Context" si.v)) (Val #()))
      {{ RET #(GoInterface.ok ci); True }}) ∗
    context.isContext ci cd ∗ grpcRunCtx ci ∗ context.libCtxOkC ci ∗ trace.spanCtxOkC ci ∗
    http.netCtxOkC ci) := by
  iintro #H
  iunfold srvRawStreamIs at H
  icases H with ⟨%si, %Hst, %Hk, #HRecv, #HSend, #HCtx, #H1, #H2, #H3, #H4, #H5, -⟩
  iexists si
  isplitr
  · ipureintro; exact Hst
  isplitr
  · ipureintro; exact Hk
  iframe H1 H2 H3 H4 H5 HCtx
  isplitr
  · iintro !> %L %out !> %Φ Hpre HΦ
    iapply HRecv $$ %L %out Hpre
    inext
    iintro %err Hout
    iapply HΦ
    icases Hout with (H1 | H2 | ⟨-, H3⟩)
    · ileft; iexact H1
    · iright; ileft; iexact H2
    · iright; iright; iexact H3
  · iintro !> %L %l %m !> %Φ Hpre HΦ
    iapply HSend $$ %L %l %m Hpre
    inext
    iintro %err ⟨Hsend, Hout⟩
    iapply HΦ
    iframe Hsend
    icases Hout with (H1 | ⟨-, H2⟩)
    · ileft; iexact H1
    · iright; iexact H2

/-- **grpc's run context holds nothing at etcd's `TraceKey{}`, in the chain form** (`srvRawStreamIs`'s
last conjunct, #101 item 7): what a `WithCancel` child of `ci` carries (`ctxValueFrom`). -/
theorem srvRawStreamIs_trace (st : GoInterface) (γ : StreamNames) (Req Rep : StreamMsg GF)
    (Up : Nat → Req.M → IProp GF) (Dn : Nat → Rep.M → IProp GF) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) :
    srvRawStreamIs st γ Req Rep Up Dn ci cd ⊢
      _root_.Perennial.context.ctxValue ci traceutil.traceKeyVal (· = GoInterface.nil) := by
  iintro #H
  iunfold srvRawStreamIs at H
  icases H with ⟨%si, -, -, -, -, -, -, -, -, -, -, #Ht⟩
  iexact Ht

/-- **A run's context carries no trace** (`traceutil.ctxTraceIs ci none`, what `v3rpc.srvCall`
needs, unit P1b): `TraceKey` is a type of etcd's packages, under which the server's runtime sets no
value (`grpcRunCtx`, part of the trusted runtime). (Moved here from `client/v3/Results.lean`, #101
item 7, for `srvRawStreamIsW_of_raw`.) -/
theorem ctxTraceIs_none_of_runCtx (ci : GoInterfaceOk) :
    grpcRunCtx (GF := GF) ci ⊢ traceutil.ctxTraceIs ci none := by
  iintro #H
  iunfold grpcRunCtx at H
  icases H with ⟨#H, -⟩
  unfold traceutil.ctxTraceIs
  iintro !> %Φ HΦ
  simp only [traceutil.traceKeyVal, go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty]
  iapply H
  · ipureintro
    exact ⟨go!"pkg/v3/traceutil.TraceKey", rfl⟩
  inext
  iapply HΦ
  ipureintro
  left; rfl

/-- **The server end of a stream, raw, with a weak context** (persistent; k8s 7f-4, item 7; not
trusted: a definition, with the law `srvRawStreamIsW_of_raw` from grpc's raw end): `srvRawStreamIs`'s
`RecvMsg`, `SendMsg` and `Context` clauses, with the context `ci` a handler's weak one
(`srvCtxWeak ci cd`: its `Err()` any value before `Done`, a context error or etcd's no-leader error
after) whose library values and span are well formed (`context.libCtxOk ci`, `trace.spanCtxOk ci`)
and which holds nothing at net/http's keys (`http.netCtxOkC ci`, the chain form, which a
`WithTimeout` child keeps; Addendum T-h0) and whose causes are context errors or etcd's no-leader
error (`v3rpc.ctxCauseOk ci`; Addendum T-k) and which carries no trace (`traceutil.ctxTraceIs ci none`,
what `EtcdServer.RangeStream` takes; #101 item 7):
what etcd's stream interceptor passes its handler when the client requires a leader (a
`serverStreamWithCtx` over the stream, its `Context()` a `cancellableContext`), and what the
generated handler and the stream handlers take (`srvStreamIs_of_raw`, `grpcStreamHandlerOk`). -/
def srvRawStreamIsW (st : GoInterface) (γ : StreamNames) (Req Rep : StreamMsg GF)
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
            Req.own out ∗ srvNotEof err) }}) ∗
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

instance srvRawStreamIsW_persistent (st : GoInterface) (γ : StreamNames) (Req Rep : StreamMsg GF)
    (Up : Nat → Req.M → IProp GF) (Dn : Nat → Rep.M → IProp GF) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) :
    Persistent (srvRawStreamIsW st γ Req Rep Up Dn ci cd) := by
  unfold srvRawStreamIsW; infer_instance

/-- **grpc's raw server end is one with a weak context** (k8s 7f-4, item 7): `isContext` is a weak
context (`srvCtxWeak_of_isContext`), and grpc's run context's library values and span are well
formed (`grpcRunCtx`). -/
theorem srvRawStreamIsW_of_raw (st : GoInterface) (γ : StreamNames) (Req Rep : StreamMsg GF)
    (Up : Nat → Req.M → IProp GF) (Dn : Nat → Rep.M → IProp GF) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) :
    srvRawStreamIs st γ Req Rep Up Dn ci cd ⊢ srvRawStreamIsW st γ Req Rep Up Dn ci cd := by
  iintro #H
  iunfold srvRawStreamIs at H
  icases H with ⟨%si, %Hst, -, #HRecv, #HSend, #HCtx, #Hctx, #Hrc, -, -, #Hnet, -⟩
  ihave #Htr := ctxTraceIs_none_of_runCtx ci $$ Hrc
  ihave #Hw := srvCtxWeak_of_isContext ci cd $$ Hctx
  ihave #Hl := libCtxOk_of_runCtx ci $$ Hrc
  ihave #Hs := spanCtxOk_of_runCtx ci $$ Hrc
  ihave #Hcause := ctxCauseOk_of_runCtx ci $$ Hrc
  iunfold srvRawStreamIsW
  iexists si
  isplitr
  · ipureintro; exact Hst
  isplitr
  · iintro !> %L %out !> %Φ Hpre HΦ
    iapply HRecv $$ %L %out Hpre
    inext
    iintro %err Hout
    iapply HΦ
    icases Hout with (H1 | H2 | ⟨-, H3⟩)
    · ileft; iexact H1
    · iright; ileft; iexact H2
    · iright; iright; iexact H3
  iframe #

/-- **The server end of a stream, as the generated handler wraps it** (persistent; unit W-S's
interface, `notes/grpc-stream-spec.md` §2a): the interface value `st` (the generated
`Watch_WatchServer`, grpc's `BidiStreamingServer[Req, Res]` holding a
`*GenericServerStream[Req, Res]`), whose `Recv()` returns the next request (`Req.recv`, owned)
with the client's content `Up i m` and the receiver's token grown, or `io.EOF` once the client
closed the up queue after the requests received (`upClosed`), or another error, a status error
(`statusErrOk`, the raw end's), after which there is no receiver's token (as the raw end's); whose `Send(l)` of
a message `Rep.send l m` with the handler's content `Dn j m` for its position `j` grows the
sender's token (or fails, the message delivered or not: the token at the old or the new list);
and whose `Context()` returns the run's context `ci`, a weak one (`srvCtxWeak ci cd`, k8s 7f-4 item
7: etcd's stream interceptor may pass a `cancellableContext`) with its library values and span well
formed (`context.libCtxOk ci`, `trace.spanCtxOk ci`), nothing at net/http's keys in the chain form
(`http.netCtxOkC ci`, the raw end's) and its causes context errors or etcd's no-leader error
(`v3rpc.ctxCauseOk ci`, Addendum T-k) and no trace (`traceutil.ctxTraceIs ci none`, #101 item 7).
Derived from the raw end with a weak context
(`srvStreamIs_of_raw`, over `srvRawStreamIsW`). -/
def srvStreamIs (st : GoInterface) (γ : StreamNames) (Req Rep : StreamMsg GF)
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
            srvNotEof err) }}) ∗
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

instance srvStreamIs_persistent (st : GoInterface) (γ : StreamNames) (Req Rep : StreamMsg GF)
    (Up : Nat → Req.M → IProp GF) (Dn : Nat → Rep.M → IProp GF) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) :
    Persistent (srvStreamIs st γ Req Rep Up Dn ci cd) := by
  unfold srvStreamIs; infer_instance

/-- **The handler's context carries no trace** (`srvStreamIs`'s last conjunct, #101 item 7): what
`EtcdServer.RangeStream`'s `traceutil.ctxTraceIs` premise takes. -/
theorem ctxTraceIs_of_srvStreamIs (st : GoInterface) (γ : StreamNames) (Req Rep : StreamMsg GF)
    (Up : Nat → Req.M → IProp GF) (Dn : Nat → Rep.M → IProp GF) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) :
    srvStreamIs st γ Req Rep Up Dn ci cd ⊢ traceutil.ctxTraceIs ci none := by
  iintro #H
  iunfold srvStreamIs at H
  icases H with ⟨%si, -, -, -, -, -, -, -, -, -, #Ht⟩
  iexact Ht

/-! ## The client end -/

/-- **The client end of a stream, raw** (persistent): grpc's `ClientStream` `cs` that
`ClientConn.NewStream` returns. `SendMsg(&l)` of a request `Req.send l m` (given back; its
encoding below `grpcMsgMax`, `Req.wireLen`: grpc marshals before it checks a size) with the
client's content `Up i m` for its position `i` grows the sender's token, or fails, the request
delivered or not (the token at the old or the new list); `RecvMsg(&out)` into an owned message
(`Rep.own out`) decodes the next response into it (`Rep.recv out m`) with the server's content
`Dn j m` for its position `j`, or returns `io.EOF` once the server's handler returned after the
responses received (`downClosed`), or another error (`out` back owned, the receiver's token not: below);
`CloseSend()` closes the
up queue after the requests sent (`upClosed`); `Context()` returns the stream's context, of the
descriptor `cd` (derived from the caller's: done when it is, or when the stream ends).

The responses' content is indexed by the dispatch, the address and the metadata (`Dn a md`), which
the client learns with each response (`streamDispIs γ a md`, with `Md a md`, the call's family of
dispatches), since a transparent retry before the stream is committed recomputes the head and its
per-RPC credentials and may re-pick the address. A bare `io.EOF` with no handler run (a refused first
attempt whose replay's write fails, grpc/grpc-go#9443) is in the last arm (`cliStreamErr`), so
`downClosed` is claimed only by the second arm, which an implementation chooses only when the handler
returned.

`SendMsg`, `RecvMsg` and `CloseSend` are each given a resource `R` of the connection's family (`Ok R`,
`grpcConn`'s) and give it back: until the stream is committed (`stream.go:778`), a failed operation is
retried transparently (`stream.go:800-819`) by a new attempt whose transport stream calls the per-RPC
credentials synchronously, on the caller's goroutine (`models/grpc/model_transport.go:242,277-345`).
`Context()` makes no attempt. (#94 pinS, 2026-12-16) `Cx` refines the dynamic type of the context
`Context()` returns (`True` by default; grpc's streamer states `cliStreamCtxTy`, `InvGrpcStreamer.lean`);
`cliStreamIs_forgetCx` drops it.

**No receive after an error** (d4-deccx, 2026-12-22), as `srvRawStreamIs`'s: a `RecvMsg` that fails with
anything but `io.EOF` does not give the receiver's token back; until then it did, at a list extending the
old one, which was false of grpc-go (`examples/axiomcx/deccx`, `TestClientStreamRecvAgain`): over
`MaxCallRecvMsgSize` the next receive parses the refused response's body as a message (v1.84.0
`rpc_util.go:797`), and grpc's interface says the stream is aborted (`stream.go:141-144`). After the
stream's end (`io.EOF` with `downClosed`) the token stays: the transport's end is sticky
(`internal/transport/transport.go:240,465`) and the stream's status stays OK (`stream.go:1290-1298`), so
every later receive returns `io.EOF` (`TestClientRecvAfterEOF`). The bare `io.EOF` of a failed replay
(above) is an error here, and gives no token. -/
def cliStreamIs (cs : GoInterface) (γ : StreamNames) (Req Rep : StreamMsg GF)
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
          (cliStreamErr err E ∗ Rep.own out)) }}) ∗
    □ (∀ (L : List Req.M) (R : IProp GF),
      {{ ⌜Ok R⌝ ∗ R ∗ cliSendTok (Req := Req) γ L }}
        (App (Val #(methods ci.ty go!"CloseSend" ci.v)) (Val #()))
      {{ (err : GoInterface), RET #err; R ∗ upClosed (Req := Req) γ L ∗
          (⌜err = GoInterface.nil⌝ ∨ cliStreamErr err E) }}) ∗
    □ ({{ True }} (App (Val #(methods ci.ty go!"Context" ci.v)) (Val #()))
      {{ (cx : GoInterfaceOk), RET #(GoInterface.ok cx); ⌜Cx cx⌝ ∗ context.isContext cx cd }}))

instance cliStreamIs_persistent (cs : GoInterface) (γ : StreamNames) (Req Rep : StreamMsg GF)
    (Up : Nat → Req.M → IProp GF) (Md : GoString → GrpcMd → IProp GF)
    (Dn : GoString → GrpcMd → Nat → Rep.M → IProp GF)
    (cd : context.ContextDesc (IProp GF)) (Ok : IProp GF → Prop) (E : GoInterface → IProp GF)
    (Cx : GoInterfaceOk → Prop) :
    Persistent (cliStreamIs cs γ Req Rep Up Md Dn cd Ok E Cx) := by
  unfold cliStreamIs; infer_instance

omit [_root_.Perennial.context.Assumptions] in
/-- **The context type of a client end, forgotten** (#94 pinS): `cliStreamIs` with any refinement `Cx`
of its `Context()`'s dynamic type is one with none. -/
theorem cliStreamIs_forgetCx (cs : GoInterface) (γ : StreamNames) (Req Rep : StreamMsg GF)
    (Up : Nat → Req.M → IProp GF) (Md : GoString → GrpcMd → IProp GF)
    (Dn : GoString → GrpcMd → Nat → Rep.M → IProp GF)
    (cd : context.ContextDesc (IProp GF)) (Ok : IProp GF → Prop) (E : GoInterface → IProp GF)
    (Cx : GoInterfaceOk → Prop) :
    cliStreamIs cs γ Req Rep Up Md Dn cd Ok E Cx ⊢ cliStreamIs cs γ Req Rep Up Md Dn cd Ok E := by
  iintro Hcs
  unfold cliStreamIs
  icases Hcs with ⟨%ci, %Hci, #Hs, #Hr, #Hc, #Hx⟩
  iexists ci
  isplitr
  · ipureintro; exact Hci
  iframe Hs Hr Hc
  iintro !> %Φ !> - HΦ
  iapply Hx $$ []
  · itrivial
  inext
  iintro %cx ⟨-, Hcx⟩
  iapply HΦ
  isplitr
  · ipureintro; trivial
  iexact Hcx

/-- **The client end of a bidirectional stream, as the generated stub wraps it** (persistent):
the interface value `cs` (grpc's `BidiStreamingClient[Req, Res]`, the generated
`Watch_WatchClient`, holding a `*GenericClientStream[Req, Res]`): `Send(l)` is `SendMsg`'s,
`Recv()` allocates the response and returns it (`Rep.recv resp m` for a fresh `resp`, with the
server's content) or `nil` and the error, `CloseSend()` and `Context()` the raw end's. Derived
from the raw end (`cliBidiStreamIs_of_raw`). The dispatch family `Md` and the content `Dn` indexed by
the dispatch, as `cliStreamIs`'s (phase 7's switch, SW1, R2). -/
def cliBidiStreamIs (cs : GoInterface) (γ : StreamNames) (Req Rep : StreamMsg GF)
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
          (⌜resp = null⌝ ∗ cliStreamErr err E)) }}) ∗
    □ (∀ (L : List Req.M) (R : IProp GF),
      {{ ⌜Ok R⌝ ∗ R ∗ cliSendTok (Req := Req) γ L }}
        (App (Val #(methods ci.ty go!"CloseSend" ci.v)) (Val #()))
      {{ (err : GoInterface), RET #err; R ∗ upClosed (Req := Req) γ L ∗
          (⌜err = GoInterface.nil⌝ ∨ cliStreamErr err E) }}) ∗
    □ ({{ True }} (App (Val #(methods ci.ty go!"Context" ci.v)) (Val #()))
      {{ (cx : GoInterfaceOk), RET #(GoInterface.ok cx); context.isContext cx cd }}))

instance cliBidiStreamIs_persistent (cs : GoInterface) (γ : StreamNames) (Req Rep : StreamMsg GF)
    (Up : Nat → Req.M → IProp GF) (Md : GoString → GrpcMd → IProp GF)
    (Dn : GoString → GrpcMd → Nat → Rep.M → IProp GF)
    (cd : context.ContextDesc (IProp GF)) (Ok : IProp GF → Prop) (E : GoInterface → IProp GF) :
    Persistent (cliBidiStreamIs cs γ Req Rep Up Md Dn cd Ok E) := by
  unfold cliBidiStreamIs; infer_instance

/-! ## The generated wrappers over the raw ends -/

/-- **The server end the generated handler passes** (`&grpc.GenericServerStream[Req, Res]{ServerStream:
stream}`, as `BidiStreamingServer[Req, Res]`) meets the wrapped interface (`srvStreamIs`) when its
embedded stream (read-only) is a raw server end with a weak context (`srvRawStreamIsW`): `Recv` allocates the request (a fresh message the
receiver owns, `Req.own`) and receives into it, `Send` and `Context` are the raw end's
(`GenericServerStream`'s methods, axioms at the boundary). -/
theorem srvStreamIs_of_raw {Req Rep : StreamMsg GF} (V W : Type) [ZeroVal V]
    [TypedPointsto (GF := GF) V] [IntoValTyped (GF := GF) V Req.ty] [TypeRepr Req.ty V]
    [ZeroVal W] [TypeRepr Rep.ty W]
    (wp_Recv : grpc.GenericServerStream.Recv.spec (GF := GF) (hG := hG))
    (wp_Send : grpc.GenericServerStream.Send.spec (GF := GF) (hG := hG))
    (wp_Context : grpc.GenericServerStream.Context.spec (GF := GF) (hG := hG))
    (p : Loc) (st : GoInterface) (γ : StreamNames) (Up : Nat → Req.M → IProp GF)
    (Dn : Nat → Rep.M → IProp GF) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) :
    structFieldRef (google_golang_org.grpc.GenericServerStream V W) go!"ServerStream" p ↦□ st ∗
      srvRawStreamIsW st γ Req Rep Up Dn ci cd ∗ (□ ∀ l : Loc, l ↦ (zero_val V) -∗ Req.own l) ⊢
    srvStreamIs (interface.mkOk (go.GoType.PointerType
      (google_golang_org.grpc.GenericServerStream.ty Req.ty Rep.ty)) #p) γ Req Rep Up Dn ci cd := by
  iintro ⟨#Hf, #Hraw, #Hown⟩
  iunfold srvRawStreamIsW at Hraw
  icases Hraw with ⟨%si, %Hst, #HRecv, #HSend, #HCtx, #Hctx, #Hrc, #Hrs, #Hnet, #Hcause, #Htr⟩
  subst Hst
  unfold srvStreamIs
  iexists _
  isplitr
  · ipureintro; rfl
  isplitr
  · iintro !> %L %Φ !> Htok HΦ
    iapply (wp_Recv Req.ty Rep.ty V W p si Φ)
    isplitr
    · iexact Hf
    iintro %m Hm
    ihave Hm' := Hown $$ %m Hm
    iapply HRecv $$ %L %m [Htok Hm']
    · iframe
    iintro !> %err Hres
    iexists err
    isplitr
    · ipureintro; rfl
    icases Hres with (⟨%Herr, %mm, Hr, HUp, Htok⟩ | ⟨#Heof, %Hne, Htok, #Hcl, -⟩ |
      ⟨%Hne, #Hse, #Hso, -, #Hnee⟩)
    · subst Herr
      simp only [↓reduceIte]
      iapply HΦ
      ileft
      isplitr
      · ipureintro; rfl
      iexists mm
      iframe
    · simp only [Hne, ↓reduceIte]
      iapply HΦ
      iright; ileft
      iframe
      iframe #
      ipureintro; exact Hne
    · simp only [Hne, ↓reduceIte]
      iapply HΦ
      iright; iright
      iframe
      iframe #
      ipureintro; exact Hne
  isplitr
  · iintro !> %L %l %m %Φ !> ⟨Htok, Hs, HDn⟩ HΦ
    iapply (wp_Send Req.ty Rep.ty V W p si l Φ)
    isplitr
    · iexact Hf
    iapply HSend $$ %L %l %m [Htok Hs HDn]
    · iframe
    iintro !> %err ⟨-, Hres⟩
    iexists err
    isplitr
    · ipureintro; rfl
    iapply HΦ
    iexact Hres
  isplitr
  · iintro !> %Φ !> - HΦ
    iapply (wp_Context Req.ty Rep.ty V W p si Φ)
    isplitr
    · iexact Hf
    iapply HCtx $$ []
    · itrivial
    iexact HΦ
  iframe #

/-- **The client end the generated stub returns** (`&grpc.GenericClientStream[Req, Res]{ClientStream:
stream}`, as `BidiStreamingClient[Req, Res]`) meets the wrapped interface (`cliBidiStreamIs`) when
its embedded stream (read-only) is a raw client end: `Send`, `CloseSend` and `Context` are the
raw end's, `Recv` allocates the response (a fresh message the receiver owns, `Rep.own`) and
receives into it (`GenericClientStream`'s methods, axioms at the boundary). -/
theorem cliBidiStreamIs_of_raw {Req Rep : StreamMsg GF} (V W : Type) [ZeroVal W]
    [TypedPointsto (GF := GF) W] [IntoValTyped (GF := GF) W Rep.ty] [TypeRepr Rep.ty W]
    [ZeroVal V] [TypeRepr Req.ty V]
    (wp_Send : grpc.GenericClientStream.Send.spec (GF := GF) (hG := hG))
    (wp_Recv : grpc.GenericClientStream.Recv.spec (GF := GF) (hG := hG))
    (wp_CloseSend : grpc.GenericClientStream.CloseSend.spec (GF := GF) (hG := hG))
    (wp_Context : grpc.GenericClientStream.Context.spec (GF := GF) (hG := hG))
    (p : Loc) (cs : GoInterface) (γ : StreamNames) (Up : Nat → Req.M → IProp GF)
    (Md : GoString → GrpcMd → IProp GF) (Dn : GoString → GrpcMd → Nat → Rep.M → IProp GF)
    (cd : context.ContextDesc (IProp GF)) (Ok : IProp GF → Prop)
    (E : GoInterface → IProp GF := fun _ => iprop(True)) :
    structFieldRef (google_golang_org.grpc.GenericClientStream V W) go!"ClientStream" p ↦□ cs ∗
      cliStreamIs cs γ Req Rep Up Md Dn cd Ok E ∗ (□ ∀ l : Loc, l ↦ (zero_val W) -∗ Rep.own l) ⊢
    cliBidiStreamIs (interface.mkOk (go.GoType.PointerType
      (google_golang_org.grpc.GenericClientStream.ty Req.ty Rep.ty)) #p) γ Req Rep Up Md Dn cd Ok E := by
  iintro ⟨#Hf, #Hraw, #Hown⟩
  iunfold cliStreamIs at Hraw
  icases Hraw with ⟨%ci, %Hcs, #HSend, #HRecv, #HClose, #HCtx⟩
  subst Hcs
  unfold cliBidiStreamIs
  iexists _
  isplitr
  · ipureintro; rfl
  isplitr
  · iintro !> %L %l %m %R %Φ !> ⟨%HOk, HR, Htok, Hs, HUp, #Hsz⟩ HΦ
    iapply (wp_Send Req.ty Rep.ty V W p ci l Φ)
    isplitr
    · iexact Hf
    iapply HSend $$ %L %l %m %R [HR Htok Hs HUp]
    · iframe; iframe #; ipureintro; exact HOk
    iintro !> %err Hres
    iexists err
    isplitr
    · ipureintro; rfl
    iapply HΦ
    iexact Hres
  isplitr
  · iintro !> %L %R %Φ !> ⟨%HOk, HR, Htok⟩ HΦ
    iapply (wp_Recv Req.ty Rep.ty V W p ci Φ)
    isplitr
    · iexact Hf
    iintro %m Hm
    ihave Hm' := Hown $$ %m Hm
    iapply HRecv $$ %L %m %R [HR Htok Hm']
    · iframe; ipureintro; exact HOk
    iintro !> %err ⟨HR, Hres⟩
    iexists err
    isplitr
    · ipureintro; rfl
    icases Hres with (⟨%Herr, %a, %md, %mm, HMd, #Hmd, Hr, HDn, Htok⟩ | ⟨#Heof, %Hne, Htok, #Hcl, -⟩ |
      ⟨#Hse, -⟩)
    · subst Herr
      simp only [↓reduceIte]
      iapply HΦ
      iframe HR
      ileft
      isplitr
      · ipureintro; rfl
      iexists a, md, mm
      iframe Hmd
      iframe
    · simp only [Hne, ↓reduceIte]
      iapply HΦ
      iframe HR
      iright; ileft
      iframe
      iframe #
      ipureintro; exact ⟨rfl, Hne⟩
    · ihave #Hse' := Hse
      iunfold cliStreamErr at Hse'
      icases Hse' with ⟨%Hne, -, -⟩
      simp only [Hne.1, ↓reduceIte]
      iapply HΦ
      iframe HR
      iright; iright
      iframe
      iframe #
      ipureintro; rfl
  isplitr
  · iintro !> %L %R %Φ !> ⟨%HOk, HR, Htok⟩ HΦ
    iapply (wp_CloseSend Req.ty Rep.ty V W p ci Φ)
    isplitr
    · iexact Hf
    iapply HClose $$ %L %R [HR Htok]
    · iframe; ipureintro; exact HOk
    iexact HΦ
  · iintro !> %Φ !> - HΦ
    iapply (wp_Context Req.ty Rep.ty V W p ci Φ)
    isplitr
    · iexact Hf
    iapply HCtx $$ []
    · itrivial
    inext
    iintro %cx ⟨-, Hcx⟩
    iapply HΦ
    iexact Hcx

/-! ## The registration: stream handlers, the interceptor chain, grpc's runs -/

/-- **A stream specification of a method** (what the handler takes and the client learns, per
stream): `Spec γ Dn`, `Dn` the server's content of each response. -/
abbrev StreamSpec (Rep : StreamMsg GF) : Type := StreamNames → (Nat → Rep.M → IProp GF) → IProp GF

/-- **The stream specification of a run of context `ci`** at the metadata the context carries:
`Spec md γ Dn` for some `md` with `metadata.ctxInMD ci md` (perheap 1b, 2026-11-18: until then
`Spec (metadata.incomingOf ci) γ Dn`; as the unary `grpcSpecAt`). -/
def grpcStreamSpecAt {Rep : StreamMsg GF} (Spec : GrpcMd → StreamSpec Rep) (ci : GoInterfaceOk)
    (γ : StreamNames) (Dn : Nat → Rep.M → IProp GF) : IProp GF :=
  iprop(∃ md : GrpcMd, metadata.ctxInMD ci md ∗ Spec md γ Dn)

/-- **The stream specification is satisfiable, per stream** (persistent): for any stream's names
some content `Dn` meets it, persistently. What lets the transport fix `Dn` at a stream's creation
and give `Spec γ Dn` to both ends. -/
def streamSpecOk {Rep : StreamMsg GF} (Spec : StreamSpec Rep) : IProp GF :=
  iprop(□ ∀ γ : StreamNames, ∃ Dn : Nat → Rep.M → IProp GF, □ Spec γ Dn)

instance streamSpecOk_persistent {Rep : StreamMsg GF} (Spec : StreamSpec Rep) :
    Persistent (streamSpecOk (GF := GF) Spec) := by
  unfold streamSpecOk; infer_instance

/-- **A service's stream method `h` meets `Spec`, with the client's content `Up` and the per-run
resource `S`** (persistent; the stream analogue of `grpcHandlerOk`): a call `h(st)` on a wrapped
server end (`srvStreamIs`, both tokens at `[]`), given `S` and the specification at the run's
incoming metadata, `grpcStreamSpecAt Spec ci γ Dn` (metadata-indexed, as `grpcStreamMethodOk`; G2,
2026-10-30), returns `S` (per-type stage B, B1b: the run's adapter gives its loans back) and an error grpc's `status.FromError` takes (`srvErrOk`: grpc's `processStreamingRPC` and the
prometheus interceptor's reporter call it on the handler's error; premise fixes 7,
`examples/premisefix/ctxvalue` `TestStreamHandlerErrorPanics`). -/
def grpcStreamHandlerOk {Req Rep : StreamMsg GF} (h : val) (S : IProp GF)
    (Up : Nat → Req.M → IProp GF) (Spec : GrpcMd → StreamSpec Rep) : IProp GF :=
  iprop(□ ∀ (γ : StreamNames) (Dn : Nat → Rep.M → IProp GF) (ci : GoInterfaceOk)
      (cd : context.ContextDesc (IProp GF)) (st : GoInterface) (Φ : val → IProp GF),
    grpcStreamSpecAt Spec ci γ Dn -∗ S -∗ srvStreamIs st γ Req Rep Up Dn ci cd -∗ srvRecvTok (Req := Req) γ [] -∗
    srvSendTok (Rep := Rep) γ [] -∗ streamAuxTok γ -∗
    ▷ (∀ err : GoInterface, go_etcd_io.etcd.cache.v3.srvErrOk err -∗ S -∗ Φ #err) -∗
    WP (App (Val h) (Val #st)) {{ Φ }})

instance grpcStreamHandlerOk_persistent {Req Rep : StreamMsg GF} (h : val) (S : IProp GF)
    (Up : Nat → Req.M → IProp GF) (Spec : GrpcMd → StreamSpec Rep) :
    Persistent (grpcStreamHandlerOk h S Up Spec) := by
  unfold grpcStreamHandlerOk; infer_instance

/-- **An interceptor's `info`** (the `*grpc.StreamServerInfo` grpc allocates for a streaming
call): its fields, read-only. -/
def srvStreamInfoIs (info : Loc) : IProp GF :=
  iprop(∃ fm : GoString, ∃ cs ss : Bool,
    structFieldRef google_golang_org.grpc.StreamServerInfo go!"FullMethod" info ↦□ fm ∗
    structFieldRef google_golang_org.grpc.StreamServerInfo go!"IsClientStream" info ↦□ cs ∗
    structFieldRef google_golang_org.grpc.StreamServerInfo go!"IsServerStream" info ↦□ ss)

instance srvStreamInfoIs_persistent (info : Loc) : Persistent (srvStreamInfoIs (GF := GF) info) := by
  unfold srvStreamInfoIs; infer_instance

/-- A stream handler's call `h(srv, stream)` (`grpc.StreamHandler`, a `StreamDesc.Handler`). -/
abbrev streamHandlerCall (h : val) (srv st : val) : Expr :=
  App (App (Val h) (Val srv)) (Val st)

/-- A stream interceptor's call `ic(srv, ss, info, handler)` (`grpc.StreamServerInterceptor`). -/
abbrev streamInterceptorCall (ic : GoFunc) (srv st info : val) (h : GoFunc) : Expr :=
  App (App (App (App (Val #ic) (Val srv)) (Val st)) (Val info)) (Val #h)

/-- **The server's stream interceptor chain `ics` over the stream handler `h`, with the resource
`R`** (grpc's `chainStreamServerInterceptors`, `getChainStreamHandler`; as `srvChainWP` for unary
calls; the resource parameter since 2026-11-23, #24's S2 signatures): each call is given `R` and
gives it back with its result. With no interceptor, grpc calls `h(srv, ss)` itself; otherwise the
first interceptor is called with a handler `h'` of grpc's making, whose calls are the rest of the
chain's (with the same `info` and `R`). `Ψ` is the call's postcondition. -/
def srvStreamChainWP (R : IProp GF) (info : val) :
    List GoFunc → val → val → val → (val → IProp GF) → IProp GF
  | [], h, srv, st, Ψ => iprop(R -∗ WP (streamHandlerCall h srv st) {{ v, R ∗ Ψ v }})
  | ic :: ics, h, srv, st, Ψ =>
    iprop(∀ h' : GoFunc,
      (□ ∀ (srv' st' : val) (Ψ' : val → IProp GF),
        srvStreamChainWP R info ics h srv' st' Ψ' -∗
        R -∗ WP (streamHandlerCall #h' srv' st') {{ v, R ∗ Ψ' v }}) -∗
      R -∗ WP (streamInterceptorCall ic srv st info h') {{ v, R ∗ Ψ v }})

/-- **The stream interceptor `ic` is transparent, with its per-run resource `R`** (persistent;
the stream analogue of `srvInterceptorOk`): called with `R`, a raw server end `st`, an `info` and
a handler `h`, it either calls `h` once on the same service value and a server end `st'` of the
same stream with the same context (the same queues, tokens, contents and context `ci`, its
descriptor possibly another: grpc-prometheus wraps `ss` in a counting `monitoredServerStream`
whose `Context()` is `ss.Context()`; etcd's `newStreamInterceptor` passes `ss` unchanged when the
client does not require a leader; G2, 2026-10-30: until then the handler's
context was any, which a metadata-indexed stream spec cannot use) and returns its result, or returns a non-nil error without calling `h`; `R` comes back either way. The caller
gives both continuations (`∧`: one is taken). The handler returns an `error` value (a
deferred-call wrapper needs this, as `srvInterceptorOk` does) that grpc's `status` takes
(`srvErrOk`, premise fixes 7: grpc-prometheus's reporter calls `status.FromError` on it), and so is
an early error. -/
def srvStreamInterceptorOk (ic : GoFunc) (R : IProp GF) : IProp GF :=
  iprop(□ ∀ (Req Rep : StreamMsgT GF) (_ : streamReqOk Req)
      (_ : streamRepOk Rep) (Up : Nat → Req.M → IProp GF)
      (Dn : Nat → Rep.M → IProp GF)
      (γ : StreamNames) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
      (srv st : GoInterface) (info : Loc) (h : GoFunc) (Ψ : val → IProp GF),
    R -∗ srvRawStreamIs st γ Req.toStreamMsg Rep.toStreamMsg Up Dn ci cd -∗ srvStreamInfoIs info -∗
    ((∀ (st' : GoInterface) (cd' : context.ContextDesc (IProp GF)),
        srvRawStreamIs st' γ Req.toStreamMsg Rep.toStreamMsg Up Dn ci cd' -∗
        WP (streamHandlerCall #h #srv #st')
          {{ v, ∃ err : GoInterface, ⌜v = #err⌝ ∗ go_etcd_io.etcd.cache.v3.srvErrOk err ∗
            (R -∗ Ψ v) }}) ∧
      (R -∗ ∀ err : GoInterface, ⌜err ≠ GoInterface.nil⌝ -∗ go_etcd_io.etcd.cache.v3.srvErrOk err -∗
        Ψ #err)) -∗
    WP (streamInterceptorCall ic #srv #st #info h) {{ Ψ }})

instance srvStreamInterceptorOk_persistent (ic : GoFunc) (R : IProp GF) :
    Persistent (srvStreamInterceptorOk (GF := GF) ic R) := by
  unfold srvStreamInterceptorOk; infer_instance

/-- **Each stream interceptor of `ics` is transparent, with its resource in `Rs`**
(persistent). -/
def srvStreamInterceptorsOk : List GoFunc → List (IProp GF) → IProp GF
  | [], [] => iprop(True)
  | ic :: ics, R :: Rs => iprop(srvStreamInterceptorOk ic R ∗ srvStreamInterceptorsOk ics Rs)
  | _, _ => iprop(⌜False⌝)

instance srvStreamInterceptorsOk_persistent (ics : List GoFunc) (Rs : List (IProp GF)) :
    Persistent (srvStreamInterceptorsOk ics Rs) := by
  induction ics generalizing Rs with
  | nil => cases Rs <;> (unfold srvStreamInterceptorsOk; infer_instance)
  | cons ic ics ih =>
    cases Rs with
    | nil => unfold srvStreamInterceptorsOk; infer_instance
    | cons R Rs => unfold srvStreamInterceptorsOk; have := ih Rs; infer_instance

/-- **A chain of transparent stream interceptors runs the handler or fails**
(`srvStreamChainWP` from the interceptors' contracts): with the interceptors' resources, a raw
server end, an `info`, and both continuations of the handler's call (on any server end of the
same stream with the same context, its result with the resources back; or an early error with
them back), the chain's call meets `Ψ`. -/
theorem srvStreamChainWP_of_ok (Rc : IProp GF) (ics : List GoFunc) (Rs : List (IProp GF)) (Req Rep : StreamMsgT GF)
    (hreq : streamReqOk Req) (hrep : streamRepOk Rep)
    (Up : Nat → Req.M → IProp GF) (Dn : Nat → Rep.M → IProp GF) (γ : StreamNames)
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (srv st : GoInterface)
    (info : Loc) (h : val) (Ψ : val → IProp GF) :
    srvStreamInterceptorsOk ics Rs ∗ ([∗list] R ∈ Rs, R) ∗
      srvRawStreamIs st γ Req.toStreamMsg Rep.toStreamMsg Up Dn ci cd ∗
      srvStreamInfoIs info ∗
      ((∀ (st' : GoInterface) (cd' : context.ContextDesc (IProp GF)),
          srvRawStreamIs st' γ Req.toStreamMsg Rep.toStreamMsg Up Dn ci cd' -∗
          WP (streamHandlerCall h #srv #st')
            {{ v, ∃ err : GoInterface, ⌜v = #err⌝ ∗ go_etcd_io.etcd.cache.v3.srvErrOk err ∗
              (([∗list] R ∈ Rs, R) -∗ Ψ v) }}) ∧
        (([∗list] R ∈ Rs, R) -∗ ∀ err : GoInterface, ⌜err ≠ GoInterface.nil⌝ -∗
          go_etcd_io.etcd.cache.v3.srvErrOk err -∗ Ψ #err)) ⊢
    srvStreamChainWP Rc #info ics h #srv #st Ψ := by
  induction ics generalizing Rs Ψ st ci cd with
  | nil =>
    cases Rs with
    | cons R Rs =>
      rw [show srvStreamInterceptorsOk (GF := GF) [] (R :: Rs) = iprop(⌜False⌝) from rfl]
      iintro ⟨%H, -⟩; exact H.elim
    | nil =>
      iintro ⟨-, -, #Hst, -, H⟩
      unfold srvStreamChainWP
      iintro HRc
      icases H with ⟨H, -⟩
      ihave H := H $$ %st %cd Hst
      iapply wp_wand_r
      isplitl [H]
      · iexact H
      iintro %v ⟨%err, %Hv, -, HΨ⟩
      iframe HRc
      iapply HΨ
      iapply BigSepL.bigSepL_nil.2
      itrivial
  | cons ic ics ih =>
    cases Rs with
    | nil =>
      rw [show srvStreamInterceptorsOk (GF := GF) (ic :: ics) [] = iprop(⌜False⌝) from rfl]
      iintro ⟨%H, -⟩; exact H.elim
    | cons R Rs =>
      rw [show srvStreamInterceptorsOk (GF := GF) (ic :: ics) (R :: Rs) =
        iprop(srvStreamInterceptorOk ic R ∗ srvStreamInterceptorsOk ics Rs) from rfl]
      iintro ⟨⟨#Hic, #Hoks⟩, HRs, #Hst, #Hinfo, H⟩
      ihave ⟨HR, HRs⟩ := (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ R => R) (x := R)
        (xs := Rs)).1 $$ HRs
      unfold srvStreamChainWP
      iintro %h' #Hh' HRc
      iunfold srvStreamInterceptorOk at Hic
      iapply Hic $$ %Req %Rep %hreq %hrep %Up %Dn %γ %ci %cd %srv %st %info %h'
        %(fun v => iprop(Rc ∗ Ψ v)) HR Hst Hinfo
      isplit
      · iintro %st' %cd' #Hst'
        iapply wp_wand_r
        isplitl [H HRs HRc]
        · iapply Hh' $$ %_ %_ %(fun v => iprop(∃ err : GoInterface, ⌜v = #err⌝ ∗
            go_etcd_io.etcd.cache.v3.srvErrOk err ∗ (R -∗ Ψ v))) [H HRs] HRc
          iapply (ih (Rs := Rs) (Ψ := fun v => iprop(∃ err : GoInterface, ⌜v = #err⌝ ∗
            go_etcd_io.etcd.cache.v3.srvErrOk err ∗ (R -∗ Ψ v)))
            (st := st') (ci := ci) (cd := cd'))
          iframe #
          iframe
          isplit
          · icases H with ⟨H, -⟩
            iintro %st'' %cd'' #Hst''
            ihave H := H $$ %st'' %cd'' Hst''
            iapply (wp_mono (Φ := fun v => iprop(∃ err : GoInterface, ⌜v = #err⌝ ∗
              go_etcd_io.etcd.cache.v3.srvErrOk err ∗
              (([∗list] R ∈ R :: Rs, R) -∗ Ψ v)))) $$ H
            iintro %v ⟨%err, %Hv, #Hse, HΨ⟩
            iexists err
            isplitr
            · ipureintro; exact Hv
            iframe Hse
            iintro HRs'
            iexists err
            isplitr
            · ipureintro; exact Hv
            iframe Hse
            iintro HR'
            iapply HΨ
            iapply (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ R => R) (x := R)
              (xs := Rs)).2
            iframe
          · icases H with ⟨-, H⟩
            iintro HRs' %err %Herr #Hse
            iexists err
            isplitr
            · ipureintro; rfl
            iframe Hse
            iintro HR'
            iapply H $$ [HR' HRs'] %err %Herr Hse
            iapply (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ R => R) (x := R) (xs := Rs)).2
            iframe
        iintro %v ⟨HRc, %err, %Hv, #Hse, HΨ⟩
        iexists err
        isplitr
        · ipureintro; exact Hv
        iframe Hse
        iintro HR'
        simp only []
        iframe HRc
        iapply HΨ $$ HR'
      · icases H with ⟨-, H⟩
        iintro HR' %err %Herr #Hse
        simp only []
        iframe HRc
        iapply H $$ [HR' HRs] %err %Herr Hse
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ R => R) (x := R) (xs := Rs)).2
        iframe

/-- **The stream interceptor `ic` weakens the context, with its per-run resource `R`** (persistent;
k8s 7f-4, item 7; `notes/k8s-7f4-rebaseline.md` R-3, the second contract): called as
`srvStreamInterceptorOk`'s (grpc's raw end `st` of context `ci`), it either calls `h` once on the
same service value and a server end `st'` of the same stream (the same queues, tokens and contents)
whose context `ci'` is a weak one carrying the same incoming metadata (`srvRawStreamIsW`, with
`ctxInMD ci md -∗ ctxInMD ci' md` for every `md`, perheap 1b: etcd's `newStreamInterceptor` passes `ss` unchanged, or, when the
client requires a leader, a `serverStreamWithCtx` whose context is a `cancellableContext` over
`WithCancel(ss.Context())`) and returns its result, or returns a non-nil error without calling `h`;
`R` comes back either way. It lends `R` to the handler's call, as the unary `srvInterceptorOk` does
(ledger Session 49, 2026-12-13: the member's keep-alive handler needs the level-0 token during the
call): the handler's call takes `R` and gives it back with its result, and the interceptor, done
with it, hands it to the rest (`R -∗ Ψ v`). -/
def srvStreamInterceptorWOk (ic : GoFunc) (R : IProp GF) : IProp GF :=
  iprop(□ ∀ (Req Rep : StreamMsgT GF) (_ : streamReqOk Req)
      (_ : streamRepOk Rep) (Up : Nat → Req.M → IProp GF)
      (Dn : Nat → Rep.M → IProp GF)
      (γ : StreamNames) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
      (srv st : GoInterface) (info : Loc) (h : GoFunc) (Ψ : val → IProp GF),
    R -∗ srvRawStreamIs st γ Req.toStreamMsg Rep.toStreamMsg Up Dn ci cd -∗ srvStreamInfoIs info -∗
    ((R -∗ ∀ (st' : GoInterface) (ci' : GoInterfaceOk) (cd' : context.ContextDesc (IProp GF)),
        □ (∀ md : GrpcMd, metadata.ctxInMD ci md -∗ metadata.ctxInMD ci' md) -∗
        srvRawStreamIsW st' γ Req.toStreamMsg Rep.toStreamMsg Up Dn ci' cd' -∗
        WP (streamHandlerCall #h #srv #st')
          {{ v, ∃ err : GoInterface, ⌜v = #err⌝ ∗ go_etcd_io.etcd.cache.v3.srvErrOk err ∗
            R ∗ (R -∗ Ψ v) }}) ∧
      (R -∗ ∀ err : GoInterface, ⌜err ≠ GoInterface.nil⌝ -∗ go_etcd_io.etcd.cache.v3.srvErrOk err -∗
        Ψ #err)) -∗
    WP (streamInterceptorCall ic #srv #st #info h) {{ Ψ }})

instance srvStreamInterceptorWOk_persistent (ic : GoFunc) (R : IProp GF) :
    Persistent (srvStreamInterceptorWOk (GF := GF) ic R) := by
  unfold srvStreamInterceptorWOk; infer_instance

/-- **A chain of transparent stream interceptors followed by one that weakens the context runs the
handler or fails** (k8s 7f-4, item 7; `srvStreamChainWP` of `ics ++ [icW]`, as `v3rpc.Server`
chains grpc-prometheus's and etcd's): with the interceptors' resources (`Rs`, then `icW`'s `RW`), a
raw server end, an `info`, and both continuations of the handler's call (on a server end of the
same stream with a weak context carrying the same incoming metadata, its result with the resources
back, `icW`'s `RW` lent to the call, as `srvStreamInterceptorWOk` lends it; or an early error with
them back), the chain's call meets `Ψ`. -/
theorem srvStreamChainWP_of_okW (Rc : IProp GF) (ics : List GoFunc) (Rs : List (IProp GF)) (icW : GoFunc)
    (RW : IProp GF) (Req Rep : StreamMsgT GF)
    (hreq : streamReqOk Req) (hrep : streamRepOk Rep)
    (Up : Nat → Req.M → IProp GF) (Dn : Nat → Rep.M → IProp GF) (γ : StreamNames)
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (srv st : GoInterface)
    (info : Loc) (h : val) (Ψ : val → IProp GF) :
    srvStreamInterceptorsOk ics Rs ∗ srvStreamInterceptorWOk icW RW ∗
      ([∗list] R ∈ Rs ++ [RW], R) ∗
      srvRawStreamIs st γ Req.toStreamMsg Rep.toStreamMsg Up Dn ci cd ∗
      srvStreamInfoIs info ∗
      ((RW -∗ ∀ (st' : GoInterface) (ci' : GoInterfaceOk) (cd' : context.ContextDesc (IProp GF)),
          □ (∀ md : GrpcMd, metadata.ctxInMD ci md -∗ metadata.ctxInMD ci' md) -∗
          srvRawStreamIsW st' γ Req.toStreamMsg Rep.toStreamMsg Up Dn ci' cd' -∗
          WP (streamHandlerCall h #srv #st')
            {{ v, ∃ err : GoInterface, ⌜v = #err⌝ ∗ go_etcd_io.etcd.cache.v3.srvErrOk err ∗
              RW ∗ (([∗list] R ∈ Rs ++ [RW], R) -∗ Ψ v) }}) ∧
        (([∗list] R ∈ Rs ++ [RW], R) -∗ ∀ err : GoInterface, ⌜err ≠ GoInterface.nil⌝ -∗
          go_etcd_io.etcd.cache.v3.srvErrOk err -∗ Ψ #err)) ⊢
    srvStreamChainWP Rc #info (ics ++ [icW]) h #srv #st Ψ := by
  induction ics generalizing Rs Ψ st cd with
  | nil =>
    cases Rs with
    | cons R Rs =>
      rw [show srvStreamInterceptorsOk (GF := GF) [] (R :: Rs) = iprop(⌜False⌝) from rfl]
      iintro ⟨%H, -⟩; exact H.elim
    | nil =>
      simp only [List.nil_append]
      iintro ⟨-, #HicW, HRs, #Hst, #Hinfo, H⟩
      ihave ⟨HR, -⟩ := (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ R => R) (x := RW)
        (xs := [])).1 $$ HRs
      unfold srvStreamChainWP
      iintro %h' #Hh' HRc
      iunfold srvStreamInterceptorWOk at HicW
      iapply HicW $$ %Req %Rep %hreq %hrep %Up %Dn %γ %ci %cd %srv %st %info %h'
        %(fun v => iprop(Rc ∗ Ψ v)) HR Hst Hinfo
      isplit
      · iintro HRW %st' %ci' %cd' #Heq #Hst'
        iapply wp_wand_r
        isplitl [H HRc HRW]
        · iapply Hh' $$ %_ %_ %(fun v => iprop(∃ err : GoInterface, ⌜v = #err⌝ ∗
            go_etcd_io.etcd.cache.v3.srvErrOk err ∗ RW ∗ (([∗list] R ∈ [RW], R) -∗ Ψ v)))
            [H HRW] HRc
          unfold srvStreamChainWP
          iintro HRc
          icases H with ⟨H, -⟩
          ihave H := H $$ HRW %st' %ci' %cd' Heq Hst'
          iapply wp_wand_r
          isplitl [H]
          · iexact H
          iintro %v Hv
          simp only []
          iframe HRc
          iexact Hv
        iintro %v ⟨HRc, %err, %Hv, #Hse, HRW, HΨ⟩
        iexists err
        isplitr
        · ipureintro; exact Hv
        iframe Hse
        iframe HRW
        iintro HR'
        simp only []
        iframe HRc
        iapply HΨ
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ R => R) (x := RW) (xs := [])).2
        iframe
        iapply BigSepL.bigSepL_nil.2
        itrivial
      · icases H with ⟨-, H⟩
        iintro HR' %err %Herr #Hse
        simp only []
        iframe HRc
        iapply H $$ [HR'] %err %Herr Hse
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ R => R) (x := RW) (xs := [])).2
        iframe
        iapply BigSepL.bigSepL_nil.2
        itrivial
  | cons ic ics ih =>
    cases Rs with
    | nil =>
      rw [show srvStreamInterceptorsOk (GF := GF) (ic :: ics) [] = iprop(⌜False⌝) from rfl]
      iintro ⟨%H, -⟩; exact H.elim
    | cons R Rs =>
      rw [show srvStreamInterceptorsOk (GF := GF) (ic :: ics) (R :: Rs) =
        iprop(srvStreamInterceptorOk ic R ∗ srvStreamInterceptorsOk ics Rs) from rfl]
      simp only [List.cons_append]
      iintro ⟨⟨#Hic, #Hoks⟩, #HicW, HRs, #Hst, #Hinfo, H⟩
      ihave ⟨HR, HRs⟩ := (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ R => R) (x := R)
        (xs := Rs ++ [RW])).1 $$ HRs
      unfold srvStreamChainWP
      iintro %h' #Hh' HRc
      iunfold srvStreamInterceptorOk at Hic
      iapply Hic $$ %Req %Rep %hreq %hrep %Up %Dn %γ %ci %cd %srv %st %info %h'
        %(fun v => iprop(Rc ∗ Ψ v)) HR Hst Hinfo
      isplit
      · iintro %st' %cd' #Hst'
        iapply wp_wand_r
        isplitl [H HRs HRc]
        · iapply Hh' $$ %_ %_ %(fun v => iprop(∃ err : GoInterface, ⌜v = #err⌝ ∗
            go_etcd_io.etcd.cache.v3.srvErrOk err ∗ (R -∗ Ψ v))) [H HRs] HRc
          iapply (ih (Rs := Rs) (Ψ := fun v => iprop(∃ err : GoInterface, ⌜v = #err⌝ ∗
            go_etcd_io.etcd.cache.v3.srvErrOk err ∗ (R -∗ Ψ v)))
            (st := st') (cd := cd'))
          iframe #
          iframe
          isplit
          · icases H with ⟨H, -⟩
            iintro HRW %st'' %ci'' %cd'' #Heq #Hst''
            ihave H := H $$ HRW %st'' %ci'' %cd'' Heq Hst''
            iapply (wp_mono (Φ := fun v => iprop(∃ err : GoInterface, ⌜v = #err⌝ ∗
              go_etcd_io.etcd.cache.v3.srvErrOk err ∗ RW ∗
              (([∗list] R ∈ R :: (Rs ++ [RW]), R) -∗ Ψ v)))) $$ H
            iintro %v ⟨%err, %Hv, #Hse, HRW, HΨ⟩
            iexists err
            isplitr
            · ipureintro; exact Hv
            iframe Hse
            iframe HRW
            iintro HRs'
            iexists err
            isplitr
            · ipureintro; exact Hv
            iframe Hse
            iintro HR'
            iapply HΨ
            iapply (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ R => R) (x := R)
              (xs := Rs ++ [RW])).2
            iframe
          · icases H with ⟨-, H⟩
            iintro HRs' %err %Herr #Hse
            iexists err
            isplitr
            · ipureintro; rfl
            iframe Hse
            iintro HR'
            iapply H $$ [HR' HRs'] %err %Herr Hse
            iapply (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ R => R) (x := R)
              (xs := Rs ++ [RW])).2
            iframe
        iintro %v ⟨HRc, %err, %Hv, #Hse, HΨ⟩
        iexists err
        isplitr
        · ipureintro; exact Hv
        iframe Hse
        iintro HR'
        simp only []
        iframe HRc
        iapply HΨ $$ HR'
      · icases H with ⟨-, H⟩
        iintro HR' %err %Herr #Hse
        simp only []
        iframe HRc
        iapply H $$ [HR' HRs] %err %Herr Hse
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ R => R) (x := R)
          (xs := Rs ++ [RW])).2
        iframe

/-- **The stream method handler `mh` with the service `srv`, under the stream interceptor chain
`ics`, meets `Spec` with the client's content `Up` and the per-run resource `S`** (persistent;
what grpc's runtime runs for a streaming call, `processStreamingRPC`): the stream specification
is satisfiable per stream (`streamSpecOk`, at every metadata), and a run, given `Spec md γ Dn` at
the metadata `md` its context carries (`grpcStreamSpecAt`, `metadata.ctxInMD ci md`: what the client's attempt
delivered; G2, 2026-10-30, as the unary `grpcHandlerOkMd`), `S`, the run's context,
a fresh raw server end of the stream (`srvRawStreamIs`, both tokens at `[]`) and grpc's `info`,
through the chain, terminates or not, returning an error grpc's `status` takes (`srvErrOk`:
`processStreamingRPC` calls `status.FromError` on it; premise fixes 7) and `S` (per-type stage B,
B1b: the stream adapter `grpcStreamRunOk_of_pools` gives the run's loans back with it). -/
def grpcStreamMethodOk {Req Rep : StreamMsg GF} (mh : val) (srv : GoInterface) (ics : List GoFunc)
    (S : IProp GF) (Up : Nat → Req.M → IProp GF) (Spec : GrpcMd → StreamSpec Rep) : IProp GF :=
  iprop((□ ∀ md, streamSpecOk (Spec md)) ∗
    □ ∀ (γ : StreamNames) (Dn : Nat → Rep.M → IProp GF) (ci : GoInterfaceOk)
      (cd : context.ContextDesc (IProp GF)) (st : GoInterface) (info : Loc),
      grpcStreamSpecAt Spec ci γ Dn -∗ S -∗ srvRawStreamIs st γ Req Rep Up Dn ci cd -∗
      srvRecvTok (Req := Req) γ [] -∗ srvSendTok (Rep := Rep) γ [] -∗ streamAuxTok γ -∗
      srvStreamInfoIs info -∗
      srvStreamChainWP iprop(True) #info ics mh #srv #st
        (fun v => iprop(∃ err : GoInterface, ⌜v = #err⌝ ∗ go_etcd_io.etcd.cache.v3.srvErrOk err ∗ S)))

instance grpcStreamMethodOk_persistent {Req Rep : StreamMsg GF} (mh : val) (srv : GoInterface)
    (ics : List GoFunc) (S : IProp GF) (Up : Nat → Req.M → IProp GF) (Spec : GrpcMd → StreamSpec Rep) :
    Persistent (grpcStreamMethodOk mh srv ics S Up Spec) := by
  unfold grpcStreamMethodOk; infer_instance

/-- **A streaming method a server registers**: its full name (`"/etcdserverpb.Watch/Watch"`),
its message types, the client's content of its requests, its stream specification at each
metadata the stream may carry (G2; a plain one: `fun _ => spec`), the
generated handler its `ServiceDesc`'s `StreamDesc` holds (`etcdserverpb._Watch_Watch_Handler`),
and the service value registered with the `ServiceDesc`. -/
structure GrpcStreamMethod (GF : BundledGFunctors) [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] where
  name : GoString
  Req : StreamMsgT GF
  Rep : StreamMsgT GF
  Up : Nat → Req.M → IProp GF
  spec : GrpcMd → StreamSpec Rep.toStreamMsg
  /-- **The content of its responses** at the metadata a stream was dispatched with (phase 7's
  switch, SW1, 2026-11-24): the family the specification holds at (`grpc.start'`'s premise `□ ∀ md γ,
  spec md γ (dn md γ)`), a Lean function, which Iris cannot extract from `streamSpecOk`'s `∀ ∃`. -/
  dn : GrpcMd → StreamNames → Nat → Rep.M → IProp GF
  handler : GoFunc
  srv : GoInterface
  reqReg : streamReqOk Req
  repReg : streamRepOk Rep

end defs


/-! ## The registration of a stream at a server (per-type stage B, B1b) -/

section run
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The run contract of a stream handler**: `grpcStreamMethodOk`'s text with the per-run resource
fixed to the fork's thread token without its top level (`threadTokBelowTop`: the top level backs the
goroutine's unit of the server's `handlersWG`, `InvGrpcHandlersWG`, F4) and later credit, and the post
returning that token (without its
first conjunct since phase 7's switch, SW1, 2026-11-24: the stream specification's satisfiability,
`streamSpecOk`, is carried as an explicit content family by `grpc.start'`'s premise and `grpcServes`,
`notes/phase7-endstate.md` §1.5 item 7): a run, given
`Spec md γ Dn` at its context's metadata, the token and the credit, the run's raw server end (both
tokens at `[]`) and grpc's `info`, through the chain, terminates or not, returning an error grpc's
`status` takes and the token. The chain is at the trivial resource (`srvStreamChainWP iprop(True)`,
since 2026-11-23, #24's S2 signatures): the run holds its `threadTokBelowTop` throughout (grpc-go v1.84
calls the composed stream interceptor and the handler synchronously on the stream's goroutine) and
lends what it needs along the chain through the interceptors' own resources. (#94 pinS, 2026-12-16)
The raw stream a run is given is a `*grpc.serverStream` (`⌜∃ ls, st = mkOk (ptr serverStream) #ls⌝`, a
hypothesis of the run, which `Server.Serve`'s axiom supplies: the stream's `RecvMsg`/`SendMsg`/`Context`
in `srvRawStreamIs` are then the model's translated methods): grpc-go v1.84.0 `server.go:1307` (`ss :=
&serverStream{...}`), `:1433-1436` (`wrappedStream` is `ss` unless `opts.streamWrapper`, set only by the
xDS-internal `xdsFilterWrapperOption`, `:668-672`), `:1450`/`:1457` (the handler or the stream
interceptor gets `wrappedStream`); the model's `models/grpc/server.go:1188,1251-1273`; `grpcSrvNew`'s
`srvOptsIs` has `streamWrapper' = zero_val`. (#94 pinE, 2026-12-16) The returned error's `srvErrOk` is
marked `callerSupplied`, as in `grpcRunOkMd`: the caller's stream handler produces it (etcd's
`_Watch_Watch_Handler`, `api/etcdserverpb/rpc_grpc.pb.go:437`), grpc reads it (`server.go:1450-1461`). -/
def grpcStreamRunOk {Req Rep : StreamMsg GF} (mh : val) (srv : GoInterface) (sics : List GoFunc)
    (Up : Nat → Req.M → IProp GF) (Spec : GrpcMd → StreamSpec Rep) : IProp GF :=
  iprop(□ ∀ (γ : StreamNames) (Dn : Nat → Rep.M → IProp GF) (ci : GoInterfaceOk)
      (cd : context.ContextDesc (IProp GF)) (st : GoInterface) (info : Loc),
      grpcStreamSpecAt Spec ci γ Dn -∗ threadTokBelowTop -∗ £ 1 -∗
      ⌜∃ ls : Loc, st = interface.mkOk
        (go.GoType.PointerType google_golang_org.grpc.serverStream.ty) #ls⌝ -∗
      srvRawStreamIs st γ Req Rep Up Dn ci cd -∗
      srvRecvTok (Req := Req) γ [] -∗ srvSendTok (Rep := Rep) γ [] -∗ streamAuxTok γ -∗
      srvStreamInfoIs info -∗
      srvStreamChainWP iprop(True) #info sics mh #srv #st
        (fun v => iprop(∃ err : GoInterface, ⌜v = #err⌝ ∗ callerSupplied (go_etcd_io.etcd.cache.v3.srvErrOk err) ∗
          threadTokBelowTop)))

instance grpcStreamRunOk_persistent {Req Rep : StreamMsg GF} (mh : val) (srv : GoInterface)
    (sics : List GoFunc) (Up : Nat → Req.M → IProp GF) (Spec : GrpcMd → StreamSpec Rep) :
    Persistent (grpcStreamRunOk mh srv sics Up Spec) := by
  unfold grpcStreamRunOk; infer_instance

end run

section reg
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The streaming method `name` at `addr` meets `Spec` at each metadata a stream may carry, with
the client's content `Up`** (persistent, no heap; the stream analogue of `isGrpcRpcMd`, read off
`addr`'s service table, `grpcStreamSvcAt`). What a client's `NewStream` needs. -/
@[no_expose] def isGrpcStreamMd {Req Rep : StreamMsg GF} (addr name : GoString) (Up : Nat → Req.M → IProp GF)
    (Spec : GrpcMd → StreamSpec Rep) : IProp GF :=
  iprop(∃ (_ : HasExt Net.netExt) (π : Net.NetProtoGS) (σ : Net.NetSlotGS),
    grpcStreamSvcAt (Gg := hG.goose_globalGS) (π := π) (σ := σ) addr name Req.wire Rep.wire Up Spec)

instance isGrpcStreamMd_persistent {Req Rep : StreamMsg GF} (addr name : GoString)
    (Up : Nat → Req.M → IProp GF) (Spec : GrpcMd → StreamSpec Rep) :
    Persistent (isGrpcStreamMd addr name Up Spec) := by
  unfold isGrpcStreamMd; infer_instance

/-- A stream entry of the table `a` serves, whose specification holds of every stream at its own
content, registers its method. -/
theorem isGrpcStreamMd_of_addr {Req Rep : StreamMsg GF} (a name : GoString) (Svc : GrpcSvc GF)
    [hX : HasExt Net.netExt] [π : Net.NetProtoGS] [σ : Net.NetSlotGS]
    (Up : Nat → Req.M → IProp GF) (dn : GrpcMd → StreamNames → Nat → Rep.M → IProp GF)
    (Spec : GrpcMd → StreamSpec Rep)
    (h : Svc name = some (.stream ⟨Req.wire, Rep.wire, Up, dn, Spec⟩)) :
    grpcAddrAt (Gg := hG.goose_globalGS) a Svc ∗ (□ ∀ md γ, Spec md γ (dn md γ)) ⊢
      isGrpcStreamMd a name Up Spec := by
  iintro ⟨#Ha, #Hs⟩
  unfold isGrpcStreamMd
  iexists hX, π, σ
  iapply (grpcStreamSvcAt_of_addr (Gg := hG.goose_globalGS) a name Svc Req.wire Rep.wire Up dn Spec
    h) $$ [Ha Hs]
  iframe Ha Hs

/-- A stream registration holds of any content whose clients meet it after an update, and of any
weaker specification. -/
theorem isGrpcStreamMd_mono {Req Rep : StreamMsg GF} (addr name : GoString)
    (Up Up' : Nat → Req.M → IProp GF) (Spec Spec' : GrpcMd → StreamSpec Rep) :
    (□ ∀ i m, Up' i m ==∗ Up i m) ∗ (□ ∀ md γ Dn, Spec md γ Dn -∗ Spec' md γ Dn) ∗
      isGrpcStreamMd addr name Up Spec ⊢ isGrpcStreamMd addr name Up' Spec' := by
  iintro ⟨#Hu, #Hw, #H⟩
  iunfold isGrpcStreamMd at H
  icases H with ⟨%hX, %π, %σ, #Hs⟩
  unfold isGrpcStreamMd
  iexists hX, π, σ
  iapply (grpcStreamSvcAt_mono (Gg := hG.goose_globalGS) addr name Req.wire Rep.wire Up Up'
    Spec Spec') $$ Hu Hw Hs

/-- **A plain registration**: `isGrpcStreamMd` at a spec that ignores the metadata (one predicate,
not a family). -/
abbrev isGrpcStream {Req Rep : StreamMsg GF} (addr name : GoString) (Up : Nat → Req.M → IProp GF)
    (Spec : StreamSpec Rep) : IProp GF :=
  isGrpcStreamMd addr name Up (fun _ => Spec)

/-- **The streaming method `name` of every server at `addrs`, each with its own content and
specification** (persistent; D32): what a stream on a connection to `addrs` needs, wherever grpc's
balancer sends it. Reducible, by recursion, so that at one address it is that address's
`isGrpcStream` (as `isGrpcRpcs`, D27). -/
@[reducible] def isGrpcStreamsMd {Req Rep : StreamMsg GF} : List GoString → GoString →
    (GoString → Nat → Req.M → IProp GF) → (GoString → GrpcMd → StreamSpec Rep) → IProp GF
  | [], _, _, _ => iprop(True)
  | [a], name, Up, Spec => isGrpcStreamMd a name (Up a) (Spec a)
  | a :: b :: rest, name, Up, Spec =>
    iprop(isGrpcStreamMd a name (Up a) (Spec a) ∗ isGrpcStreamsMd (b :: rest) name Up Spec)

instance isGrpcStreamsMd_persistent {Req Rep : StreamMsg GF} (addrs : List GoString)
    (name : GoString) (Up : GoString → Nat → Req.M → IProp GF)
    (Spec : GoString → GrpcMd → StreamSpec Rep) :
    Persistent (isGrpcStreamsMd addrs name Up Spec) := by
  induction addrs with
  | nil => unfold isGrpcStreamsMd; infer_instance
  | cons a rest ih =>
    cases rest with
    | nil => unfold isGrpcStreamsMd; infer_instance
    | cons b bs => unfold isGrpcStreamsMd; infer_instance

/-- A plain registration at every address: `isGrpcStreamsMd` at specs that ignore the metadata. -/
abbrev isGrpcStreams {Req Rep : StreamMsg GF} (addrs : List GoString) (name : GoString)
    (Up : GoString → Nat → Req.M → IProp GF) (Spec : GoString → StreamSpec Rep) : IProp GF :=
  isGrpcStreamsMd addrs name Up (fun a _ => Spec a)

end reg

end EtcdGrove
end Perennial

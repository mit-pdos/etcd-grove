/-
**grpc's codec contract of a message model, over protobuf's per-type facts** (#81 K-a2, step S5, 2026-12-04;
design `grpc/ka1/DESIGN.md` §2.2). A grpc message model (`ProtoMsg`, `StreamMsg`) is protobuf's codec at an
instance `I` (`PbTypeC`, with its owned predicates `O`, `PbOwned`), read through `toM`, when the wire's
encodings of a model are the instance's encodings of contents `toM` reads as it, a sender's message is held
(owned or frozen, `pbHeld`) at such a content and comes back, and a decoded content whose encoding the wire
relates to its model is the receiver's copy of it.

Until the switch (S6) the models have no `enc` field: the encoding relation is an argument here
(`CodecAtE T enc …`), whose text is §2.2's `CodecAt` with `T.enc` replaced by `enc`; at the switch,
`CodecAt T I O toM := CodecAtE T T.enc I O toM`. A model's `enc` must be heap-free (it becomes part of the
wire part, `ProtoWire`, shared by both ends through the service table): `wireEncRel` writes it over the
instance's pure encoder and content predicates.

Nothing here is trusted yet and nothing imports it but the per-model bridges; `InvGrpcBase` and
`InvGrpcStream` do not.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcStream
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Proof.google_golang_org.protobuf.proto.PbHeld

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The model `T` is protobuf's codec at the instance `I` (`O`), read through `toM`, with the wire's
encodings `enc`** (K-a2; proved per model, never asserted; design §2.2's `CodecAt` with `T.enc` the argument
`enc`). The wire's encodings are the instance's encodings of contents `toM` reads as the model (soundness,
the receiver's side). A sender's message is held (owned or frozen) at a content `toM` reads as it, within
`wireLen` when that is a bound, and comes back; when that content marshals, its encoding is one of the wire's
(one that does not, `Marshal` refuses with an error: question B (ii), coordinator-E #81 7421090393, so a
sender need not know that its message marshals). The receiver's messages are the instance's owned ones. A decoded content
whose encoding the wire relates to its model, and which is the only content with that encoding, is the
receiver's copy of the model. -/
def ProtoMsg.CodecAtE (T : ProtoMsg GF) (enc : T.M → List w8 → Prop) (I : PbTypeC GF) (O : PbOwned I)
    (toM : I.data.C → T.M) : Prop :=
  I.data.ty = T.ty ∧
  (∀ (m : T.M) (bs : List w8), enc m bs →
    ∃ c, toM c = m ∧ I.data.marshals (I.data.modelOf c) ∧ I.data.ufValid c ∧ bs = pbEncC I c) ∧
  (∀ (l : Loc) (m : T.M), T.send l m ⊢ ∃ (h : PbHold) (c : I.data.C),
    ⌜toM c = m ∧ (I.data.marshals (I.data.modelOf c) → enc m (pbEncC I c)) ∧
      (T.wireLen m < grpcMsgMax → I.data.size c ≤ T.wireLen m)⌝ ∗
    pbHeld I O h l c ∗ (pbHeld I O h l c -∗ T.send l m)) ∧
  (∀ l, T.blank l ⊢ O.anyC l) ∧ (∀ l, T.own l ⊣⊢ O.anyC l) ∧
  (∀ (l : Loc) (c : I.data.C), I.data.ufValid c →
    (∀ c₀ : I.data.C, I.data.marshals (I.data.modelOf c₀) → I.data.ufValid c₀ →
      pbEncC I c₀ = pbEncC I c → c₀ = c) →
    enc (toM c) (pbEncC I c) →
    I.data.decC l c ⊢ |={⊤}=> T.recv l (toM c) ∗ T.recvOwn l (toM c))

/-- **`T` is protobuf's codec with the wire's encodings `enc`**, at some proved instance (design §2.2's
`CodecOk`, `enc` an argument until the switch). -/
def ProtoMsg.CodecOkE (T : ProtoMsg GF) (enc : T.M → List w8 → Prop) : Prop :=
  ∃ (I : PbTypeC GF) (O : PbOwned I) (toM : I.data.C → T.M),
    PbCodecOk I ∧ PbOwnedOk I O ∧ T.CodecAtE enc I O toM

/-- **A stream message model `T` is protobuf's codec at `I` (`O`), read through `toM`, with the wire's
encodings `enc`** (`ProtoMsg.CodecAtE`'s text, but: no `blank` clause, and a decoded message is the
receiver's `recv`, which it owns). -/
def StreamMsg.CodecAtE (T : StreamMsg GF) (enc : T.M → List w8 → Prop) (I : PbTypeC GF) (O : PbOwned I)
    (toM : I.data.C → T.M) : Prop :=
  I.data.ty = T.ty ∧
  (∀ (m : T.M) (bs : List w8), enc m bs →
    ∃ c, toM c = m ∧ I.data.marshals (I.data.modelOf c) ∧ I.data.ufValid c ∧ bs = pbEncC I c) ∧
  (∀ (l : Loc) (m : T.M), T.send l m ⊢ ∃ (h : PbHold) (c : I.data.C),
    ⌜toM c = m ∧ (I.data.marshals (I.data.modelOf c) → enc m (pbEncC I c)) ∧
      (T.wireLen m < grpcMsgMax → I.data.size c ≤ T.wireLen m)⌝ ∗
    pbHeld I O h l c ∗ (pbHeld I O h l c -∗ T.send l m)) ∧
  (∀ l, T.own l ⊣⊢ O.anyC l) ∧
  (∀ (l : Loc) (c : I.data.C), I.data.ufValid c →
    (∀ c₀ : I.data.C, I.data.marshals (I.data.modelOf c₀) → I.data.ufValid c₀ →
      pbEncC I c₀ = pbEncC I c → c₀ = c) →
    enc (toM c) (pbEncC I c) →
    I.data.decC l c ⊢ |={⊤}=> T.recv l (toM c))

/-- **The stream model `T` is protobuf's codec with the wire's encodings `enc`**, at some proved
instance. -/
def StreamMsg.CodecOkE (T : StreamMsg GF) (enc : T.M → List w8 → Prop) : Prop :=
  ∃ (I : PbTypeC GF) (O : PbOwned I) (toM : I.data.C → T.M),
    PbCodecOk I ∧ PbOwnedOk I O ∧ T.CodecAtE enc I O toM

/-- `CodecOkE` from a bridge and the instance's two proved contracts. -/
theorem ProtoMsg.codecOkE_of {T : ProtoMsg GF} {enc : T.M → List w8 → Prop} {I : PbTypeC GF}
    {O : PbOwned I} {toM : I.data.C → T.M} (hc : PbCodecOk I) (ho : PbOwnedOk I O)
    (h : T.CodecAtE enc I O toM) : T.CodecOkE enc :=
  ⟨I, O, toM, hc, ho, h⟩

/-- `CodecOkE` from a bridge and the instance's two proved contracts (streams). -/
theorem StreamMsg.codecOkE_of {T : StreamMsg GF} {enc : T.M → List w8 → Prop} {I : PbTypeC GF}
    {O : PbOwned I} {toM : I.data.C → T.M} (hc : PbCodecOk I) (ho : PbOwnedOk I O)
    (h : T.CodecAtE enc I O toM) : T.CodecOkE enc :=
  ⟨I, O, toM, hc, ho, h⟩

/-! ## The codec contract over a wire projection (`CodecAtW`, #81 decision (A), coordinator-E 7424511946)

A model whose `M` carries ghost data next to the wire's fields (watch's `CreateReqM.sr`/`bound`,
`WatchRespM.src`; the keep-alive request's `KaReqM.nb`/`mb`) cannot meet `CodecAtE`: no decoded content
produces a ghost field, so `toM c = m` fails. `CodecAtW` states the contract over a projection `wire : M → W`
(the wire part of the model): the instance is read through `toW : C → W`, the wire's encodings `enc` are of
`W`, and a decoded content is the receiver's copy of **every** model whose wire part it is. At the switch, the
model's encodings are `fun m => enc (wire m)`. The ghost part reaches the receiver only through the
transport's ghost queue (`upAt`, `downLb`), never from the bytes (`s6w/WATCH-G.md` §4).

**The side condition (`WireOnly`): the model reads only `wire m`.** Its `tree`, `wireLen`, `send`, `recv`
(and `recvOwn`, for a `ProtoMsg`) agree, up to `⊣⊢`, on models with the same wire part. The attack it is
asked to exclude: a model whose resources at `m` depend on the ghost part, so that a receiver handed
`recv l m` at a ghost part it was not sent learns something the bytes do not carry. The argument that it
cannot happen, clause by clause:
- `recv`/`recvOwn`: `CodecAtW`'s receive clause already gives, from the decoded object alone (`decC l c`),
  `recv l m` at **every** `m` with `wire m = toW c`; so whatever `recv l m` says, it says of the decoded
  bytes, at every ghost part. A receiver can therefore always have `recv` at any ghost part, and that is
  harmless: what it learns of the ghost part comes from the transport's queue (the element the sender
  pushed, with its protocol predicate `Up`/`Dn`), never from `recv`. `WireOnly`'s `recv` clause adds the
  converse direction (`recv l m ⊢ recv l m'`), which no consumer needs for soundness; it makes the
  receiver's resources literally a function of `wire m`.
- `send`, `wireLen`: read only at the sender, which holds `send l m` at its own `m` and gets it back
  through `pbHeld … -∗ T.send l m` (the send clause); `wireLen m < grpcMsgMax` is a premise the sender
  proves, and the send clause bounds the encoding's size by `wireLen m` from `send l m`. A ghost-dependent
  `send`/`wireLen` could only restrict senders, never give a receiver anything; `WireOnly` excludes it
  anyway (so the sender's bound is a fact of the bytes).
- `tree`: the only field the rest of `CodecAtW` does not constrain at all. Until the switch the trusted
  stores (`StreamMsgT.ReqStore`/`RepStore`, `storeInto T.ty l (T.tree m)`) write `tree m` into the
  receiver's memory, so a ghost-reading `tree` would put data that is not on the wire into the receiver's
  heap: `WireOnly` excludes exactly that. After the switch no trusted text reads `tree` (design §2.1).
So: the condition is sufficient (with it, everything the contract says of `m` is a function of `wire m`:
the model factors through `W`), and of its clauses only `tree`'s is not already implied, for soundness, by
the other clauses of `CodecAtW`. -/

open Iris.ProofMode in
/-- **The strict send clause gives `CodecAtW`'s send clause** (a model meeting `SendMarshalsW` meets the
contract's send clause). -/
theorem ProtoMsg.sendMarshalsW_send {T : ProtoMsg GF} {W : Type} {wire : T.M → W}
    {enc : W → List w8 → Prop} {I : PbTypeC GF} {O : PbOwned I} {toW : I.data.C → W}
    (h : T.SendMarshalsW wire enc I O toW) :
    ∀ (l : Loc) (m : T.M), T.send l m ⊢ ∃ (h : PbHold) (c : I.data.C),
      ⌜toW c = wire m ∧ (I.data.marshals (I.data.modelOf c) → enc (wire m) (pbEncC I c)) ∧
        (T.wireLen m < grpcMsgMax → I.data.size c ≤ T.wireLen m)⌝ ∗
      pbHeld I O h l c ∗ (pbHeld I O h l c -∗ T.send l m) := by
  intro l m
  iintro H
  ihave ⟨%hd, %c, %Hp, Hh, Hw⟩ := (h l m) $$ H
  obtain ⟨h1, -, h3, h4⟩ := Hp
  iexists hd, c
  isplitr
  · ipureintro; exact ⟨h1, fun _ => h3, h4⟩
  isplitl [Hh]
  · iexact Hh
  · iexact Hw

/-- **`T` is protobuf's codec on its wire part `wire`**, at some proved instance. -/
def ProtoMsg.CodecOkW (T : ProtoMsg GF) {W : Type} (wire : T.M → W) (enc : W → List w8 → Prop) : Prop :=
  ∃ (I : PbTypeC GF) (O : PbOwned I) (toW : I.data.C → W),
    PbCodecOk I ∧ PbOwnedOk I O ∧ T.CodecAtW wire enc I O toW

/-- **The stream model `T` is protobuf's codec on its wire part `wire`**, at some proved instance. -/
def StreamMsg.CodecOkW (T : StreamMsg GF) {W : Type} (wire : T.M → W) (enc : W → List w8 → Prop) :
    Prop :=
  ∃ (I : PbTypeC GF) (O : PbOwned I) (toW : I.data.C → W),
    PbCodecOk I ∧ PbOwnedOk I O ∧ T.CodecAtW wire enc I O toW

/-- `CodecOkW` from a bridge and the instance's two proved contracts. -/
theorem ProtoMsg.codecOkW_of {T : ProtoMsg GF} {W : Type} {wire : T.M → W} {enc : W → List w8 → Prop}
    {I : PbTypeC GF} {O : PbOwned I} {toW : I.data.C → W} (hc : PbCodecOk I) (ho : PbOwnedOk I O)
    (h : T.CodecAtW wire enc I O toW) : T.CodecOkW wire enc :=
  ⟨I, O, toW, hc, ho, h⟩

/-- `CodecOkW` from a bridge and the instance's two proved contracts (streams). -/
theorem StreamMsg.codecOkW_of {T : StreamMsg GF} {W : Type} {wire : T.M → W} {enc : W → List w8 → Prop}
    {I : PbTypeC GF} {O : PbOwned I} {toW : I.data.C → W} (hc : PbCodecOk I) (ho : PbOwnedOk I O)
    (h : T.CodecAtW wire enc I O toW) : T.CodecOkW wire enc :=
  ⟨I, O, toW, hc, ho, h⟩

/-- Every model reads only its whole self. -/
theorem ProtoMsg.wireOnly_id (T : ProtoMsg GF) : T.WireOnly (fun m => m) := by
  rintro m m' rfl
  exact ⟨rfl, rfl, fun _ => .rfl, fun _ => .rfl, fun _ => .rfl⟩

/-- Every stream model reads only its whole self. -/
theorem StreamMsg.wireOnly_id (T : StreamMsg GF) : T.WireOnly (fun m => m) := by
  rintro m m' rfl
  exact ⟨rfl, rfl, fun _ => .rfl, fun _ => .rfl⟩

/-- **`CodecAtE` is `CodecAtW` at the identity projection** (so every existing bridge gives `CodecAtW`). -/
theorem ProtoMsg.codecAtW_of_codecAtE {T : ProtoMsg GF} {enc : T.M → List w8 → Prop} {I : PbTypeC GF}
    {O : PbOwned I} {toM : I.data.C → T.M} (h : T.CodecAtE enc I O toM) :
    T.CodecAtW (fun m => m) enc I O toM := by
  obtain ⟨hty, hsnd, hsend, hblank, hown, hrecv⟩ := h
  refine ⟨hty, hsnd, hsend, hblank, hown, ?_, T.wireOnly_id⟩
  rintro l c huf huniq henc m rfl
  exact hrecv l c huf huniq henc

/-- **`CodecAtE` is `CodecAtW` at the identity projection** (streams). -/
theorem StreamMsg.codecAtW_of_codecAtE {T : StreamMsg GF} {enc : T.M → List w8 → Prop} {I : PbTypeC GF}
    {O : PbOwned I} {toM : I.data.C → T.M} (h : T.CodecAtE enc I O toM) :
    T.CodecAtW (fun m => m) enc I O toM := by
  obtain ⟨hty, hsnd, hsend, hown, hrecv⟩ := h
  refine ⟨hty, hsnd, hsend, hown, ?_, T.wireOnly_id⟩
  rintro l c huf huniq henc m rfl
  exact hrecv l c huf huniq henc

/-- **`CodecOkE` is `CodecOkW` at the identity projection.** -/
theorem ProtoMsg.codecOkW_of_codecOkE {T : ProtoMsg GF} {enc : T.M → List w8 → Prop}
    (h : T.CodecOkE enc) : T.CodecOkW (fun m => m) enc := by
  obtain ⟨I, O, toM, hc, ho, h⟩ := h
  exact ⟨I, O, toM, hc, ho, ProtoMsg.codecAtW_of_codecAtE h⟩

/-- **`CodecOkE` is `CodecOkW` at the identity projection** (streams). -/
theorem StreamMsg.codecOkW_of_codecOkE {T : StreamMsg GF} {enc : T.M → List w8 → Prop}
    (h : T.CodecOkE enc) : T.CodecOkW (fun m => m) enc := by
  obtain ⟨I, O, toM, hc, ho, h⟩ := h
  exact ⟨I, O, toM, hc, ho, StreamMsg.codecAtW_of_codecAtE h⟩

/-! ## The ways into the class

A converted model's `grpcReqOk`/`grpcRepOk`/`streamReqOk`/`streamRepOk` is proved by one of these, which name the
instance. -/

/-- **grpc may use `T` for a request**: protobuf's codec at `I` (`O`), whose marshal refuses a content that does not marshal. -/
theorem grpcReqOk.of_exact {T : ProtoMsgT GF} (I : PbTypeC GF) (O : PbOwned I) {W : Type} {wire : T.M → W}
    {enc : W → List w8 → Prop} {toW : I.data.C → W} (hg : T.ty ∈ pbgenTys) (hz : BlankZero T.ty T.blank) (hc : PbCodecOk I) (ho : PbOwnedOk I O)
    (hx : PbExactOk I O (fun c => I.data.marshals (I.data.modelOf c)))
    (h : T.toProtoMsg.CodecAtW wire enc I O toW) (he : T.enc = some (fun m => enc (wire m)) := by rfl) : grpcReqOk T :=
  .inr ⟨W, wire, enc, I, O, toW, he, hg, hz, hc, ho, .inl hx, h⟩

/-- **grpc may use `T` for a request**: protobuf's codec at `I` (`O`), every sender's content marshaling. -/
theorem grpcReqOk.of_send {T : ProtoMsgT GF} (I : PbTypeC GF) (O : PbOwned I) {W : Type} {wire : T.M → W}
    {enc : W → List w8 → Prop} {toW : I.data.C → W} (hg : T.ty ∈ pbgenTys) (hz : BlankZero T.ty T.blank) (hc : PbCodecOk I) (ho : PbOwnedOk I O)
    (hx : PbExactOk I O (fun _ => True)) (hs : T.toProtoMsg.SendMarshalsW wire enc I O toW)
    (h : T.toProtoMsg.CodecAtW wire enc I O toW) (he : T.enc = some (fun m => enc (wire m)) := by rfl) : grpcReqOk T :=
  .inr ⟨W, wire, enc, I, O, toW, he, hg, hz, hc, ho, .inr (.inl ⟨hx, hs⟩), h⟩

/-- **grpc may use `T` for a request**: protobuf's codec at `I` (`O`), every sender's content marshaling, the marshal's
bytes tied to its calls in their order (`PbExactSeqOk`: a type whose sub-messages have sub-messages). -/
theorem grpcReqOk.of_seq {T : ProtoMsgT GF} (I : PbTypeC GF) (O : PbOwned I) {W : Type} {wire : T.M → W}
    {enc : W → List w8 → Prop} {toW : I.data.C → W} (hg : T.ty ∈ pbgenTys) (hz : BlankZero T.ty T.blank) (hc : PbCodecOk I) (ho : PbOwnedOk I O)
    (hx : PbExactSeqOk I O (fun _ => True)) (hs : T.toProtoMsg.SendMarshalsW wire enc I O toW)
    (h : T.toProtoMsg.CodecAtW wire enc I O toW) (he : T.enc = some (fun m => enc (wire m)) := by rfl) : grpcReqOk T :=
  .inr ⟨W, wire, enc, I, O, toW, he, hg, hz, hc, ho, .inr (.inr ⟨hx, hs⟩), h⟩

/-- **grpc may use `T` for a reply**: protobuf's codec at `I` (`O`), whose marshal refuses a content that does not marshal. -/
theorem grpcRepOk.of_exact {T : ProtoMsgT GF} (I : PbTypeC GF) (O : PbOwned I) {W : Type} {wire : T.M → W}
    {enc : W → List w8 → Prop} {toW : I.data.C → W} (hg : T.ty ∈ pbgenTys) (hz : BlankZero T.ty T.blank) (hc : PbCodecOk I) (ho : PbOwnedOk I O)
    (hx : PbExactOk I O (fun c => I.data.marshals (I.data.modelOf c)))
    (h : T.toProtoMsg.CodecAtW wire enc I O toW) (he : T.enc = some (fun m => enc (wire m)) := by rfl) : grpcRepOk T :=
  .inr ⟨W, wire, enc, I, O, toW, he, hg, hz, hc, ho, .inl hx, h⟩

/-- **grpc may use `T` for a reply**: protobuf's codec at `I` (`O`), every sender's content marshaling. -/
theorem grpcRepOk.of_send {T : ProtoMsgT GF} (I : PbTypeC GF) (O : PbOwned I) {W : Type} {wire : T.M → W}
    {enc : W → List w8 → Prop} {toW : I.data.C → W} (hg : T.ty ∈ pbgenTys) (hz : BlankZero T.ty T.blank) (hc : PbCodecOk I) (ho : PbOwnedOk I O)
    (hx : PbExactOk I O (fun _ => True)) (hs : T.toProtoMsg.SendMarshalsW wire enc I O toW)
    (h : T.toProtoMsg.CodecAtW wire enc I O toW) (he : T.enc = some (fun m => enc (wire m)) := by rfl) : grpcRepOk T :=
  .inr ⟨W, wire, enc, I, O, toW, he, hg, hz, hc, ho, .inr (.inl ⟨hx, hs⟩), h⟩

/-- **grpc may use `T` for a reply**: protobuf's codec at `I` (`O`), every sender's content marshaling, the marshal's
bytes tied to its calls in their order (`PbExactSeqOk`: a type whose sub-messages have sub-messages). -/
theorem grpcRepOk.of_seq {T : ProtoMsgT GF} (I : PbTypeC GF) (O : PbOwned I) {W : Type} {wire : T.M → W}
    {enc : W → List w8 → Prop} {toW : I.data.C → W} (hg : T.ty ∈ pbgenTys) (hz : BlankZero T.ty T.blank) (hc : PbCodecOk I) (ho : PbOwnedOk I O)
    (hx : PbExactSeqOk I O (fun _ => True)) (hs : T.toProtoMsg.SendMarshalsW wire enc I O toW)
    (h : T.toProtoMsg.CodecAtW wire enc I O toW) (he : T.enc = some (fun m => enc (wire m)) := by rfl) : grpcRepOk T :=
  .inr ⟨W, wire, enc, I, O, toW, he, hg, hz, hc, ho, .inr (.inr ⟨hx, hs⟩), h⟩

/-- **grpc may use `T` for a stream request**: protobuf's codec at `I` (`O`), whose marshal refuses a content that does not marshal. -/
theorem streamReqOk.of_exact {T : StreamMsgT GF} (I : PbTypeC GF) (O : PbOwned I) {W : Type} {wire : T.M → W}
    {enc : W → List w8 → Prop} {toW : I.data.C → W} (hg : T.ty ∈ pbgenTys) (hz : OwnAny T.ty T.own) (hc : PbCodecOk I) (ho : PbOwnedOk I O)
    (hx : PbExactOk I O (fun c => I.data.marshals (I.data.modelOf c)))
    (h : T.toStreamMsg.CodecAtW wire enc I O toW) (he : T.enc = some (fun m => enc (wire m)) := by rfl) : streamReqOk T :=
  .inr ⟨W, wire, enc, I, O, toW, he, hg, hz, hc, ho, .inl hx, h⟩

/-- **grpc may use `T` for a stream request**: protobuf's codec at `I` (`O`), every sender's content marshaling. -/
theorem streamReqOk.of_send {T : StreamMsgT GF} (I : PbTypeC GF) (O : PbOwned I) {W : Type} {wire : T.M → W}
    {enc : W → List w8 → Prop} {toW : I.data.C → W} (hg : T.ty ∈ pbgenTys) (hz : OwnAny T.ty T.own) (hc : PbCodecOk I) (ho : PbOwnedOk I O)
    (hx : PbExactOk I O (fun _ => True)) (hs : T.toStreamMsg.SendMarshalsW wire enc I O toW)
    (h : T.toStreamMsg.CodecAtW wire enc I O toW) (he : T.enc = some (fun m => enc (wire m)) := by rfl) : streamReqOk T :=
  .inr ⟨W, wire, enc, I, O, toW, he, hg, hz, hc, ho, .inr (.inl ⟨hx, hs⟩), h⟩

/-- **grpc may use `T` for a stream request**: protobuf's codec at `I` (`O`), every sender's content marshaling, the marshal's
bytes tied to its calls in their order (`PbExactSeqOk`: a type whose sub-messages have sub-messages). -/
theorem streamReqOk.of_seq {T : StreamMsgT GF} (I : PbTypeC GF) (O : PbOwned I) {W : Type} {wire : T.M → W}
    {enc : W → List w8 → Prop} {toW : I.data.C → W} (hg : T.ty ∈ pbgenTys) (hz : OwnAny T.ty T.own) (hc : PbCodecOk I) (ho : PbOwnedOk I O)
    (hx : PbExactSeqOk I O (fun _ => True)) (hs : T.toStreamMsg.SendMarshalsW wire enc I O toW)
    (h : T.toStreamMsg.CodecAtW wire enc I O toW) (he : T.enc = some (fun m => enc (wire m)) := by rfl) : streamReqOk T :=
  .inr ⟨W, wire, enc, I, O, toW, he, hg, hz, hc, ho, .inr (.inr ⟨hx, hs⟩), h⟩

/-- **grpc may use `T` for a stream reply**: protobuf's codec at `I` (`O`), whose marshal refuses a content that does not marshal. -/
theorem streamRepOk.of_exact {T : StreamMsgT GF} (I : PbTypeC GF) (O : PbOwned I) {W : Type} {wire : T.M → W}
    {enc : W → List w8 → Prop} {toW : I.data.C → W} (hg : T.ty ∈ pbgenTys) (hz : OwnAny T.ty T.own) (hc : PbCodecOk I) (ho : PbOwnedOk I O)
    (hx : PbExactOk I O (fun c => I.data.marshals (I.data.modelOf c)))
    (h : T.toStreamMsg.CodecAtW wire enc I O toW) (he : T.enc = some (fun m => enc (wire m)) := by rfl) : streamRepOk T :=
  .inr ⟨W, wire, enc, I, O, toW, he, hg, hz, hc, ho, .inl hx, h⟩

/-- **grpc may use `T` for a stream reply**: protobuf's codec at `I` (`O`), every sender's content marshaling. -/
theorem streamRepOk.of_send {T : StreamMsgT GF} (I : PbTypeC GF) (O : PbOwned I) {W : Type} {wire : T.M → W}
    {enc : W → List w8 → Prop} {toW : I.data.C → W} (hg : T.ty ∈ pbgenTys) (hz : OwnAny T.ty T.own) (hc : PbCodecOk I) (ho : PbOwnedOk I O)
    (hx : PbExactOk I O (fun _ => True)) (hs : T.toStreamMsg.SendMarshalsW wire enc I O toW)
    (h : T.toStreamMsg.CodecAtW wire enc I O toW) (he : T.enc = some (fun m => enc (wire m)) := by rfl) : streamRepOk T :=
  .inr ⟨W, wire, enc, I, O, toW, he, hg, hz, hc, ho, .inr (.inl ⟨hx, hs⟩), h⟩

/-- **grpc may use `T` for a stream reply**: protobuf's codec at `I` (`O`), every sender's content marshaling, the marshal's
bytes tied to its calls in their order (`PbExactSeqOk`: a type whose sub-messages have sub-messages). -/
theorem streamRepOk.of_seq {T : StreamMsgT GF} (I : PbTypeC GF) (O : PbOwned I) {W : Type} {wire : T.M → W}
    {enc : W → List w8 → Prop} {toW : I.data.C → W} (hg : T.ty ∈ pbgenTys) (hz : OwnAny T.ty T.own) (hc : PbCodecOk I) (ho : PbOwnedOk I O)
    (hx : PbExactSeqOk I O (fun _ => True)) (hs : T.toStreamMsg.SendMarshalsW wire enc I O toW)
    (h : T.toStreamMsg.CodecAtW wire enc I O toW) (he : T.enc = some (fun m => enc (wire m)) := by rfl) : streamRepOk T :=
  .inr ⟨W, wire, enc, I, O, toW, he, hg, hz, hc, ho, .inr (.inr ⟨hx, hs⟩), h⟩

end defs

end EtcdGrove
end Perennial

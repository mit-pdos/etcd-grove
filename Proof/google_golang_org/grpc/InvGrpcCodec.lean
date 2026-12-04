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

/-- **The encodings of `m`**: some content `toM` reads as `m`, meeting `ok`, encoded by `encode`. Heap-free
when `toM`, `ok` and `encode` are (a model's `enc`, design §2.2). -/
def wireEncRel {C M : Type} (toM : C → M) (ok : C → Prop) (encode : C → List w8)
    (m : M) (bs : List w8) : Prop :=
  ∃ c, toM c = m ∧ ok c ∧ bs = encode c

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

end defs

end EtcdGrove
end Perennial

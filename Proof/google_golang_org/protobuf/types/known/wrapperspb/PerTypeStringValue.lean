/-
**Per-type instances: protobuf's `wrapperspb.StringValue`** (gRPC's robustness driver,
`examples/lib/grpcdriver`, whose service carries `StringValue` as every method's request and reply,
unary and streaming, through grpc's default proto codec): its unary request model `pbStringValueT`
(`ReqSat`, `wireLen_ok`), its unary reply model `pbStringValueRT` (`RepSat`) and its stream model
`pbStringValueST` (`ReqSat`, `RepSat`). Each is
stated over protobuf's instance (`pbStrValC`, `pbStrValO`), its `enc` the content's encodings
(`stringValueReqEnc`, `stringValueRepEnc`), and grpc may use it because it is proved to be protobuf's codec
(`StringValueCodec.lean`, `StringValueReplyCodec.lean`, `StringValueCodecOkLinked.lean`; until 2026-12-28 by four
registration axioms). A proof that needs that takes `pbStringValueUnaryOk` or `pbStringValueStreamOk`.

The model of a `StringValue` is its `Value`. A sender's message holds it with no unknown fields
(translated code never sets them; `String`'s literal leaves them `nil`) and a `Value` below
`stringValueMax`, so its encoding is `Value`'s tag, length and bytes (`stringValueWireLen`), below
grpc's reply bound. A decoded message holds the `Value` sent, and
no unknown fields: protobuf-go's `Unmarshal` resets the message first. A unary request decoded is shorter than `2 ^ 32` (its encoding is
below `grpcMsgMax`); a unary reply decoded, below `stringValueMax`; the stream model's received message is owned, and is a sender's message again
(a handler may send back what it received, as the driver's `Bidi` does).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcStream
public import GeneratedProof.google_golang_org.protobuf.types.known.wrapperspb
public import Proof.google_golang_org.protobuf.types.known.wrapperspb.PbOwnFreeze

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI google_golang_org.protobuf.types.known EtcdPb WrappersPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [pkg_wr : google_golang_org.protobuf.types.known.wrapperspb.Assumptions]

/-- **A bound on the encoding of a `StringValue` holding `s`** with no unknown fields (protobuf-go's
`Size`): `Value`'s tag (1 byte), its length (a varint, at most 10 bytes) and its bytes; nothing for
an empty `Value` (proto3: a field at its zero value is not encoded). -/
def stringValueWireLen (s : GoString) : Nat := s.length + 11

/-- **The longest `Value` a sender's reply or stream message holds**, below `2 ^ 30` bytes: its
encoding is then below `grpcMsgMax` (`2 ^ 32`), what lets a server that sends `StringValue`s meet
the replies' size bound without the workload premise (`SendBounded`). -/
def stringValueMax : Nat := 2 ^ 30

/-- **The longest `Value` a unary request holds**, below `2 ^ 29` bytes: a handler answering a request
with a slightly longer value (the driver's `Echo`: `v + "#1"`) stays below `stringValueMax`. -/
def stringValueReqMax : Nat := 2 ^ 29

/-- **The store of a `StringValue`**: its `Value` (the literal leaves the other fields zero). -/
def stringValueTree (s : GoString) : VTree :=
  .strct wrapperspb.StringValue.ty [(go!"Value", go.string)] [.leaf #s]

/-- **A sender's `*wrapperspb.StringValue`** holding `s`: its `Value`, below the bound `b`, and no
unknown fields. -/
def stringValueSendB (b : Nat) (l : Loc) (s : GoString) : IProp GF :=
  iprop(∃ v : wrapperspb.StringValue, l ↦ v ∗
    ⌜v.Value' = s ∧ v.unknownFields' = slice.nil ∧ s.length < b⌝)

/-- A sender's reply or stream message (below `stringValueMax`). -/
abbrev stringValueSend : Loc → GoString → IProp GF := stringValueSendB stringValueMax

/-- **The encodings of a unary `StringValue` request holding `s`** (heap-free): `strValEnc` of a content
whose `Value` is `s`, valid UTF-8 and below `stringValueReqMax`, with no unknown fields. -/
def stringValueReqEnc : GoString → List w8 → Prop :=
  wireEncRel (fun c : StrValC => c.value)
    (fun c => models_lab.pbcodec.utf8Valid c.value = true ∧ ufWire strValSchema c.uf ∧ c.uf = [] ∧
      c.value.length < stringValueReqMax)
    strValEnc

/-- **The encodings of a `StringValue` reply or stream message holding `s`** (heap-free): `strValEnc` of a
content whose `Value` is `s`, valid UTF-8 and below `stringValueMax`, with no unknown fields. -/
def stringValueRepEnc : GoString → List w8 → Prop :=
  wireEncRel (fun c : StrValC => c.value)
    (fun c => models_lab.pbcodec.utf8Valid c.value = true ∧ ufWire strValSchema c.uf ∧ c.uf = [] ∧
      c.value.length < stringValueMax)
    strValEnc

/-- **A sender's `*wrapperspb.StringValue` holding `s`**: an owned message
(the instance's `ownC`) whose `Value` is `s`, below the bound `b`, with no unknown fields. -/
def stringValueSendU (b : Nat) (l : Loc) (s : GoString) : IProp GF :=
  iprop(∃ c : StrValC, (pbStrValO (GF := GF)).ownC l c ∗ ⌜c.value = s ∧ c.uf = [] ∧ s.length < b⌝)

/-- **A received `*wrapperspb.StringValue` holding `s`**: a frozen message (the
instance's `roC`) whose `Value` is `s`, below the bound `b`. -/
def stringValueRecvU (b : Nat) (l : Loc) (s : GoString) : IProp GF :=
  iprop(∃ c : StrValC, (pbStrValC (GF := GF)).data.roC l c ∗ ⌜c.value = s ∧ s.length < b⌝)

instance stringValueRecvU_persistent (b : Nat) (l : Loc) (s : GoString) :
    Persistent (stringValueRecvU (GF := GF) b l s) := by
  unfold stringValueRecvU; simp only [pbStrValC_roC]; infer_instance

theorem pbStrValO_ownC_eq : (pbStrValO (GF := GF)).ownC = strValOwnC := rfl

open Iris.ProofMode in
/-- **A sender's literal** (`stringValueSendB`) **is the owned message**: its nil unknown fields hold `[]`. -/
theorem stringValueSendB_sendU (b : Nat) (l : Loc) (s : GoString) :
    stringValueSendB (GF := GF) b l s ⊢ stringValueSendU b l s := by
  unfold stringValueSendB stringValueSendU
  simp only [pbStrValO_ownC_eq]
  iintro ⟨%v, Hl, %Hv⟩
  obtain ⟨rfl, hnil, hlen⟩ := Hv
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hnil]
  iexists (⟨v.Value', []⟩ : StrValC)
  isplitl [Hl Hu]
  · iapply (strValOwnC_intro l v (DFrac.own 1) [] (ufWire_nil _))
    isplitl [Hl]
    · iexact Hl
    · iexact Hu
  · ipureintro; exact ⟨rfl, rfl, hlen⟩

open Iris.ProofMode in
/-- **A received message's `Value`**, read-only: the frozen message's cell. -/
theorem stringValueRecvU_recv (b : Nat) (l : Loc) (s : GoString) :
    stringValueRecvU (GF := GF) b l s ⊢
      iprop(⌜l ≠ null⌝ ∗ ⌜s.length < b⌝ ∗ structFieldRef wrapperspb.StringValue go!"Value" l ↦□ s) := by
  unfold stringValueRecvU
  simp only [pbStrValC_roC]
  unfold strValRoC strValCells strValFields
  iintro ⟨%c, ⟨%Hnn, #Hc, -, -⟩, %Hc⟩
  obtain ⟨rfl, hlen⟩ := Hc
  isplitr
  · ipureintro; exact Hnn
  isplitr
  · ipureintro; exact hlen
  iexact Hc

open Iris.ProofMode in
/-- **An owned message's struct**: its `Value`, below the bound, its unknown fields a slice holding no bytes
(not `slice.nil`: an empty non-nil slice holds `[]` too). -/
theorem stringValueSendU_fields (b : Nat) (l : Loc) (s : GoString) :
    stringValueSendU (GF := GF) b l s ⊢
      ∃ v : wrapperspb.StringValue, l ↦ v ∗ (∃ du, v.unknownFields' ↦*{du} ([] : List w8)) ∗
        ⌜v.Value' = s ∧ s.length < b⌝ := by
  unfold stringValueSendU
  simp only [pbStrValO_ownC_eq]
  unfold strValOwnC strValOwnAt strValOwnV
  iintro ⟨%c, ⟨%sc, %v, Hl, ⟨Hu, %Hv⟩, -⟩, %Hc⟩
  obtain ⟨hval, huf, hlen⟩ := Hc
  iexists v
  iframe Hl
  isplitl [Hu]
  · rw [← huf]; iexact Hu
  · ipureintro; exact ⟨Hv.1.trans hval, hlen⟩

/-- **A `StringValue` whose `Value` is below `stringValueMax` fits gRPC's message bound** (what a
sender's reply or stream message, `stringValueSend`, gives; `pbStringValueS`'s and `pbStringValueRT`'s
`wireLen` is `stringValueWireLen`): the size reasoning stays with the model, its clients apply this. -/
theorem stringValueWireLen_lt {m : GoString} (h : m.length < stringValueMax) :
    stringValueWireLen m < grpcMsgMax := by
  simp only [stringValueWireLen, grpcMsgMax]
  simp only [stringValueMax] at h
  omega

open Iris.ProofMode

/-- **A `*wrapperspb.StringValue` as a unary method's request**: its `Value`, below `stringValueReqMax`;
received, a frozen message (not `null`: the generated handler decodes into its own `new(Msg)`). -/
def pbStringValue : ProtoMsg GF where
  ty := wrapperspb.StringValue.ty
  M := GoString
  tree := stringValueTree
  enc := some stringValueReqEnc
  send := stringValueSendU stringValueReqMax
  wireLen := stringValueWireLen
  recv := stringValueRecvU stringValueReqMax
  recv_persistent l m := stringValueRecvU_persistent _ l m
  blank l := iprop(l ↦ (zero_val wrapperspb.StringValue))
  own l := iprop(∃ v : wrapperspb.StringValue, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- **A `*wrapperspb.StringValue` as a unary method's reply**: its `Value`, below `stringValueMax`;
received, a frozen message. -/
def pbStringValueR : ProtoMsg GF where
  ty := wrapperspb.StringValue.ty
  M := GoString
  tree := stringValueTree
  enc := some stringValueRepEnc
  send := stringValueSendU stringValueMax
  wireLen := stringValueWireLen
  recv := stringValueRecvU stringValueMax
  recv_persistent l m := stringValueRecvU_persistent _ l m
  blank l := iprop(l ↦ (zero_val wrapperspb.StringValue))
  own l := iprop(∃ v : wrapperspb.StringValue, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- **A `*wrapperspb.StringValue` on a stream**: its `Value`, sent below `stringValueMax` with no unknown
fields; received, the whole message owned, again with no unknown fields (a sender's message: `recv` is
`send`). -/
abbrev pbStringValueS : StreamMsg GF where
  ty := wrapperspb.StringValue.ty
  M := GoString
  cnt := inferInstance
  tree := stringValueTree
  enc := some stringValueRepEnc
  send := stringValueSendU stringValueMax
  wireLen := stringValueWireLen
  recv := stringValueSendU stringValueMax
  own l := iprop(∃ v : wrapperspb.StringValue, l ↦ v)

/-- **`pbStringValue` with its store.** -/
def pbStringValueT : ProtoMsgT GF :=
  { pbStringValue with }

/-- **`pbStringValueR` with its store.** -/
def pbStringValueRT : ProtoMsgT GF :=
  { pbStringValueR with }

/-- **`pbStringValueS` with its store.** -/
def pbStringValueST : StreamMsgT GF :=
  { pbStringValueS with }

/-- **grpc may use the unary models** (proved in `StringValueCodecOkLinked.lean`; a proof takes it as a
premise). -/
abbrev pbStringValueUnaryOk : Prop :=
  grpcReqOk (pbStringValueT (GF := GF)) ∧ grpcRepOk (pbStringValueRT (GF := GF))

/-- **grpc may use the stream model** (as `pbStringValueUnaryOk`). -/
abbrev pbStringValueStreamOk : Prop :=
  streamReqOk (pbStringValueST (GF := GF)) ∧ streamRepOk (pbStringValueST (GF := GF))

/-! ## The models are satisfiable -/

/-- A sender's message is not `null`. -/
theorem stringValueSendU_null (b : Nat) (m : GoString) : stringValueSendU (GF := GF) b null m ⊢ False := by
  refine (stringValueSendU_fields b null m).trans ?_
  iintro ⟨%v, Hp, -⟩
  ihave %H := typedPointsto_not_null $$ Hp
  exact absurd rfl H

/-- A sender's message is below its bound. -/
theorem stringValueSendU_len (b : Nat) (l : Loc) (m : GoString) :
    stringValueSendU (GF := GF) b l m ⊢ stringValueSendU b l m ∗ ⌜m.length < b⌝ := by
  unfold stringValueSendU
  iintro ⟨%c, Hc, %Hc⟩
  isplitl [Hc]
  · iexists c; iframe Hc; ipureintro; exact Hc
  · ipureintro; exact Hc.2.2

/-- **The store gives the decoded message, owned.** -/
theorem stringValue_store (b : Nat) (ls l : Loc) (m : GoString) :
    stringValueSendU (GF := GF) b ls m ∗ (∃ v : wrapperspb.StringValue, l ↦ v) ⊢
      WP (storeInto wrapperspb.StringValue.ty l (stringValueTree m))
        {{ _v, stringValueSendU b ls m ∗ stringValueSendU b l m }} := by
  iintro ⟨Hs, ⟨%x0, Hl⟩⟩
  icases stringValueSendU_len b ls m $$ Hs with ⟨Hs, %Hlen⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := wrapperspb.StringValue)
    (ty := wrapperspb.StringValue.ty) l x0)
  simp only [stringValueTree, treeWp, treeWpL, isPanic_intoVal]
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  imodintro
  iframe Hs
  iapply stringValueSendB_sendU
  unfold stringValueSendB
  iexists _
  iframe Hl
  ipureintro; exact ⟨rfl, rfl, Hlen⟩

/-- An owned message freezes. -/
theorem stringValueSendU_freeze (b : Nat) (l : Loc) (m : GoString) :
    stringValueSendU (GF := GF) b l m ⊢ |={⊤}=> stringValueRecvU b l m := by
  unfold stringValueSendU stringValueRecvU
  iintro ⟨%c, Hc, %Hc⟩
  imod strValOwnC_freeze l c ⊤ $$ Hc with Hr
  imodintro
  iexists c
  iframe Hr
  ipureintro; exact ⟨Hc.1, Hc.2.2⟩

/-- **The store gives the decoded message, frozen.** -/
theorem stringValue_storeRo (b : Nat) (ls l : Loc) (m : GoString) :
    stringValueSendU (GF := GF) b ls m ∗ (∃ v : wrapperspb.StringValue, l ↦ v) ⊢
      WP (storeInto wrapperspb.StringValue.ty l (stringValueTree m))
        {{ _v, stringValueSendU b ls m ∗ stringValueRecvU b l m }} := by
  have h : stringValueSendU (GF := GF) b ls m ∗ stringValueSendU b l m ⊢
      |={⊤}=> (stringValueSendU b ls m ∗ stringValueRecvU b l m) := by
    iintro ⟨Hs, Hl⟩
    imod stringValueSendU_freeze b l m $$ Hl with Hl
    imodintro
    iframe
  iintro H
  iapply wp_fupd
  iapply ((stringValue_store b ls l m).trans (wp_mono fun _ => h))
  iexact H

/-- **`pbStringValueT`'s request model is satisfiable.** -/
theorem pbStringValueT_reqSat : (pbStringValueT (GF := GF)).ReqSat := by
  refine ⟨⟨wrapperspb.StringValue, inferInstance, inferInstance,
      (inferInstance : IntoValTyped wrapperspb.StringValue wrapperspb.StringValue.ty), fun l => .rfl⟩,
    ⟨wrapperspb.StringValue, inferInstance, inferInstance,
      (inferInstance : IntoValTyped wrapperspb.StringValue wrapperspb.StringValue.ty), fun l => .rfl⟩,
    stringValueSendU_null _, ?_⟩
  intro ls l m
  change GoString at m
  have h : stringValueSendU (GF := GF) stringValueReqMax ls m ∗ ⌜stringValueWireLen m < grpcMsgMax⌝ ∗
      l ↦ (zero_val wrapperspb.StringValue) ⊢
      stringValueSendU stringValueReqMax ls m ∗ (∃ v : wrapperspb.StringValue, l ↦ v) := by
    iintro ⟨Hs, -, Hl⟩
    iframe Hs
    iexists _; iexact Hl
  refine h.trans ((stringValue_storeRo stringValueReqMax ls l m).trans (wp_mono fun _ => ?_))
  change stringValueSendU stringValueReqMax ls m ∗ stringValueRecvU stringValueReqMax l m ⊢
    stringValueSendU stringValueReqMax ls m ∗ stringValueRecvU stringValueReqMax l m ∗ iprop(True)
  iintro ⟨Hs, Hr⟩
  iframe

theorem pbStringValueT_wireLen_ok :
    ∃ m, (pbStringValueT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨[], by simp [pbStringValueT, pbStringValue, stringValueWireLen, grpcMsgMax]⟩

/-- **`pbStringValueRT`'s reply model is satisfiable.** -/
theorem pbStringValueRT_repSat : (pbStringValueRT (GF := GF)).RepSat := by
  apply ProtoMsgT.repSat_of_recvOwn_true _ (fun _ _ => rfl)
  refine ⟨⟨wrapperspb.StringValue, inferInstance, inferInstance,
      (inferInstance : IntoValTyped wrapperspb.StringValue wrapperspb.StringValue.ty), fun l => .rfl⟩,
    ⟨wrapperspb.StringValue, inferInstance, inferInstance,
      (inferInstance : IntoValTyped wrapperspb.StringValue wrapperspb.StringValue.ty), fun l => .rfl⟩,
    stringValueSendU_null _, ?_⟩
  intro ls l m
  exact stringValue_storeRo stringValueMax ls l m

/-- **`pbStringValueST`'s request model is satisfiable.** -/
theorem pbStringValueST_reqSat : (pbStringValueST (GF := GF)).ReqSat := by
  refine ⟨⟨wrapperspb.StringValue, inferInstance, inferInstance,
      (inferInstance : IntoValTyped wrapperspb.StringValue wrapperspb.StringValue.ty), fun l => .rfl⟩,
    stringValueSendU_null _, ?_⟩
  intro ls l m
  change GoString at m
  refine .trans ?_ (stringValue_store stringValueMax ls l m)
  change stringValueSendU stringValueMax ls m ∗ ⌜_⌝ ∗ (∃ v : wrapperspb.StringValue, l ↦ v) ⊢ _
  iintro ⟨Hs, -, Hl⟩
  iframe

/-- **A stream's `StringValue` request fits a gRPC message** (rule 7's witness that `wireLen` is not
the default). -/
theorem pbStringValueST_wireLen_ok :
    ∃ m, (pbStringValueST (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨[], by simp [pbStringValueST, pbStringValueS, stringValueWireLen, grpcMsgMax]⟩

/-- **`pbStringValueST`'s reply model is satisfiable.** -/
theorem pbStringValueST_repSat : (pbStringValueST (GF := GF)).RepSat := by
  refine ⟨⟨wrapperspb.StringValue, inferInstance, inferInstance,
      (inferInstance : IntoValTyped wrapperspb.StringValue wrapperspb.StringValue.ty), fun l => .rfl⟩,
    stringValueSendU_null _, ?_⟩
  intro ls l m
  exact stringValue_store stringValueMax ls l m

end defs

end EtcdGrove
end Perennial

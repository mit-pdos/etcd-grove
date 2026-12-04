/-
**`StringValue`'s grpc request model as protobuf's codec** (#81 K-a2, step S5, 2026-12-04; design
`grpc/ka1/DESIGN.md` §2.2, §2.5): the bridge `CodecAtE` from the unary request model to the instance
`pbStrValC`/`pbStrValO` (`PbStringValue.lean`), read through the content's `value`.

**The template of S6's restated models** (lead 7, 2026-12-04; direction approved by coordinator-E, #81
7421090393): a model's `send` and `recv` are written over the instance's exported predicates, never over the
generated struct's fields or protobuf's runtime:
- `send` (an owned message): `∃ c, O.ownC l c ∗ ⌜toM c = m ∧ c.uf = [] ∧ bounds⌝` (`stringValueSendU`). No
  UTF-8 conjunct: a content that does not marshal makes `Marshal` fail (question B, answer (ii)).
- `recv` (persistent): `∃ c, I.data.roC l c ∗ ⌜toM c = m ∧ bounds⌝` (`stringValueRecvU`). The decoded
  message is owned (`decC ⊢ |={E}=> ownC`, `PbOwnedOk`), so the receive clause freezes it: the instance's freeze law
  `ownC l c ⊢ |={⊤}=> roC l c`, #37's (#81 7421134676), is a hypothesis (`hfz`) until it lands.
`blank`, `own` and `wireLen` stay `pbStringValue`'s. The old `send` implies the new one
(`stringValueSendB_sendU`: a literal's nil unknown fields hold `[]`) and the new `recv` the old one
(`stringValueRecvU_recv`: the frozen cells), so at the switch the producers of `send` and the consumers of
`recv` keep their proofs through these two lemmas. The wire's encodings `stringValueReqEnc` are heap-free
(`wireEncRel` over `StrValC`, `strValEnc` and pure predicates).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCodec
public import Proof.google_golang_org.protobuf.types.known.wrapperspb.PerTypeStringValue
public import Proof.google_golang_org.protobuf.types.known.wrapperspb.PbStringValue
public import Proof.google_golang_org.protobuf.proto.WireSize

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI google_golang_org.protobuf.types.known EtcdPb WrappersPb

/-- **The encodings of a unary `StringValue` request holding `s`** (heap-free): `strValEnc` of a content
whose `Value` is `s`, valid UTF-8 and below `stringValueReqMax`, with no unknown fields. -/
def stringValueReqEnc : GoString → List w8 → Prop :=
  wireEncRel (fun c : StrValC => c.value)
    (fun c => models_lab.pbcodec.utf8Valid c.value = true ∧ ufWire strValSchema c.uf ∧ c.uf = [] ∧
      c.value.length < stringValueReqMax)
    strValEnc

/-- A `StringValue` with no unknown fields and a `Value` below `2 ^ 63` is at most `stringValueWireLen`. -/
theorem strValSize_le_wireLen (s : GoString) (h : s.length < 2 ^ 63) :
    strValSize ⟨s, []⟩ ≤ stringValueWireLen s := by
  have h128 : (2 : Nat) ^ 63 ≤ 128 ^ (9 + 1) := by decide
  have hv : varintSize s.length ≤ 10 :=
    varintSize_le_of_lt128 9 s.length (Nat.lt_of_lt_of_le h h128)
  unfold strValSize stringValueWireLen EtcdPb.lenSize
  simp only [List.length_nil, Nat.add_zero]
  split <;> omega

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [pkg_wr : google_golang_org.protobuf.types.known.wrapperspb.Assumptions]

/-- **A sender's `*wrapperspb.StringValue` holding `s`** (S6's restated `send`): an owned message
(the instance's `ownC`) whose `Value` is `s`, below the bound `b`, with no unknown fields. -/
def stringValueSendU (b : Nat) (l : Loc) (s : GoString) : IProp GF :=
  iprop(∃ c : StrValC, (pbStrValO (GF := GF)).ownC l c ∗ ⌜c.value = s ∧ c.uf = [] ∧ s.length < b⌝)

/-- **A received `*wrapperspb.StringValue` holding `s`** (S6's restated `recv`): a frozen message (the
instance's `roC`) whose `Value` is `s`, below the bound `b`. -/
def stringValueRecvU (b : Nat) (l : Loc) (s : GoString) : IProp GF :=
  iprop(∃ c : StrValC, (pbStrValC (GF := GF)).data.roC l c ∗ ⌜c.value = s ∧ s.length < b⌝)

instance stringValueRecvU_persistent (b : Nat) (l : Loc) (s : GoString) :
    Persistent (stringValueRecvU (GF := GF) b l s) := by
  unfold stringValueRecvU; simp only [pbStrValC_roC]; infer_instance

/-- **`pbStringValue` restated over the instance** (`stringValueSendU`, `stringValueRecvU`). -/
def pbStringValueU : ProtoMsg GF :=
  { pbStringValue with send := stringValueSendU stringValueReqMax,
                       recv := stringValueRecvU stringValueReqMax,
                       recv_persistent := fun l m => stringValueRecvU_persistent _ l m }

theorem pbHeld_strVal_own (l : Loc) (c : StrValC) :
    pbHeld (pbStrValC (GF := GF)) pbStrValO PbHold.own l c = strValOwnC l c := rfl

theorem pbStrValO_ownC_eq : (pbStrValO (GF := GF)).ownC = strValOwnC := rfl

theorem pbStringValueU_send : (pbStringValueU (GF := GF)).send = stringValueSendU stringValueReqMax := rfl

theorem pbStringValueU_recv : (pbStringValueU (GF := GF)).recv = stringValueRecvU stringValueReqMax := rfl

open Iris.ProofMode in
/-- **The old `send` gives the restated one** (a producer's proof is kept at the switch): a literal's nil
unknown fields hold `[]`. -/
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
/-- **The restated `recv` gives the old one** (a consumer's proof is kept at the switch): the frozen
message's `Value` cell. -/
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

/-- **The instance's freeze law** (#37's, to come: #81 7421134676): an owned `StringValue` can be frozen.
A hypothesis of the bridge until it lands. -/
abbrev strValFreezeLaw : Prop :=
  ∀ (l : Loc) (c : StrValC),
    (pbStrValO (GF := GF)).ownC l c ⊢ |={⊤}=> (pbStrValC (GF := GF)).data.roC l c

open Iris.ProofMode in
/-- **The unary `StringValue` request model, restated, is protobuf's codec at `pbStrValC`** (given the
instance's freeze law). -/
theorem pbStringValueU_codecAt (hfz : strValFreezeLaw (GF := GF)) :
    (pbStringValueU (GF := GF)).CodecAtE stringValueReqEnc pbStrValC pbStrValO (fun c => c.value) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro m bs ⟨c, rfl, ⟨hu8, huf, -, -⟩, rfl⟩
    exact ⟨c, rfl, hu8, (pbStrValC_ufValid c).2 huf, rfl⟩
  · -- the sender's message
    intro l s
    rw [pbStringValueU_send]
    unfold stringValueSendU
    simp only [pbStrValO_ownC_eq]
    iintro ⟨%c, Hc, %Hv⟩
    obtain ⟨rfl, huf, hlen⟩ := Hv
    iexists PbHold.own, c
    rw [pbHeld_strVal_own]
    isplitr
    · ipureintro
      refine ⟨rfl, fun hm => ⟨c, rfl, ⟨hm, ?_, huf, hlen⟩, rfl⟩, fun _ => ?_⟩
      · rw [huf]; exact ufWire_nil _
      · have hc : c = ⟨c.value, []⟩ := by cases c; simp only at huf ⊢; rw [huf]
        rw [hc]
        exact strValSize_le_wireLen c.value (by simp only [stringValueReqMax] at hlen; omega)
    isplitl [Hc]
    · iexact Hc
    · iintro H
      iexists c
      iframe H
      ipureintro; exact ⟨rfl, huf, hlen⟩
  · -- a blank message is any owned message
    intro l
    change iprop(l ↦ (zero_val wrapperspb.StringValue)) ⊢ strValAny l
    unfold strValAny
    iintro H; iexists _; iexact H
  · -- an owned message is any owned message
    intro l
    exact .rfl
  · -- the decoded message: owned, frozen by the instance's law
    intro l c _ _ henc
    obtain ⟨c', hc'v, ⟨-, -, -, hlen⟩, -⟩ := henc
    have hcv : c'.value = c.value := hc'v
    have hlenc : List.length (StrValC.value c) < stringValueReqMax := by rw [← hcv]; exact hlen
    have hfz' : strValOwnC l c ⊢ |={⊤}=> strValRoC l c := hfz l c
    change strValOwnC l c ⊢ |={⊤}=> stringValueRecvU stringValueReqMax l c.value ∗ iprop(True)
    iintro H
    ihave Hr := hfz' $$ H
    imod Hr with Hr
    imodintro
    isplitl
    · unfold stringValueRecvU
      simp only [pbStrValC_roC]
      iexists c
      iframe Hr
      ipureintro; exact ⟨rfl, hlenc⟩
    · ipureintro; trivial

end defs

end EtcdGrove
end Perennial

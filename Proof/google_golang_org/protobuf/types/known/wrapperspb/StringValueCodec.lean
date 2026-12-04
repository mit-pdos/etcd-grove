/-
**`StringValue`'s grpc request model as protobuf's codec** (#81 K-a2, step S5, 2026-12-04; design
`grpc/ka1/DESIGN.md` §2.2, §2.5): the bridge `CodecAtE` from the unary request model to the instance
`pbStrValC`/`pbStrValO` (`PbStringValue.lean`), read through the content's `value`.

**Not for `pbStringValueT` as it stands.** Its `send` (`stringValueSendB`) pins the unknown fields' slice
to `slice.nil` and leaves the `Value` unconstrained, and `CodecAtE`'s send clause cannot be met by it:
- the codec gives the message back as the instance's owned predicate (`strValOwnC`, the unknown fields'
  slice holding `[]` at some fraction), from which `unknownFields' = slice.nil` does not follow, so the
  wand back to `send` is not provable;
- the codec marshals only a content that `marshals` (a `Value` of valid UTF-8, protobuf-go's proto3 check),
  which `send` does not say.
So the bridge is proved for `pbStringValueU`, `pbStringValue` with the `send` the switch (S6) would give
it (`stringValueSendU`: the unknown fields `[]` at some fraction in place of `nil`, and the `Value` valid
UTF-8); `recv`, `blank`, `own` and `wireLen` are `pbStringValue`'s own. The wire's encodings
`stringValueReqEnc` are heap-free (`wireEncRel` over `StrValC`, `strValEnc` and pure predicates).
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

/-- **A sender's `*wrapperspb.StringValue` holding `s`, as the switch would pin it** (proposed): its
`Value`, valid UTF-8 and below the bound `b`, and no unknown fields (their slice holding `[]`). -/
def stringValueSendU (b : Nat) (l : Loc) (s : GoString) : IProp GF :=
  iprop(∃ v : wrapperspb.StringValue, l ↦ v ∗ (∃ du, v.unknownFields' ↦*{du} ([] : List w8)) ∗
    ⌜v.Value' = s ∧ models_lab.pbcodec.utf8Valid s = true ∧ s.length < b⌝)

/-- **`pbStringValue` with the `send` the switch would give it** (`stringValueSendU`). -/
def pbStringValueU : ProtoMsg GF :=
  { pbStringValue with send := stringValueSendU stringValueReqMax }

theorem pbHeld_strVal_own (l : Loc) (c : StrValC) :
    pbHeld (pbStrValC (GF := GF)) pbStrValO PbHold.own l c = strValOwnC l c := rfl

theorem pbStringValueU_send : (pbStringValueU (GF := GF)).send = stringValueSendU stringValueReqMax := rfl

open Iris.ProofMode in
/-- The owned `StringValue` holding `s` and no unknown fields is a sender's message again. -/
theorem strValOwnC_sendU (l : Loc) (s : GoString) (hu8 : models_lab.pbcodec.utf8Valid s = true)
    (hlen : s.length < stringValueReqMax) :
    strValOwnC (GF := GF) l ⟨s, []⟩ ⊢ stringValueSendU stringValueReqMax l s := by
  unfold strValOwnC strValOwnAt strValOwnV stringValueSendU
  iintro ⟨%sc, %v', Hl', ⟨⟨%du', Hu'⟩, %Hv'⟩, -⟩
  iexists v'
  iframe Hl'
  isplitl [Hu']
  · iexists du'; iexact Hu'
  ipureintro
  exact ⟨Hv'.1, hu8, hlen⟩

open Iris.ProofMode in
/-- **The unary `StringValue` request model (with the switch's `send`) is protobuf's codec at
`pbStrValC`.** -/
theorem pbStringValueU_codecAt :
    (pbStringValueU (GF := GF)).CodecAtE stringValueReqEnc pbStrValC pbStrValO (fun c => c.value) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro m bs ⟨c, rfl, ⟨hu8, huf, -, -⟩, rfl⟩
    exact ⟨c, rfl, hu8, (pbStrValC_ufValid c).2 huf, rfl⟩
  · -- the sender's message
    intro l s
    change stringValueSendU stringValueReqMax l s ⊢ _
    unfold stringValueSendU
    iintro ⟨%v, Hl, ⟨%du, Hu⟩, %Hv⟩
    obtain ⟨rfl, hu8, hlen⟩ := Hv
    iexists PbHold.own, (⟨v.Value', []⟩ : StrValC)
    rw [pbHeld_strVal_own, pbStringValueU_send]
    isplitr
    · ipureintro
      refine ⟨rfl, hu8, ⟨⟨v.Value', []⟩, rfl, ⟨hu8, ufWire_nil _, rfl, hlen⟩, rfl⟩, fun _ => ?_⟩
      exact strValSize_le_wireLen v.Value' (by simp only [stringValueReqMax] at hlen; omega)
    isplitl [Hl Hu]
    · iapply (strValOwnC_intro l v du [] (ufWire_nil _))
      iframe
    · iintro H
      iapply (strValOwnC_sendU l v.Value' hu8 hlen)
      iexact H
  · -- a blank message is any owned message
    intro l
    change iprop(l ↦ (zero_val wrapperspb.StringValue)) ⊢ strValAny l
    unfold strValAny
    iintro H; iexists _; iexact H
  · -- an owned message is any owned message
    intro l
    exact .rfl
  · -- the decoded message
    intro l c _ _ henc
    obtain ⟨c', hc'v, ⟨-, -, -, hlen⟩, -⟩ := henc
    have hcv : (c : StrValC).value = c'.value := hc'v.symm
    have hlenc : List.length (StrValC.value c) < stringValueReqMax := by rw [hcv]; exact hlen
    change strValOwnC l c ⊢ |={⊤}=> (iprop(⌜l ≠ null⌝ ∗ ⌜c.value.length < stringValueReqMax⌝ ∗
      structFieldRef wrapperspb.StringValue go!"Value" l ↦□ c.value) ∗ iprop(True))
    unfold strValOwnC strValOwnAt strValOwnV
    iintro ⟨%sc, %v, Hl, ⟨-, %Hv⟩, -⟩
    ihave %Hnn := typedPointsto_not_null $$ Hl
    icases typedPointsto_split _ _ _ $$ Hl with Hl
    simp only [TypedPointsto.typedPointstoDef]
    icases Hl with ⟨-, HN, -, -, -⟩
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HN with #HN
    imodintro
    rw [← Hv.1]
    isplitr
    · isplitr
      · ipureintro; exact Hnn
      isplitr
      · ipureintro; rw [Hv.1]; exact hlenc
      iframe HN
    · ipureintro; trivial

end defs

end EtcdGrove
end Perennial

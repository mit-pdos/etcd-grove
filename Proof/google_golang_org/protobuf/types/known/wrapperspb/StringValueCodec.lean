/-
**`StringValue`'s unary request model is protobuf's codec** (#81 K-a2): `pbStringValue_codecAt`, the bridge from
`pbStringValue` (`PerTypeStringValue.lean`) to protobuf's instance `pbStrValC`. The replies' and the stream's
are in `StringValueReplyCodec.lean`.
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

theorem pbHeld_strVal_own (l : Loc) (c : StrValC) :
    pbHeld (pbStrValC (GF := GF)) pbStrValO PbHold.own l c = strValOwnC l c := rfl

theorem pbStringValue_send : (pbStringValue (GF := GF)).send = stringValueSendU stringValueReqMax := rfl

open Iris.ProofMode in
/-- **The unary `StringValue` request model is protobuf's codec at `pbStrValC`**. -/
theorem pbStringValue_codecAt :
    (pbStringValue (GF := GF)).CodecAtE stringValueReqEnc pbStrValC pbStrValO (fun c => c.value) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro m bs ⟨c, rfl, ⟨hu8, huf, -, -⟩, rfl⟩
    exact ⟨c, rfl, hu8, (pbStrValC_ufValid c).2 huf, rfl⟩
  · -- the sender's message
    intro l s
    rw [pbStringValue_send]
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
  · -- the decoded message: owned, frozen
    intro l c _ _ henc
    obtain ⟨c', hc'v, ⟨-, -, -, hlen⟩, -⟩ := henc
    have hcv : c'.value = c.value := hc'v
    have hlenc : List.length (StrValC.value c) < stringValueReqMax := by rw [← hcv]; exact hlen
    have hfz' : strValOwnC (GF := GF) l c ⊢ |={⊤}=> strValRoC l c := strValOwnC_freeze l c ⊤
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

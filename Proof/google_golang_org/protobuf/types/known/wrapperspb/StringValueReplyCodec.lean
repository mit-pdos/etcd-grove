/-
**`StringValue`'s unary reply and stream models are protobuf's codec** (#81 K-a2): `pbStringValueR_codecAt`,
`pbStringValueS_codecAt`, as `StringValueCodec.lean`'s for the request.
-/
module

public import Proof.google_golang_org.protobuf.types.known.wrapperspb.StringValueCodec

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

theorem pbStringValueR_send :
    (pbStringValueR (GF := GF)).send = stringValueSendU stringValueMax := rfl
theorem pbStringValueS_send :
    (pbStringValueS (GF := GF)).send = stringValueSendU stringValueMax := rfl

/-- The decoded content is the sender's: a content of the wire's encoding without unknown fields, and the
encoding determines the content. -/
theorem strVal_dec_eq (c : StrValC) (b : Nat)
    (huniq : ∀ c₀ : StrValC, (pbStrValC (GF := GF)).data.marshals ((pbStrValC (GF := GF)).data.modelOf c₀) →
      (pbStrValC (GF := GF)).data.ufValid c₀ →
      pbEncC (pbStrValC (GF := GF)) c₀ = pbEncC (pbStrValC (GF := GF)) c → c₀ = c)
    (henc : wireEncRel (fun c : StrValC => c.value)
      (fun c => models_lab.pbcodec.utf8Valid c.value = true ∧ ufWire strValSchema c.uf ∧ c.uf = [] ∧
        c.value.length < b) strValEnc c.value (pbEncC (pbStrValC (GF := GF)) c)) :
    c.uf = [] ∧ c.value.length < b := by
  obtain ⟨c', -, ⟨hu8, huf, hnil, hlen⟩, hbs⟩ := henc
  have hc : c' = c := huniq c' hu8 ((pbStrValC_ufValid c').2 huf) hbs.symm
  subst hc
  exact ⟨hnil, hlen⟩

open Iris.ProofMode in
/-- **The unary `StringValue` reply model is protobuf's codec at `pbStrValC`**. -/
theorem pbStringValueR_codecAt :
    (pbStringValueR (GF := GF)).CodecAtE stringValueRepEnc pbStrValC pbStrValO (fun c => c.value) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro m bs ⟨c, rfl, ⟨hu8, huf, -, -⟩, rfl⟩
    exact ⟨c, rfl, hu8, (pbStrValC_ufValid c).2 huf, rfl⟩
  · -- the sender's message
    intro l s
    rw [pbStringValueR_send]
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
        exact strValSize_le_wireLen c.value (by simp only [stringValueMax] at hlen; omega)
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
    have hlenc : List.length (StrValC.value c) < stringValueMax := by rw [← hcv]; exact hlen
    have hfz' : strValOwnC (GF := GF) l c ⊢ |={⊤}=> strValRoC l c := strValOwnC_freeze l c ⊤
    change strValOwnC l c ⊢ |={⊤}=> stringValueRecvU stringValueMax l c.value ∗ iprop(True)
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

open Iris.ProofMode in
/-- **The `StringValue` stream model is protobuf's codec at `pbStrValC`** (no freeze law: the
received message is owned). -/
theorem pbStringValueS_codecAt :
    (pbStringValueS (GF := GF)).CodecAtE stringValueRepEnc pbStrValC pbStrValO (fun c => c.value) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro m bs ⟨c, rfl, ⟨hu8, huf, -, -⟩, rfl⟩
    exact ⟨c, rfl, hu8, (pbStrValC_ufValid c).2 huf, rfl⟩
  · -- the sender's message
    intro l s
    rw [pbStringValueS_send]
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
        exact strValSize_le_wireLen c.value (by simp only [stringValueMax] at hlen; omega)
    isplitl [Hc]
    · iexact Hc
    · iintro H
      iexists c
      iframe H
      ipureintro; exact ⟨rfl, huf, hlen⟩
  · -- an owned message is any owned message
    intro l
    exact .rfl
  · -- the decoded message: owned, the sender's content
    intro l c _ huniq henc
    obtain ⟨huf, hlen⟩ := strVal_dec_eq c stringValueMax huniq henc
    change strValOwnC l c ⊢ |={⊤}=> stringValueSendU stringValueMax l c.value
    iintro H
    imodintro
    unfold stringValueSendU
    simp only [pbStrValO_ownC_eq]
    iexists c
    iframe H
    ipureintro; exact ⟨rfl, huf, hlen⟩

end defs

end EtcdGrove
end Perennial

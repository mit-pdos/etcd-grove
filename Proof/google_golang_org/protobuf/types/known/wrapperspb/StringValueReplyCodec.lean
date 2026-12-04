/-
**`StringValue`'s grpc reply and stream models as protobuf's codec** (#81 K-a2, step S6, 2026-12-04; the
template `StringValueCodec.lean`): the unary reply model `pbStringValueR` and the stream model
`pbStringValueS` (`PerTypeStringValue.lean`), restated over the instance `pbStrValC`/`pbStrValO`
(`PbStringValue.lean`), read through the content's `value`.

- **Unary reply** (`pbStringValueRU`): the template's restated `send`/`recv` at the reply's bound
  `stringValueMax` (`stringValueSendU`, `stringValueRecvU`); the decoded message is frozen by the instance's
  freeze law (a hypothesis, `strValFreezeLaw`). The compat lemmas are the template's
  (`stringValueSendB_sendU`, `stringValueRecvU_recv`, both stated for any bound).
- **Stream** (`pbStringValueSU`): a stream's received message is owned and is a sender's message again (the
  old model's `recv = send`), so the restated `recv` is the restated `send`, `stringValueSendU stringValueMax`
  (the instance's `ownC`, no unknown fields); no freeze law. The decoded content's unknown fields are `[]`
  because the wire's encoding is the encoding of a content without them, and the encoding determines the
  content (the receive clause's uniqueness premise). Compat: `stringValueSendB_sendU` both ways in
  (the old `recv` is the old `send`); out (`stringValueSendU_sendB`, a consumer's proof kept at the switch),
  the owned message gives the old `send` back, its unknown fields as a slice holding `[]` (not `nil`).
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

/-- **The encodings of a `StringValue` reply or stream message holding `s`** (heap-free): `strValEnc` of a
content whose `Value` is `s`, valid UTF-8 and below `stringValueMax`, with no unknown fields. -/
def stringValueRepEnc : GoString → List w8 → Prop :=
  wireEncRel (fun c : StrValC => c.value)
    (fun c => models_lab.pbcodec.utf8Valid c.value = true ∧ ufWire strValSchema c.uf ∧ c.uf = [] ∧
      c.value.length < stringValueMax)
    strValEnc

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [pkg_wr : google_golang_org.protobuf.types.known.wrapperspb.Assumptions]

/-- **`pbStringValueR` restated over the instance** (`stringValueSendU`, `stringValueRecvU` at
`stringValueMax`). -/
def pbStringValueRU : ProtoMsg GF :=
  { pbStringValueR with send := stringValueSendU stringValueMax,
                        recv := stringValueRecvU stringValueMax,
                        recv_persistent := fun l m => stringValueRecvU_persistent _ l m }

/-- **`pbStringValueS` restated over the instance**: sent and received, an owned message
(`stringValueSendU stringValueMax`). -/
def pbStringValueSU : StreamMsg GF :=
  { pbStringValueS with send := stringValueSendU stringValueMax,
                        recv := stringValueSendU stringValueMax }

theorem pbStringValueRU_send :
    (pbStringValueRU (GF := GF)).send = stringValueSendU stringValueMax := rfl
theorem pbStringValueRU_recv :
    (pbStringValueRU (GF := GF)).recv = stringValueRecvU stringValueMax := rfl
theorem pbStringValueSU_send :
    (pbStringValueSU (GF := GF)).send = stringValueSendU stringValueMax := rfl
theorem pbStringValueSU_recv :
    (pbStringValueSU (GF := GF)).recv = stringValueSendU stringValueMax := rfl

open Iris.ProofMode in
/-- **The restated owned message gives the old `send` back, up to its unknown fields' slice** (the stream's
consumers of `recv`, which was `send`): the struct, its `Value`, below the bound, its unknown fields a slice
holding no bytes. The old `send`'s `unknownFields' = slice.nil` does not follow (an empty non-nil slice holds
`[]` too: the survey's blocker A). -/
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
/-- **The unary `StringValue` reply model, restated, is protobuf's codec at `pbStrValC`** (given the
instance's freeze law). -/
theorem pbStringValueRU_codecAt (hfz : strValFreezeLaw (GF := GF)) :
    (pbStringValueRU (GF := GF)).CodecAtE stringValueRepEnc pbStrValC pbStrValO (fun c => c.value) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro m bs ⟨c, rfl, ⟨hu8, huf, -, -⟩, rfl⟩
    exact ⟨c, rfl, hu8, (pbStrValC_ufValid c).2 huf, rfl⟩
  · -- the sender's message
    intro l s
    rw [pbStringValueRU_send]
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
  · -- the decoded message: owned, frozen by the instance's law
    intro l c _ _ henc
    obtain ⟨c', hc'v, ⟨-, -, -, hlen⟩, -⟩ := henc
    have hcv : c'.value = c.value := hc'v
    have hlenc : List.length (StrValC.value c) < stringValueMax := by rw [← hcv]; exact hlen
    have hfz' : strValOwnC l c ⊢ |={⊤}=> strValRoC l c := hfz l c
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
/-- **The `StringValue` stream model, restated, is protobuf's codec at `pbStrValC`** (no freeze law: the
received message is owned). -/
theorem pbStringValueSU_codecAt :
    (pbStringValueSU (GF := GF)).CodecAtE stringValueRepEnc pbStrValC pbStrValO (fun c => c.value) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro m bs ⟨c, rfl, ⟨hu8, huf, -, -⟩, rfl⟩
    exact ⟨c, rfl, hu8, (pbStrValC_ufValid c).2 huf, rfl⟩
  · -- the sender's message
    intro l s
    rw [pbStringValueSU_send]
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

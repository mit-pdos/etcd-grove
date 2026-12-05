/-
**`StringValueIface.lean`'s laws, proved for the models restated over protobuf's instance** (#81 step
S-B, helper s8v, 2026-12-05): the same statements over `pbStringValueTU` and `pbStringValueRTU`, the
restated `pbStringValueU` and `pbStringValueRU` (`StringValueCodec.lean`, `StringValueReplyCodec.lean`)
wrapped as the registered names wrap the old texts, and over the restated stream model `pbStringValueSU`. At
the switch (M1: each old model's text replaced in place by its restated one) these proofs replace
`StringValueIface.lean`'s, the `U` suffixes dropped. No proof here unfolds an old model's text: a producer
builds the instance's owned message from the literal (`stringValueSendB_sendU`), a unary reader reads the
frozen message's `Value` cell (`stringValueRecvU_recv`), a stream reader the owned message's fields
(`stringValueSendU_fields`).
-/
module

public import Proof.google_golang_org.protobuf.types.known.wrapperspb.StringValueReplyCodec

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode google_golang_org.protobuf.types.known

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [pkg_wr : google_golang_org.protobuf.types.known.wrapperspb.Assumptions]

/-- `pbStringValueU` wrapped as `pbStringValueT` wraps `pbStringValue`. -/
abbrev pbStringValueTU : ProtoMsgT GF := ⟨pbStringValueU (GF := GF)⟩
/-- `pbStringValueRU` wrapped as `pbStringValueRT` wraps `pbStringValueR`. -/
abbrev pbStringValueRTU : ProtoMsgT GF := ⟨pbStringValueRU (GF := GF)⟩
/-- `pbStringValueSU` wrapped as `pbStringValueST` wraps `pbStringValueS`. -/
abbrev pbStringValueSTU : StreamMsgT GF := ⟨pbStringValueSU (GF := GF)⟩

/-! ## The unary request -/

theorem pbStringValueTU_send_intro (l : Loc) (s : GoString) :
    stringValueSendB (GF := GF) stringValueReqMax l s ⊢ (pbStringValueTU (GF := GF)).toProtoMsg.send l s :=
  stringValueSendB_sendU stringValueReqMax l s

/-- A request a sender holds fits gRPC's message bound (`pbStringValueT_send_wire`). -/
theorem pbStringValueTU_send_wire (l : Loc) (s : GoString) :
    (pbStringValueTU (GF := GF)).toProtoMsg.send l s ⊢
      (pbStringValueTU (GF := GF)).toProtoMsg.send l s ∗
        ⌜(pbStringValueTU (GF := GF)).toProtoMsg.wireLen s < grpcMsgMax⌝ := by
  change stringValueSendU stringValueReqMax l s ⊢
    stringValueSendU stringValueReqMax l s ∗ ⌜stringValueWireLen s < grpcMsgMax⌝
  unfold stringValueSendU
  iintro ⟨%c, Hc, %Hc⟩
  have hlt : stringValueReqMax < stringValueMax := by decide
  isplitl [Hc]
  · iexists c; iframe Hc; ipureintro; exact Hc
  · ipureintro; exact stringValueWireLen_lt (Nat.lt_trans Hc.2.2 hlt)

theorem pbStringValueTU_recv_view (l : Loc) (s : GoString) :
    (pbStringValueTU (GF := GF)).toProtoMsg.recv l s ⊢
      ⌜l ≠ null⌝ ∗ ⌜s.length < stringValueReqMax⌝ ∗
        structFieldRef wrapperspb.StringValue go!"Value" l ↦□ s :=
  stringValueRecvU_recv stringValueReqMax l s

theorem pbStringValueTU_blank_intro (l : Loc) :
    l ↦ (zero_val wrapperspb.StringValue) ⊢ (pbStringValueTU (GF := GF)).toProtoMsg.blank l :=
  .rfl

theorem pbStringValueTU_own_intro (l : Loc) (v : wrapperspb.StringValue) :
    l ↦ v ⊢ (pbStringValueTU (GF := GF)).toProtoMsg.own l := by
  change l ↦ v ⊢ iprop(∃ v : wrapperspb.StringValue, l ↦ v)
  iintro H; iexists v; iexact H

/-! ## The unary reply -/

theorem pbStringValueRTU_send_intro (l : Loc) (s : GoString) :
    stringValueSend (GF := GF) l s ⊢ (pbStringValueRTU (GF := GF)).toProtoMsg.send l s :=
  stringValueSendB_sendU stringValueMax l s

theorem pbStringValueRTU_send_wire (l : Loc) (s : GoString) :
    (pbStringValueRTU (GF := GF)).toProtoMsg.send l s ⊢
      (pbStringValueRTU (GF := GF)).toProtoMsg.send l s ∗
        ⌜(pbStringValueRTU (GF := GF)).toProtoMsg.wireLen s < grpcMsgMax⌝ := by
  change stringValueSendU stringValueMax l s ⊢
    stringValueSendU stringValueMax l s ∗ ⌜stringValueWireLen s < grpcMsgMax⌝
  unfold stringValueSendU
  iintro ⟨%c, Hc, %Hc⟩
  isplitl [Hc]
  · iexists c; iframe Hc; ipureintro; exact Hc
  · ipureintro; exact stringValueWireLen_lt Hc.2.2

theorem pbStringValueRTU_recv_view (l : Loc) (s : GoString) :
    (pbStringValueRTU (GF := GF)).toProtoMsg.recv l s ⊢
      ⌜l ≠ null⌝ ∗ ⌜s.length < stringValueMax⌝ ∗
        structFieldRef wrapperspb.StringValue go!"Value" l ↦□ s :=
  stringValueRecvU_recv stringValueMax l s

theorem pbStringValueRTU_blank_intro (l : Loc) :
    l ↦ (zero_val wrapperspb.StringValue) ⊢ (pbStringValueRTU (GF := GF)).toProtoMsg.blank l :=
  .rfl

theorem pbStringValueRTU_own_intro (l : Loc) (v : wrapperspb.StringValue) :
    l ↦ v ⊢ (pbStringValueRTU (GF := GF)).toProtoMsg.own l := by
  change l ↦ v ⊢ iprop(∃ v : wrapperspb.StringValue, l ↦ v)
  iintro H; iexists v; iexact H

/-! ## The stream message -/

theorem pbStringValueSU_send_intro (l : Loc) (s : GoString) :
    stringValueSend (GF := GF) l s ⊢ (pbStringValueSU (GF := GF)).send l s :=
  stringValueSendB_sendU stringValueMax l s

theorem pbStringValueSU_send_wire (l : Loc) (s : GoString) :
    (pbStringValueSU (GF := GF)).send l s ⊢
      (pbStringValueSU (GF := GF)).send l s ∗
        ⌜(pbStringValueSU (GF := GF)).wireLen s < grpcMsgMax⌝ := by
  change stringValueSendU stringValueMax l s ⊢
    stringValueSendU stringValueMax l s ∗ ⌜stringValueWireLen s < grpcMsgMax⌝
  unfold stringValueSendU
  iintro ⟨%c, Hc, %Hc⟩
  isplitl [Hc]
  · iexists c; iframe Hc; ipureintro; exact Hc
  · ipureintro; exact stringValueWireLen_lt Hc.2.2

theorem pbStringValueSTU_send_wire (l : Loc) (s : GoString) :
    (pbStringValueSTU (GF := GF)).toStreamMsg.send l s ⊢
      (pbStringValueSTU (GF := GF)).toStreamMsg.send l s ∗
        ⌜(pbStringValueSTU (GF := GF)).toStreamMsg.wireLen s < grpcMsgMax⌝ :=
  pbStringValueSU_send_wire l s

theorem pbStringValueSU_wireLen_lt {s : GoString} (h : s.length < stringValueMax) :
    (pbStringValueSU (GF := GF)).wireLen s < grpcMsgMax :=
  stringValueWireLen_lt h

theorem pbStringValueSU_recv_send (l : Loc) (s : GoString) :
    (pbStringValueSU (GF := GF)).recv l s ⊢
      (pbStringValueSU (GF := GF)).send l s :=
  .rfl

theorem pbStringValueSU_recv_view (l : Loc) (s : GoString) :
    (pbStringValueSU (GF := GF)).recv l s ⊢
      ∃ v : wrapperspb.StringValue, l ↦ v ∗ (∃ du, v.unknownFields' ↦*{du} ([] : List w8)) ∗
        ⌜v.Value' = s ∧ s.length < stringValueMax⌝ :=
  stringValueSendU_fields stringValueMax l s

theorem pbStringValueSU_own_intro (l : Loc) (v : wrapperspb.StringValue) :
    l ↦ v ⊢ (pbStringValueSU (GF := GF)).own l := by
  change l ↦ v ⊢ iprop(∃ v : wrapperspb.StringValue, l ↦ v)
  iintro H; iexists v; iexact H

end defs

end EtcdGrove
end Perennial

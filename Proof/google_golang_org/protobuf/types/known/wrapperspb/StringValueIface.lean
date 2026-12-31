/-
**The interface of `StringValue`'s three grpc message models** (#81 step S-B, helper s8v, 2026-12-05; as
`client/v3/KVIface.lean` and QuePaxa's `ConsensusIface.lean`): what gRPC's robustness driver
(`examples/lib/grpcdriver`) uses of the unary request model `pbStringValueT`, the unary reply model
`pbStringValueRT` and the stream model `pbStringValueST` (`PerTypeStringValue.lean`), stated over the
terms the driver's specs and goals name: the unary wrappers' projections (`(pbStringValueT (GF :=
GF)).toProtoMsg.send`), the stream model `pbStringValueS` itself (the driver's `strmMsg`, `strmT`; an
`abbrev`, which the goals' projections reduce through, while a law over `pbStringValueST`'s would not
apply to them), so that no consumer unfolds a model's `send`/`recv`/`blank`/`own`:

- **Producer laws** (`*_send_intro`): the sender's message `wrapperspb.String` returns
  (`stringValueSendB` at the model's bound; `stringValueSend` at `stringValueMax`) is the model's `send`.
- **Size laws** (`*_send_wire`, `pbStringValueS_wireLen_lt`): a sent message fits gRPC's message bound.
- **Reader laws** (`*_recv_view`): a unary message received is not `null` and holds its `Value`,
  read-only, below the model's bound; a stream message received is owned and holds its `Value`, its
  unknown fields a slice holding no bytes (not
  `slice.nil`: a decoded message's may be empty and not nil), and may be sent back (`pbStringValueS_recv_send`).
- **Blank and own laws** (`*_blank_intro`, `*_own_intro`): a zero struct is the model's `blank`, any
  struct its `own`.
-/
module

public import Proof.google_golang_org.protobuf.types.known.wrapperspb.PerTypeStringValue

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

/-! ## The unary request -/

theorem pbStringValueT_send_intro (l : Loc) (s : GoString) :
    stringValueSendB (GF := GF) stringValueReqMax l s ⊢ (pbStringValueT (GF := GF)).toProtoMsg.send l s :=
  stringValueSendB_sendU stringValueReqMax l s

/-- A request a sender holds fits gRPC's message bound. -/
theorem pbStringValueT_send_wire (l : Loc) (s : GoString) :
    (pbStringValueT (GF := GF)).toProtoMsg.send l s ⊢
      (pbStringValueT (GF := GF)).toProtoMsg.send l s ∗
        ⌜(pbStringValueT (GF := GF)).toProtoMsg.wireLen s < grpcMsgMax⌝ := by
  change stringValueSendU stringValueReqMax l s ⊢
    stringValueSendU stringValueReqMax l s ∗ ⌜stringValueWireLen s < grpcMsgMax⌝
  unfold stringValueSendU
  iintro ⟨%c, Hc, %Hc⟩
  have hlt : stringValueReqMax < stringValueMax := by decide
  isplitl [Hc]
  · iexists c; iframe Hc; ipureintro; exact Hc
  · ipureintro; exact stringValueWireLen_lt (Nat.lt_trans Hc.2.2 hlt)

theorem pbStringValueT_recv_view (l : Loc) (s : GoString) :
    (pbStringValueT (GF := GF)).toProtoMsg.recv l s ⊢
      ⌜l ≠ null⌝ ∗ ⌜s.length < stringValueReqMax⌝ ∗
        structFieldRef wrapperspb.StringValue go!"Value" l ↦□ s :=
  stringValueRecvU_recv stringValueReqMax l s

theorem pbStringValueT_blank_intro (l : Loc) :
    l ↦ (zero_val wrapperspb.StringValue) ⊢ (pbStringValueT (GF := GF)).toProtoMsg.blank l :=
  .rfl

theorem pbStringValueT_own_intro (l : Loc) (v : wrapperspb.StringValue) :
    l ↦ v ⊢ (pbStringValueT (GF := GF)).toProtoMsg.own l := by
  change l ↦ v ⊢ iprop(∃ v : wrapperspb.StringValue, l ↦ v)
  iintro H; iexists v; iexact H

/-! ## The unary reply -/

theorem pbStringValueRT_send_intro (l : Loc) (s : GoString) :
    stringValueSend (GF := GF) l s ⊢ (pbStringValueRT (GF := GF)).toProtoMsg.send l s :=
  stringValueSendB_sendU stringValueMax l s

theorem pbStringValueRT_send_wire (l : Loc) (s : GoString) :
    (pbStringValueRT (GF := GF)).toProtoMsg.send l s ⊢
      (pbStringValueRT (GF := GF)).toProtoMsg.send l s ∗
        ⌜(pbStringValueRT (GF := GF)).toProtoMsg.wireLen s < grpcMsgMax⌝ := by
  change stringValueSendU stringValueMax l s ⊢
    stringValueSendU stringValueMax l s ∗ ⌜stringValueWireLen s < grpcMsgMax⌝
  unfold stringValueSendU
  iintro ⟨%c, Hc, %Hc⟩
  isplitl [Hc]
  · iexists c; iframe Hc; ipureintro; exact Hc
  · ipureintro; exact stringValueWireLen_lt Hc.2.2

theorem pbStringValueRT_recv_view (l : Loc) (s : GoString) :
    (pbStringValueRT (GF := GF)).toProtoMsg.recv l s ⊢
      ⌜l ≠ null⌝ ∗ ⌜s.length < stringValueMax⌝ ∗
        structFieldRef wrapperspb.StringValue go!"Value" l ↦□ s :=
  stringValueRecvU_recv stringValueMax l s

theorem pbStringValueRT_blank_intro (l : Loc) :
    l ↦ (zero_val wrapperspb.StringValue) ⊢ (pbStringValueRT (GF := GF)).toProtoMsg.blank l :=
  .rfl

theorem pbStringValueRT_own_intro (l : Loc) (v : wrapperspb.StringValue) :
    l ↦ v ⊢ (pbStringValueRT (GF := GF)).toProtoMsg.own l := by
  change l ↦ v ⊢ iprop(∃ v : wrapperspb.StringValue, l ↦ v)
  iintro H; iexists v; iexact H

/-! ## The stream message -/

theorem pbStringValueS_send_intro (l : Loc) (s : GoString) :
    stringValueSend (GF := GF) l s ⊢ (pbStringValueS (GF := GF)).send l s :=
  stringValueSendB_sendU stringValueMax l s

theorem pbStringValueS_send_wire (l : Loc) (s : GoString) :
    (pbStringValueS (GF := GF)).send l s ⊢
      (pbStringValueS (GF := GF)).send l s ∗
        ⌜(pbStringValueS (GF := GF)).wireLen s < grpcMsgMax⌝ := by
  change stringValueSendU stringValueMax l s ⊢
    stringValueSendU stringValueMax l s ∗ ⌜stringValueWireLen s < grpcMsgMax⌝
  unfold stringValueSendU
  iintro ⟨%c, Hc, %Hc⟩
  isplitl [Hc]
  · iexists c; iframe Hc; ipureintro; exact Hc
  · ipureintro; exact stringValueWireLen_lt Hc.2.2

theorem pbStringValueST_send_wire (l : Loc) (s : GoString) :
    (pbStringValueST (GF := GF)).toStreamMsg.send l s ⊢
      (pbStringValueST (GF := GF)).toStreamMsg.send l s ∗
        ⌜(pbStringValueST (GF := GF)).toStreamMsg.wireLen s < grpcMsgMax⌝ :=
  pbStringValueS_send_wire l s

theorem pbStringValueS_wireLen_lt {s : GoString} (h : s.length < stringValueMax) :
    (pbStringValueS (GF := GF)).wireLen s < grpcMsgMax :=
  stringValueWireLen_lt h

theorem pbStringValueS_recv_send (l : Loc) (s : GoString) :
    (pbStringValueS (GF := GF)).recv l s ⊢
      (pbStringValueS (GF := GF)).send l s :=
  .rfl

theorem pbStringValueS_recv_view (l : Loc) (s : GoString) :
    (pbStringValueS (GF := GF)).recv l s ⊢
      ∃ v : wrapperspb.StringValue, l ↦ v ∗ (∃ du, v.unknownFields' ↦*{du} ([] : List w8)) ∗
        ⌜v.Value' = s ∧ s.length < stringValueMax⌝ :=
  stringValueSendU_fields stringValueMax l s

theorem pbStringValueS_own_intro (l : Loc) (v : wrapperspb.StringValue) :
    l ↦ v ⊢ (pbStringValueS (GF := GF)).own l := by
  change l ↦ v ⊢ iprop(∃ v : wrapperspb.StringValue, l ↦ v)
  iintro H; iexists v; iexact H

end defs

end EtcdGrove
end Perennial

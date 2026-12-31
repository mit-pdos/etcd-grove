/-
**`Empty`'s grpc reply model** (`InformDecision`'s reply), `pbEmptyT`: protobuf's codec at the instance
`pbQpEmptyC`/`pbQpEmptyO` of its generated `PbModel*` methods (`PbEmpty.lean`), `pbEmptyT_codecAt`.

- `send = recv` (`emptyMsgU`, a frozen reply): the instance's frozen message (`roC`) with no unknown fields. No
  `isPkgInit`: the generated `PbModel*` code does not go through `ProtoReflect`'s message-type table.
- `emptyMsgU_fields`: the program's fields of a received reply; `emptyMsgU_of_lit`: a struct literal is a message to
  send (frozen by `qpEmptyOwnC_freeze`).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCodec
public import QuePaxa.Proof.raxos.replica.src.PerTypeConsensusDefs
public import QuePaxa.Proof.raxos.replica.src.PbOwnFreeze

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial.raxos.msg

open Iris Iris.BI Perennial.EtcdGrove Perennial.EtcdGrove.QpxPb

/-- **An `Empty`'s model, read off its content**: nothing. -/
def emptyToM (_ : QpEmptyC) : Unit := ()

/-- **The encodings of an `Empty`** (heap-free): `qpEmptyEnc` of a content with no unknown fields. -/
def emptyRepEnc : Unit → List w8 → Prop :=
  wireEncRel emptyToM (fun c => c.uf = []) qpEmptyEnc

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A `*Empty`** (`send` and `recv`, a frozen reply): the instance's frozen message, with no
unknown fields. -/
def emptyMsgU (l : Loc) (_ : Unit) : IProp GF :=
  iprop(∃ c : QpEmptyC, (pbQpEmptyC (GF := GF)).data.roC l c ∗ ⌜c.uf = []⌝)

instance emptyMsgU_persistent (l : Loc) (u : Unit) : Persistent (emptyMsgU (GF := GF) l u) := by
  unfold emptyMsgU; rw [pbQpEmptyC_roC]; infer_instance

/-- **The message model of `*Empty`, `InformDecision`'s reply, over its instance**: protobuf's codec (`pbEmptyT_codecAt`),
`enc` the encodings of its values. -/
def pbEmptyT : ProtoMsgT GF where
  ty := raxos.replica.src.Empty.ty
  M := Unit
  tree := emptyTree
  enc := some emptyRepEnc
  send := emptyMsgU
  wireLen := fun _ => encEmpty.length
  recv := emptyMsgU
  recv_persistent := fun l m => emptyMsgU_persistent l m
  blank l := iprop(l ↦ (zero_val raxos.replica.src.Empty))
  own l := iprop(∃ v : raxos.replica.src.Empty, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

theorem pbEmptyT_send : (pbEmptyT (GF := GF)).send = emptyMsgU := rfl

open Iris.ProofMode in
/-- **The program's fields of a received message.** -/
theorem emptyMsgU_fields (l : Loc) (u : Unit) :
    emptyMsgU (GF := GF) l u ⊢
      ∃ x : raxos.replica.src.Empty, fieldsEmpty l .discard x ∗ ⌜x.unknownFields'.len = W64 0⌝ := by
  unfold emptyMsgU
  rw [pbQpEmptyC_roC]
  unfold qpEmptyRoC pbMsg
  iintro ⟨%c, ⟨%Hn, -, ⟨-, ⟨%us, #HU, #HUs⟩, -⟩, -⟩, %Hu⟩
  ihave %Hl := ownSlice_len _ _ _ $$ HUs
  iexists { (zero_val raxos.replica.src.Empty) with unknownFields' := us }
  unfold fieldsEmpty
  isplitl
  · isplitr
    · ipureintro; exact Hn
    isplitr
    · iexact HU
    · itrivial
  · ipureintro
    rw [Hu] at Hl
    simp only [List.length_nil] at Hl
    show us.len = W64 0
    obtain ⟨h1, h2⟩ := Hl
    word

open Iris.ProofMode in
/-- **The producer's route to a message to send**: a struct literal (its unknown fields `nil`, so
`↦* []` by `ownSlice_nil`) is an owned `Empty` (the instance's intro law), frozen by its freeze law. -/
theorem emptyMsgU_of_lit (l : Loc) (v : raxos.replica.src.Empty) (du : DFrac) :
    l ↦ v ∗ v.unknownFields' ↦*{du} ([] : List w8) ⊢ |={⊤}=> emptyMsgU (GF := GF) l () := by
  iintro H
  ihave Ho := qpEmptyOwnC_intro l v du [] (ufWire_nil _) $$ H
  have hf : qpEmptyOwnC (GF := GF) l ⟨[]⟩ ⊢ |={⊤}=> qpEmptyRoC l ⟨[]⟩ := qpEmptyOwnC_freeze l _ ⊤
  imod hf $$ Ho with Hr
  imodintro
  unfold emptyMsgU
  rw [pbQpEmptyC_roC]
  iexists (⟨[]⟩ : QpEmptyC)
  iframe Hr
  ipureintro; rfl

open Iris.ProofMode in
/-- **`pbEmptyT` is protobuf's codec at `pbQpEmptyC`** (closed). -/
theorem pbEmptyT_codecAt :
    (pbEmptyT (GF := GF)).toProtoMsg.CodecAtE emptyRepEnc pbQpEmptyC pbQpEmptyO emptyToM := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro m bs ⟨c, -, hu, rfl⟩
    refine ⟨c, rfl, trivial, (pbQpEmptyC_ufValid c).2 ?_, rfl⟩
    rw [hu]; exact ufWire_nil _
  · -- the sender's message: frozen, comes back
    intro l m
    rw [pbEmptyT_send]
    unfold emptyMsgU
    rw [pbQpEmptyC_roC]
    iintro ⟨%c, #Hc, %Hu⟩
    iexists PbHold.frozen, c
    simp only [pbHeld, pbQpEmptyC_roC]
    isplitr
    · ipureintro
      refine ⟨rfl, fun _ => ⟨c, rfl, Hu, rfl⟩, fun _ => ?_⟩
      show qpEmptySize c ≤ encEmpty.length
      simp only [qpEmptySize, Hu, encEmpty, List.length_nil, Nat.le_refl]
    isplitr
    · iexact Hc
    · iintro -
      iexists c
      isplitr
      · iexact Hc
      · ipureintro; exact Hu
  · -- a blank message is any owned message
    intro l
    change iprop(l ↦ (zero_val raxos.replica.src.Empty)) ⊢ qpEmptyAny l
    unfold qpEmptyAny
    iintro H; iexists _; iexact H
  · -- an owned message is any owned message
    intro l
    exact .rfl
  · -- the decoded message: owned, frozen by the instance's law; no unknown fields (the encoding's only
    -- content)
    intro l c hv huniq henc
    obtain ⟨c', -, hu', he⟩ := henc
    have hc' : c' = c := huniq c' trivial ((pbQpEmptyC_ufValid c').2 (by rw [hu']; exact ufWire_nil _))
      he.symm
    rw [hc'] at hu'
    have hf : qpEmptyOwnC (GF := GF) l c ⊢ |={⊤}=> qpEmptyRoC l c := qpEmptyOwnC_freeze l c ⊤
    change qpEmptyOwnC l c ⊢ |={⊤}=> emptyMsgU l () ∗ iprop(True)
    iintro H
    imod hf $$ H with Hr
    imodintro
    isplitl
    · unfold emptyMsgU
      rw [pbQpEmptyC_roC]
      iexists c
      iframe Hr
      ipureintro; exact hu'
    · ipureintro; trivial

end defs

end Perennial.raxos.msg

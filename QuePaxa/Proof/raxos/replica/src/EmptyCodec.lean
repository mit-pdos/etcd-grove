/-
**`Empty`'s grpc reply model as protobuf's codec** (#81 K-a2, step S6 preparation, 2026-12-04; survey row 44,
blocker E): `pbEmptyT` (`PerTypeConsensus.lean`, `InformDecision`'s reply) restated over its instance
`pbQpEmptyC`/`pbQpEmptyO` (`PbEmpty.lean`), with the bridge `CodecAtE`.

- `send = recv` (a frozen reply, as the old one, `repEmpty l .discard`): the instance's frozen message
  (`roC`) with no unknown fields (`emptyMsgU`). No `isPkgInit`: the instance's codec (`PbCodecOk`, the
  generated `PbModel*` code) does not go through `ProtoReflect`'s message-type table, which is what the old
  send's `isPkgInit` was for (dsv-fix6, `Msg.lean`'s header).
- The instance's freeze law has landed (#37's `PbOwnFreeze.lean`, `qpEmptyOwnC_freeze`): the receive clause
  and the producer's route (`emptyMsgU_of_lit`) are closed.
- **The old `recv` does not follow from the new one** (blocker E): `repEmpty l .discard` is `ptEmpty l
  .discard x`, the fields `↦□` and `inv pbRtN (rtEmpty l)`, QuePaxa's own invariant on the runtime fields
  (`state`, `sizeCache`), sealed (`@[no_expose]`) and allocated only from an owned struct whose `state` is
  `stateOk`; the instance's `roC` holds those fields in protobuf's `pbMsg` invariant (`pbN`) instead, and an
  invariant cannot be turned into another. What does follow is the fields part (`emptyMsgU_fields`).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCodec
public import QuePaxa.Proof.raxos.replica.src.PerTypeConsensus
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

/-- **A `*Empty`** (S6's restated `send` and `recv`, a frozen reply): the instance's frozen message, with no
unknown fields. -/
def emptyMsgU (l : Loc) (_ : Unit) : IProp GF :=
  iprop(∃ c : QpEmptyC, (pbQpEmptyC (GF := GF)).data.roC l c ∗ ⌜c.uf = []⌝)

instance emptyMsgU_persistent (l : Loc) (u : Unit) : Persistent (emptyMsgU (GF := GF) l u) := by
  unfold emptyMsgU; rw [pbQpEmptyC_roC]; infer_instance

/-- **`pbEmptyT` restated over the instance** (`emptyMsgU` its `send` and `recv`). -/
def pbEmptyTU : ProtoMsg GF :=
  { (pbEmptyT (GF := GF)).toProtoMsg with
    send := emptyMsgU, recv := emptyMsgU, recv_persistent := fun l m => emptyMsgU_persistent l m }

theorem pbEmptyTU_send : (pbEmptyTU (GF := GF)).send = emptyMsgU := rfl

open Iris.ProofMode in
/-- **What of the old `recv` the restated one gives** (`repEmpty l .discard` without QuePaxa's runtime
invariant `inv pbRtN (rtEmpty l)`, which no `roC` gives: see the file header): the unknown-fields cell
frozen, holding an empty slice. -/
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
/-- **The producer's route to the restated message**: a struct literal (its unknown fields `nil`, so
`↦* []` by `ownSlice_nil`) is an owned `Empty` (the instance's intro law), frozen by #37's freeze law. -/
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
/-- **The restated `pbEmptyT` is protobuf's codec at `pbQpEmptyC`** (closed: the instance's freeze law is
#37's). -/
theorem pbEmptyTU_codecAt :
    (pbEmptyTU (GF := GF)).CodecAtE emptyRepEnc pbQpEmptyC pbQpEmptyO emptyToM := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro m bs ⟨c, -, hu, rfl⟩
    refine ⟨c, rfl, trivial, (pbQpEmptyC_ufValid c).2 ?_, rfl⟩
    rw [hu]; exact ufWire_nil _
  · -- the sender's message: frozen, comes back
    intro l m
    rw [pbEmptyTU_send]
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

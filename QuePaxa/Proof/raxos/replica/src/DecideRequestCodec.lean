/-
**`DecideRequest`'s grpc request model as protobuf's codec** (#81 K-a2, step S6 preparation, 2026-12-04;
survey row 40, blockers E, B): `pbDecideRequestT` (`PerTypeConsensus.lean`, `FetchBatches`' request) restated
over its instance `pbQpDecReqC`/`pbQpDecReqO` (`PbDecideRequest.lean`), with the bridge `CodecAtE`, read
through the content's `ids`.

- `send = recv` (a frozen request, as the old one, `repDReq l .discard ids`): the instance's frozen message
  (`roC`) holding `ids`, with no unknown fields (`dReqMsgU`). No UTF-8 conjunct (question B, answer (ii): the
  encodings `dReqReqEnc` carry `marshals`); no `isPkgInit` (see `EmptyCodec.lean`).
- The instance's freeze law is #37's, to come (#81 7421134676): a hypothesis (`qpDecReqFreezeLaw`) of the
  receive clause and of the producer's route (`dReqMsgU_of_lit`).
- **The old `recv` does not follow** (blocker E, as `EmptyCodec.lean`): `ptDReq l .discard x`'s `inv pbRtN
  (rtDReq l)` is QuePaxa's own sealed invariant, which no `roC` gives. What follows is the fields part
  (`dReqMsgU_fields`: the `Ids` and unknown-fields cells frozen, the elements `↦*□ ids`, no unknown field).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCodec
public import QuePaxa.Proof.raxos.replica.src.PerTypeConsensus
public import QuePaxa.Proof.raxos.replica.src.PbDecideRequest
public import QuePaxa.Proof.raxos.replica.src.ConsensusCodecBase

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial.raxos.msg

open Iris Iris.BI Perennial.EtcdGrove Perennial.EtcdGrove.QpxPb

/-- **The encodings of a `DecideRequest` holding `ids`** (heap-free): `qpDecReqEnc` of a content holding
`ids`, which marshals (every element valid UTF-8), with no unknown fields. -/
def dReqReqEnc : List GoString → List w8 → Prop :=
  wireEncRel (fun c : QpDecReqC => c.ids)
    (fun c => (∀ s ∈ c.ids, models_lab.pbcodec.utf8Valid s = true) ∧ c.uf = []) qpDecReqEnc

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A `*DecideRequest` holding `ids`** (S6's restated `send` and `recv`, a frozen request): the instance's
frozen message holding `ids`, with no unknown fields. -/
def dReqMsgU (l : Loc) (ids : List GoString) : IProp GF :=
  iprop(∃ c : QpDecReqC, (pbQpDecReqC (GF := GF)).data.roC l c ∗ ⌜c.ids = ids ∧ c.uf = []⌝)

instance dReqMsgU_persistent (l : Loc) (ids : List GoString) : Persistent (dReqMsgU (GF := GF) l ids) := by
  unfold dReqMsgU; rw [pbQpDecReqC_roC]; infer_instance

/-- **`pbDecideRequestT` restated over the instance** (`dReqMsgU` its `send` and `recv`). -/
def pbDecideRequestTU : ProtoMsg GF :=
  { (pbDecideRequestT (GF := GF)).toProtoMsg with
    send := dReqMsgU, recv := dReqMsgU, recv_persistent := fun l m => dReqMsgU_persistent l m }

theorem pbDecideRequestTU_send : (pbDecideRequestTU (GF := GF)).send = dReqMsgU := rfl

/-- **The instance's freeze law** (#37's, to come: #81 7421134676): an owned `DecideRequest` can be frozen.
A hypothesis until it lands. -/
abbrev qpDecReqFreezeLaw : Prop :=
  ∀ (l : Loc) (c : QpDecReqC),
    (pbQpDecReqO (GF := GF)).ownC l c ⊢ |={⊤}=> (pbQpDecReqC (GF := GF)).data.roC l c

open Iris.ProofMode in
/-- **What of the old `recv` the restated one gives** (`repDReq l .discard ids` without QuePaxa's runtime
invariant `inv pbRtN (rtDReq l)`, which no `roC` gives: see the file header). -/
theorem dReqMsgU_fields (l : Loc) (ids : List GoString) :
    dReqMsgU (GF := GF) l ids ⊢
      ∃ x : raxos.replica.src.DecideRequest, fieldsDReq l .discard x ∗ ⌜x.unknownFields'.len = W64 0⌝ ∗
        x.Ids' ↦*{.discard} ids := by
  unfold dReqMsgU
  rw [pbQpDecReqC_roC]
  unfold qpDecReqRoC qpDecReqCells qpDecReqFields pbMsg
  iintro ⟨%c, ⟨%Hn, ⟨%s1, #HI, #HIs⟩, ⟨-, ⟨%us, #HU, #HUs⟩, -⟩, -⟩, %Hc⟩
  obtain ⟨rfl, Hu⟩ := Hc
  ihave %Hl := ownSlice_len _ _ _ $$ HUs
  iexists { (zero_val raxos.replica.src.DecideRequest) with unknownFields' := us, Ids' := s1 }
  unfold fieldsDReq
  isplitl
  · isplitr
    · ipureintro; exact Hn
    isplitr
    · iexact HU
    isplitr
    · iexact HI
    · itrivial
  isplitr
  · ipureintro
    rw [Hu] at Hl
    simp only [List.length_nil] at Hl
    show us.len = W64 0
    obtain ⟨h1, h2⟩ := Hl
    word
  · iexact HIs

open Iris.ProofMode in
/-- **The producer's route to the restated message**: a struct literal (its unknown fields `nil`, so
`↦* []` by `ownSlice_nil`) is an owned `DecideRequest` (the instance's intro law), frozen by the instance's
freeze law. -/
theorem dReqMsgU_of_lit (hfz : qpDecReqFreezeLaw (GF := GF)) (l : Loc) (v : raxos.replica.src.DecideRequest)
    (d1 du : DFrac) (ids : List GoString) :
    l ↦ v ∗ v.Ids' ↦*{d1} ids ∗ v.unknownFields' ↦*{du} ([] : List w8) ⊢
      |={⊤}=> dReqMsgU (GF := GF) l ids := by
  iintro H
  ihave Ho := qpDecReqOwnC_intro l v d1 du ids [] (ufWire_nil _) $$ H
  have hf : qpDecReqOwnC (GF := GF) l ⟨ids, []⟩ ⊢ |={⊤}=> qpDecReqRoC l ⟨ids, []⟩ := hfz l _
  imod hf $$ Ho with Hr
  imodintro
  unfold dReqMsgU
  rw [pbQpDecReqC_roC]
  iexists (⟨ids, []⟩ : QpDecReqC)
  iframe Hr
  ipureintro; exact ⟨rfl, rfl⟩

open Iris.ProofMode in
/-- **The restated `pbDecideRequestT` is protobuf's codec at `pbQpDecReqC`** (given the instance's freeze
law). -/
theorem pbDecideRequestTU_codecAt (hfz : qpDecReqFreezeLaw (GF := GF)) :
    (pbDecideRequestTU (GF := GF)).CodecAtE dReqReqEnc pbQpDecReqC pbQpDecReqO (fun c => c.ids) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro m bs ⟨c, rfl, ⟨hm, hu⟩, rfl⟩
    refine ⟨c, rfl, hm, (pbQpDecReqC_ufValid c).2 ?_, rfl⟩
    rw [hu]; exact ufWire_nil _
  · -- the sender's message: frozen, comes back
    intro l m
    rw [pbDecideRequestTU_send]
    unfold dReqMsgU
    rw [pbQpDecReqC_roC]
    iintro ⟨%c, #Hc, %Hm⟩
    obtain ⟨rfl, hu⟩ := Hm
    iexists PbHold.frozen, c
    simp only [pbHeld, pbQpDecReqC_roC]
    isplitr
    · ipureintro
      refine ⟨rfl, fun hm => ⟨c, rfl, ⟨hm, hu⟩, rfl⟩, fun _ => ?_⟩
      show qpDecReqSize c ≤ (encDReq c.ids).length
      rw [← qpDecReqEnc_length, qpDecReqEnc_eq c hu]; exact Nat.le_refl _
    isplitr
    · iexact Hc
    · iintro -
      iexists c
      isplitr
      · iexact Hc
      · ipureintro; exact ⟨rfl, hu⟩
  · -- a blank message is any owned message
    intro l
    change iprop(l ↦ (zero_val raxos.replica.src.DecideRequest)) ⊢ qpDecReqAny l
    unfold qpDecReqAny
    iintro H; iexists _; iexact H
  · -- an owned message is any owned message
    intro l
    exact .rfl
  · -- the decoded message: owned, frozen by the instance's law; no unknown fields (the only content with
    -- its encoding)
    intro l c _ huniq henc
    obtain ⟨c', -, ⟨hm', hu'⟩, he⟩ := henc
    have hc' : c' = c := huniq c' hm' ((pbQpDecReqC_ufValid c').2 (by rw [hu']; exact ufWire_nil _)) he.symm
    rw [hc'] at hu'
    have hf : qpDecReqOwnC (GF := GF) l c ⊢ |={⊤}=> qpDecReqRoC l c := hfz l c
    change qpDecReqOwnC l c ⊢ |={⊤}=> dReqMsgU l c.ids ∗ iprop(True)
    iintro H
    imod hf $$ H with Hr
    imodintro
    isplitl
    · unfold dReqMsgU
      rw [pbQpDecReqC_roC]
      iexists c
      iframe Hr
      ipureintro; exact ⟨rfl, hu'⟩
    · ipureintro; trivial

end defs

end Perennial.raxos.msg

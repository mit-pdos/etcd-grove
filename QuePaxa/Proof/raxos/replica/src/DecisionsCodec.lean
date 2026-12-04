/-
**`Decisions`' grpc request model as protobuf's codec** (#81 K-a2, step S6 preparation, 2026-12-04; survey
row 41, blockers E, B): `pbDecisionsT` (`PerTypeConsensus.lean`, `InformDecision`'s request) restated over its
instance `pbQpDecsC`/`pbQpDecsO` (`PbDecisions.lean`), with the bridge `CodecAtE`, read through `qpDecsToM`
(`ConsensusCodecBase.lean`).

- `send = recv` (a frozen request, as the old `repDecs l .discard ds`): the instance's frozen message at a
  content whose value is `ds`, with no unknown fields at any level (`decsMsgU`). The old send's `∀ d ∈ ds,
  dslotIn d` follows from the content (`sint.Z` of words), so it is not restated; no UTF-8 conjunct (question
  B (ii)), no `isPkgInit` (`EmptyCodec.lean`).
- The instance's freeze law is #37's, to come: a hypothesis (`qpDecsFreezeLaw`).
- **Compat**: the restated message gives the old one's fields at every level (`decsMsgU_fields`, through
  `ConsensusCodecRep.lean`'s `repDecSlotF`), not the old `repDecs` (blocker E: the runtime invariants).
  The producer's route (`decsMsgU_of_lit`) takes the slots frozen as the instance's elements
  (`qpDecSlotRoC`); a producer that builds them owned needs `Decisions_DecidedSlot`'s freeze law, which #37
  has not stated (an ask).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCodec
public import QuePaxa.Proof.raxos.replica.src.PerTypeConsensus
public import QuePaxa.Proof.raxos.replica.src.PbDecisions
public import QuePaxa.Proof.raxos.replica.src.ConsensusCodecRep

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial.raxos.msg

open Iris Iris.BI Perennial.EtcdGrove Perennial.EtcdGrove.QpxPb

/-- **The encodings of a `Decisions` holding `ds`** (heap-free): `qpDecsEnc` of a content whose value is
`ds`, which marshals, with no unknown fields at any level. -/
def decsReqEnc : List DSlot → List w8 → Prop :=
  wireEncRel qpDecsToM
    (fun c => (∀ k ∈ c.slots, ∀ s ∈ k.ids, models_lab.pbcodec.utf8Valid s = true) ∧ qpDecsNoUf c) qpDecsEnc

theorem qpDecsUfValid_of_noUf (c : QpDecsC) (h : qpDecsNoUf c) : qpDecsUfValid c :=
  ⟨by rw [h.1]; exact ufWire_nil _, fun k hk => by
    show ufWire qpDecSlotSchema k.uf
    rw [h.2 k hk]; exact ufWire_nil _⟩

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A `*Decisions` holding `ds`** (S6's restated `send` and `recv`, a frozen request). -/
def decsMsgU (l : Loc) (ds : List DSlot) : IProp GF :=
  iprop(∃ c : QpDecsC, (pbQpDecsC (GF := GF)).data.roC l c ∗ ⌜qpDecsToM c = ds ∧ qpDecsNoUf c⌝)

instance decsMsgU_persistent (l : Loc) (ds : List DSlot) : Persistent (decsMsgU (GF := GF) l ds) := by
  unfold decsMsgU; rw [pbQpDecsC_roC]; infer_instance

/-- **`pbDecisionsT` restated over the instance** (`decsMsgU` its `send` and `recv`). -/
def pbDecisionsTU : ProtoMsg GF :=
  { (pbDecisionsT (GF := GF)).toProtoMsg with
    send := decsMsgU, recv := decsMsgU, recv_persistent := fun l m => decsMsgU_persistent l m }

theorem pbDecisionsTU_send : (pbDecisionsTU (GF := GF)).send = decsMsgU := rfl

/-- **The instance's freeze law** (#37's, to come): an owned `Decisions` can be frozen. -/
abbrev qpDecsFreezeLaw : Prop :=
  ∀ (l : Loc) (c : QpDecsC), (pbQpDecsO (GF := GF)).ownC l c ⊢ |={⊤}=> (pbQpDecsC (GF := GF)).data.roC l c

open Iris.ProofMode in
/-- **What of the old `recv` the restated one gives** (`repDecs l .discard ds` without QuePaxa's runtime
invariants, at every level: see the file header). -/
theorem decsMsgU_fields (l : Loc) (ds : List DSlot) :
    decsMsgU (GF := GF) l ds ⊢
      ∃ (x : raxos.replica.src.Decisions) (ps : List Loc), fieldsDecs l .discard x ∗
        ⌜x.unknownFields'.len = W64 0⌝ ∗ x.DecidedSlots' ↦*{.discard} ps ∗ repList repDecSlotF ps .discard ds := by
  unfold decsMsgU
  rw [pbQpDecsC_roC]
  unfold qpDecsRoC qpDecsSubs pbMsg
  iintro ⟨%c, ⟨%Hn, ⟨%ss, %ps, #HD, #Hps, #Hk⟩, ⟨-, ⟨%us, #HU, #HUs⟩, -⟩, -⟩, %Hc⟩
  obtain ⟨rfl, hn⟩ := Hc
  rw [hn.1]
  simp only [qpDecsToM]
  ihave %Hl := ownSlice_nil_len us _ $$ HUs
  ihave Hr := repList_of_bigSepL2 repDecSlotF qpDecSlotRoC qpDecSlotToM (fun k => k.uf = [])
    (fun p k hk => qpDecSlotRoC_F p k hk) ps c.slots hn.2 $$ Hk
  iexists (raxos.replica.src.Decisions.mk (zero_val raxos.replica.src.Decisions).state'
    (zero_val raxos.replica.src.Decisions).sizeCache' us ss), ps
  unfold fieldsDecs
  isplitr
  · isplitr
    · ipureintro; exact Hn
    isplitr
    · iexact HU
    isplitr
    · iexact HD
    · itrivial
  isplitr
  · ipureintro; exact Hl
  isplitr
  · iexact Hps
  · iexact Hr

open Iris.ProofMode in
/-- **The producer's route to the restated message**: a struct literal (its unknown fields `nil`) with a slice
of frozen slots without unknown fields is an owned `Decisions` (the instance's intro law), frozen by the
instance's freeze law. -/
theorem decsMsgU_of_lit (hfz : qpDecsFreezeLaw (GF := GF)) (l : Loc) (v : raxos.replica.src.Decisions)
    (ps : List Loc) (ks : List QpDecSlotC) (ds du : DFrac) (hk : ∀ k ∈ ks, k.uf = []) :
    l ↦ v ∗ v.DecidedSlots' ↦*{ds} ps ∗ ([∗list] p;k ∈ ps;ks, qpDecSlotRoC (GF := GF) p k) ∗
      v.unknownFields' ↦*{du} ([] : List w8) ⊢
      |={⊤}=> decsMsgU (GF := GF) l (ks.map qpDecSlotToM) := by
  iintro H
  ihave Ho := qpDecsOwnC_intro l v ps ks ds du [] (ufWire_nil _) $$ H
  have hf : qpDecsOwnC (GF := GF) l ⟨ks, []⟩ ⊢ |={⊤}=> qpDecsRoC l ⟨ks, []⟩ := hfz l _
  imod hf $$ Ho with Hr
  imodintro
  unfold decsMsgU
  rw [pbQpDecsC_roC]
  iexists (⟨ks, []⟩ : QpDecsC)
  iframe Hr
  ipureintro; exact ⟨rfl, rfl, hk⟩

open Iris.ProofMode in
/-- **The restated `pbDecisionsT` is protobuf's codec at `pbQpDecsC`** (given the instance's freeze law). -/
theorem pbDecisionsTU_codecAt (hfz : qpDecsFreezeLaw (GF := GF)) :
    (pbDecisionsTU (GF := GF)).CodecAtE decsReqEnc pbQpDecsC pbQpDecsO qpDecsToM := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro m bs ⟨c, rfl, ⟨hm, hn⟩, rfl⟩
    exact ⟨c, rfl, hm, (pbQpDecsC_ufValid c).2 (qpDecsUfValid_of_noUf c hn), rfl⟩
  · -- the sender's message: frozen, comes back
    intro l m
    rw [pbDecisionsTU_send]
    unfold decsMsgU
    rw [pbQpDecsC_roC]
    iintro ⟨%c, #Hc, %Hm⟩
    obtain ⟨rfl, hn⟩ := Hm
    iexists PbHold.frozen, c
    simp only [pbHeld, pbQpDecsC_roC]
    isplitr
    · ipureintro
      refine ⟨rfl, fun hm => ⟨c, rfl, ⟨hm, hn⟩, rfl⟩, fun _ => ?_⟩
      show qpDecsSize c ≤ (encDecs (qpDecsToM c)).length
      rw [← qpDecsEnc_length, qpDecsEnc_eq c hn]; exact Nat.le_refl _
    isplitr
    · iexact Hc
    · iintro -
      iexists c
      isplitr
      · iexact Hc
      · ipureintro; exact ⟨rfl, hn⟩
  · -- a blank message is any owned message
    intro l
    change iprop(l ↦ (zero_val raxos.replica.src.Decisions)) ⊢ qpDecsAny l
    unfold qpDecsAny
    iintro H; iexists _; iexact H
  · -- an owned message is any owned message
    intro l
    exact .rfl
  · -- the decoded message: owned, frozen by the instance's law; no unknown fields (the only content with
    -- its encoding)
    intro l c _ huniq henc
    obtain ⟨c', -, ⟨hm', hn'⟩, he⟩ := henc
    have hc' : c' = c := huniq c' hm' ((pbQpDecsC_ufValid c').2 (qpDecsUfValid_of_noUf c' hn')) he.symm
    rw [hc'] at hn'
    have hf : qpDecsOwnC (GF := GF) l c ⊢ |={⊤}=> qpDecsRoC l c := hfz l c
    change qpDecsOwnC l c ⊢ |={⊤}=> decsMsgU l (qpDecsToM c) ∗ iprop(True)
    iintro H
    imod hf $$ H with Hr
    imodintro
    isplitl
    · unfold decsMsgU
      rw [pbQpDecsC_roC]
      iexists c
      iframe Hr
      ipureintro; exact ⟨rfl, hn'⟩
    · ipureintro; trivial

end defs

end Perennial.raxos.msg

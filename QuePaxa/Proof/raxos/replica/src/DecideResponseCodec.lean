/-
**`DecideResponse`'s grpc reply model as protobuf's codec** (#81 K-a2, step S6 preparation, 2026-12-04;
survey row 43, blockers E, B, H): `pbDecideResponseT` (`PerTypeConsensus.lean`, `FetchBatches`' reply) restated
over its instance `pbQpDecRespC`/`pbQpDecRespO` (`PbDecideResponse.lean`), with the bridge `CodecAtE`, read
through `qpDecRespToM` (`ConsensusCodecBase.lean`).

- `send` (a frozen reply, as the old `dRespSend`): the instance's frozen message at a content whose value is
  `bs`, with no unknown fields at any level, its encoding below `2 ^ 32` (the old send's bound) (`dRespSendU`);
  `recv` the same without the bound (`dRespRecvU`, as the old `repDResp l .discard bs`). The old send's
  `batchIn` follows from the content; no UTF-8 conjunct (question B (ii)), no `isPkgInit` (`EmptyCodec.lean`).
- The instance's freeze law has landed (#37's `qpDecRespOwnC_freeze`): closed.
- **Compat**: the restated `recv` gives the old one's fields at every level (`dRespRecvU_fields`, through
  `ConsensusCodecRep.lean`'s `repDRBatchF`/`repDRSingleF`), not the old `repDResp` (blocker E). The producer's
  route (`dRespSendU_of_lit`) takes the batches frozen as the instance's elements (`qpDrBatchRoC`, their
  messages `qpDrSingleRoC`); building them owned needs `DecideResponse_ClientBatch`'s and its single
  message's freeze laws, which #37 has not stated (an ask).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCodec
public import QuePaxa.Proof.raxos.replica.src.PerTypeConsensus
public import QuePaxa.Proof.raxos.replica.src.PbOwnFreeze
public import QuePaxa.Proof.raxos.replica.src.ConsensusCodecRep

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial.raxos.msg

open Iris Iris.BI Perennial.EtcdGrove Perennial.EtcdGrove.QpxPb
open Perennial.raxos.pure (Batch)

/-- **The encodings of a `DecideResponse` holding `bs`** (heap-free): `qpDecRespEnc` of a content whose value
is `bs`, which marshals, with no unknown fields at any level. -/
def dRespRepEnc : List Batch → List w8 → Prop :=
  wireEncRel qpDecRespToM
    (fun c => (∀ k ∈ c.batches, models_lab.pbcodec.utf8Valid k.id = true ∧
        ∀ s ∈ k.msgs, models_lab.pbcodec.utf8Valid s.name = true) ∧ qpDecRespNoUf c) qpDecRespEnc

theorem qpDecRespUfValid_of_noUf (c : QpDecRespC) (h : qpDecRespNoUf c) : qpDecRespUfValid c :=
  ⟨by rw [h.1]; exact ufWire_nil _, fun k hk =>
    ⟨by rw [(h.2 k hk).1]; exact ufWire_nil _, fun s hs => by
      show ufWire qpDrSingleSchema s.uf
      rw [(h.2 k hk).2 s hs]; exact ufWire_nil _⟩⟩

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A received `*DecideResponse` holding `bs`** (S6's restated `recv`, frozen). -/
def dRespRecvU (l : Loc) (bs : List Batch) : IProp GF :=
  iprop(∃ c : QpDecRespC, (pbQpDecRespC (GF := GF)).data.roC l c ∗ ⌜qpDecRespToM c = bs ∧ qpDecRespNoUf c⌝)

/-- **A sender's `*DecideResponse` holding `bs`** (S6's restated `send`, frozen): `dRespRecvU`, its encoding
below `2 ^ 32`. -/
def dRespSendU (l : Loc) (bs : List Batch) : IProp GF :=
  iprop(∃ c : QpDecRespC, (pbQpDecRespC (GF := GF)).data.roC l c ∗
    ⌜qpDecRespToM c = bs ∧ qpDecRespNoUf c ∧ (encDResp bs).length < 2 ^ 32⌝)

instance dRespRecvU_persistent (l : Loc) (bs : List Batch) : Persistent (dRespRecvU (GF := GF) l bs) := by
  unfold dRespRecvU; rw [pbQpDecRespC_roC]; infer_instance

/-- **`pbDecideResponseT` restated over the instance.** -/
def pbDecideResponseTU : ProtoMsg GF :=
  { (pbDecideResponseT (GF := GF)).toProtoMsg with
    send := dRespSendU, recv := dRespRecvU, recv_persistent := fun l m => dRespRecvU_persistent l m }

theorem pbDecideResponseTU_send : (pbDecideResponseTU (GF := GF)).send = dRespSendU := rfl

open Iris.ProofMode in
/-- **What of the old `recv` the restated one gives** (`repDResp l .discard bs` without QuePaxa's runtime
invariants, at every level: see the file header). -/
theorem dRespRecvU_fields (l : Loc) (bs : List Batch) :
    dRespRecvU (GF := GF) l bs ⊢
      ∃ (x : raxos.replica.src.DecideResponse) (ps : List Loc), fieldsDResp l .discard x ∗
        ⌜x.unknownFields'.len = W64 0⌝ ∗ x.ClientBatches' ↦*{.discard} ps ∗
        repList repDRBatchF ps .discard bs := by
  unfold dRespRecvU
  rw [pbQpDecRespC_roC]
  unfold qpDecRespRoC qpDecRespSubs pbMsg
  iintro ⟨%c, ⟨%Hn, ⟨%ss, %ps, #HD, #Hps, #Hk⟩, ⟨-, ⟨%us, #HU, #HUs⟩, -⟩, -⟩, %Hc⟩
  obtain ⟨rfl, hn⟩ := Hc
  rw [hn.1]
  simp only [qpDecRespToM]
  ihave %Hl := ownSlice_nil_len us _ $$ HUs
  ihave Hr := repList_of_bigSepL2 repDRBatchF qpDrBatchRoC qpDrBatchToM qpDrBatchNoUf
    (fun p k hk => qpDrBatchRoC_F p k hk) ps c.batches hn.2 $$ Hk
  iexists (raxos.replica.src.DecideResponse.mk (zero_val raxos.replica.src.DecideResponse).state'
    (zero_val raxos.replica.src.DecideResponse).sizeCache' us ss), ps
  unfold fieldsDResp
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
/-- **The producer's route to the restated `send`**: a struct literal (its unknown fields `nil`) with a slice
of frozen batches without unknown fields is an owned `DecideResponse` (the instance's intro law), frozen by
#37's `qpDecRespOwnC_freeze`. -/
theorem dRespSendU_of_lit (l : Loc) (v : raxos.replica.src.DecideResponse)
    (ps : List Loc) (ks : List QpDrBatchC) (ds du : DFrac) (hk : ∀ k ∈ ks, qpDrBatchNoUf k)
    (hb : (encDResp (ks.map qpDrBatchToM)).length < 2 ^ 32) :
    l ↦ v ∗ v.ClientBatches' ↦*{ds} ps ∗ ([∗list] p;k ∈ ps;ks, qpDrBatchRoC (GF := GF) p k) ∗
      v.unknownFields' ↦*{du} ([] : List w8) ⊢
      |={⊤}=> dRespSendU (GF := GF) l (ks.map qpDrBatchToM) := by
  iintro H
  ihave Ho := qpDecRespOwnC_intro l v ps ks ds du [] (ufWire_nil _) $$ H
  have hf : qpDecRespOwnC (GF := GF) l ⟨ks, []⟩ ⊢ |={⊤}=> qpDecRespRoC l ⟨ks, []⟩ :=
    qpDecRespOwnC_freeze l _ ⊤
  imod hf $$ Ho with Hr
  imodintro
  unfold dRespSendU
  rw [pbQpDecRespC_roC]
  iexists (⟨ks, []⟩ : QpDecRespC)
  iframe Hr
  ipureintro; exact ⟨rfl, ⟨rfl, hk⟩, hb⟩

open Iris.ProofMode in
/-- **The restated `pbDecideResponseT` is protobuf's codec at `pbQpDecRespC`** (closed: the instance's freeze
law is #37's). -/
theorem pbDecideResponseTU_codecAt :
    (pbDecideResponseTU (GF := GF)).CodecAtE dRespRepEnc pbQpDecRespC pbQpDecRespO qpDecRespToM := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro m bs ⟨c, rfl, ⟨hm, hn⟩, rfl⟩
    exact ⟨c, rfl, hm, (pbQpDecRespC_ufValid c).2 (qpDecRespUfValid_of_noUf c hn), rfl⟩
  · -- the sender's message: frozen, comes back
    intro l m
    rw [pbDecideResponseTU_send]
    unfold dRespSendU
    rw [pbQpDecRespC_roC]
    iintro ⟨%c, #Hc, %Hm⟩
    obtain ⟨rfl, hn, hb⟩ := Hm
    iexists PbHold.frozen, c
    simp only [pbHeld, pbQpDecRespC_roC]
    isplitr
    · ipureintro
      refine ⟨rfl, fun hm => ⟨c, rfl, ⟨hm, hn⟩, rfl⟩, fun _ => ?_⟩
      show qpDecRespSize c ≤ (encDResp (qpDecRespToM c)).length
      rw [← qpDecRespEnc_length, qpDecRespEnc_eq c hn]; exact Nat.le_refl _
    isplitr
    · iexact Hc
    · iintro -
      iexists c
      isplitr
      · iexact Hc
      · ipureintro; exact ⟨rfl, hn, hb⟩
  · -- a blank message is any owned message
    intro l
    change iprop(l ↦ (zero_val raxos.replica.src.DecideResponse)) ⊢ qpDecRespAny l
    unfold qpDecRespAny
    iintro H; iexists _; iexact H
  · -- an owned message is any owned message
    intro l
    exact .rfl
  · -- the decoded message: owned, frozen by #37's law; no unknown fields (the only content with its
    -- encoding)
    intro l c _ huniq henc
    obtain ⟨c', -, ⟨hm', hn'⟩, he⟩ := henc
    have hc' : c' = c :=
      huniq c' hm' ((pbQpDecRespC_ufValid c').2 (qpDecRespUfValid_of_noUf c' hn')) he.symm
    rw [hc'] at hn'
    have hf : qpDecRespOwnC (GF := GF) l c ⊢ |={⊤}=> qpDecRespRoC l c := qpDecRespOwnC_freeze l c ⊤
    change qpDecRespOwnC l c ⊢ |={⊤}=> dRespRecvU l (qpDecRespToM c) ∗ iprop(True)
    iintro H
    imod hf $$ H with Hr
    imodintro
    isplitl
    · unfold dRespRecvU
      rw [pbQpDecRespC_roC]
      iexists c
      iframe Hr
      ipureintro; exact ⟨rfl, hn'⟩
    · ipureintro; trivial

end defs

end Perennial.raxos.msg

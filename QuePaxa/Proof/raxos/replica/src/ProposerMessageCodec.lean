/-
**`ProposerMessage`'s grpc request model** (`ESP`'s request), `pbProposerMessageT`: protobuf's codec at the instance
`pbQpPmC`/`pbQpPmO` of its generated `PbModel*` methods (`PbProposerMessage.lean`), read through `qpPmToM`
(`ConsensusCodecBase.lean`), `pbProposerMessageT_codecAt`.

- `recv` (`pmMsgU`, a frozen request): the instance's frozen message at a content whose value is `m`, with no unknown
  fields at any level; `send` (`pmSendU`) also says that its strings are valid UTF-8, so that it marshals
  (`pbProposerMessageT_sendMarshals`: its generated marshal is exact in the order of its calls, `PbExactSeqOk`, which
  asks it of the sender).
- The freeze law `qpPmFreezeLaw` (`qpPmOwnC_freeze`, `PbOwnFreeze.lean`) is a hypothesis of the receive clause and of
  `pmSendU_of_lit` (a literal whose proposal and slots are frozen as the instance's sub-messages, `optQpPmProp`,
  `qpPmSlotRoC`, and whose value is well formed, `pmOk`, is a message to send); `pmMsgU_fields`: the program's fields
  of a received request, at every level (`repPropF`, `repPMBatchF`, `repPMSingleF`, `repPMSlotF`).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCodec
public import QuePaxa.Proof.raxos.replica.src.PerTypeConsensusDefs
public import QuePaxa.Proof.raxos.proto.client.PbClientBatchWire
public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage
public import QuePaxa.Proof.raxos.replica.src.ConsensusCodecRep

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial.raxos.msg

open Iris Iris.BI Perennial.EtcdGrove Perennial.EtcdGrove.QpxPb

/-- **The encodings of a `ProposerMessage` holding `m`** (heap-free): `qpPmEnc` of a content whose value is
`m`, which marshals, with no unknown fields at any level. -/
def pmReqEnc : PM → List w8 → Prop :=
  wireEncRel qpPmToM (fun c => qpPmMarshals c ∧ qpPmNoUf c) qpPmEnc

theorem qpPmUfValid_of_noUf (c : QpPmC) (h : qpPmNoUf c) : qpPmUfValid c := by
  obtain ⟨hu, hp, hs⟩ := h
  refine ⟨by rw [hu]; exact ufWire_nil _, fun k e => ?_, fun k hk => ?_⟩
  · obtain ⟨hku, hkb⟩ := hp k e
    refine ⟨by rw [hku]; exact ufWire_nil _, fun b hb => ⟨by rw [(hkb b hb).1]; exact ufWire_nil _, fun s hs' => ?_⟩⟩
    show ufWire qpPmSingleSchema s.uf
    rw [(hkb b hb).2 s hs']; exact ufWire_nil _
  · show ufWire qpPmSlotSchema k.uf
    rw [hs k hk]; exact ufWire_nil _

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A received `*ProposerMessage` holding `m`** (`recv`, a frozen request). -/
def pmMsgU (l : Loc) (m : PM) : IProp GF :=
  iprop(∃ c : QpPmC, (pbQpPmC (GF := GF)).data.roC l c ∗ ⌜qpPmToM c = m ∧ qpPmNoUf c⌝)

instance pmMsgU_persistent (l : Loc) (m : PM) : Persistent (pmMsgU (GF := GF) l m) := by
  unfold pmMsgU; rw [pbQpPmC_roC]; infer_instance

/-- **A sender's `*ProposerMessage` holding `m`** (`send`): `pmMsgU` at a content that marshals (its strings valid
UTF-8). -/
def pmSendU (l : Loc) (m : PM) : IProp GF :=
  iprop(∃ c : QpPmC, (pbQpPmC (GF := GF)).data.roC l c ∗ ⌜qpPmToM c = m ∧ qpPmNoUf c ∧ qpPmMarshals c⌝)

instance pmSendU_persistent (l : Loc) (m : PM) : Persistent (pmSendU (GF := GF) l m) := by
  unfold pmSendU; rw [pbQpPmC_roC]; infer_instance

/-- **A content whose value is well formed marshals** (`pmOk`: its strings are valid UTF-8). -/
theorem qpPmMarshals_of_ok (c : QpPmC) (h : pmOk (qpPmToM c)) : qpPmMarshals c := by
  obtain ⟨-, -, -, hp, hs⟩ := h
  refine ⟨fun k e => ?_, fun k hk s hs' => (strOk_iff s).1 ((hs _ (List.mem_map_of_mem hk)).2.2 s hs')⟩
  obtain ⟨-, -, -, hi, hb⟩ := hp (qpPmPropToM k) (by simp only [qpPmToM, e, Option.map])
  refine ⟨fun s hs' => (strOk_iff s).1 (hi s hs'), fun b hb' => ?_⟩
  obtain ⟨-, h1, h2⟩ := hb _ (List.mem_map_of_mem hb')
  exact ⟨(strOk_iff _).1 h1, fun s hs' => (strOk_iff _).1 (h2 _ (List.mem_map_of_mem (f := (·.name)) hs'))⟩

/-- **The message model of `*ProposerMessage`, `ESP`'s request, over its instance**: protobuf's codec (`pbProposerMessageT_codecAt`),
`enc` the encodings of its values. -/
def pbProposerMessageT : ProtoMsgT GF where
  ty := raxos.replica.src.ProposerMessage.ty
  M := PM
  tree := pmTree
  enc := some pmReqEnc
  send := pmSendU
  wireLen := fun m => (encPM m).length
  recv := pmMsgU
  recv_persistent := fun l m => pmMsgU_persistent l m
  blank l := iprop(l ↦ (zero_val raxos.replica.src.ProposerMessage))
  own l := iprop(∃ v : raxos.replica.src.ProposerMessage, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

theorem pbProposerMessageT_send : (pbProposerMessageT (GF := GF)).send = pmSendU := rfl

/-- **The instance's freeze law**: an owned `ProposerMessage` can be frozen. -/
abbrev qpPmFreezeLaw : Prop :=
  ∀ (l : Loc) (c : QpPmC), (pbQpPmO (GF := GF)).ownC l c ⊢ |={⊤}=> (pbQpPmC (GF := GF)).data.roC l c

open Iris.ProofMode in
/-- A frozen optional proposal with no unknown fields gives the old one's fields (`repPM`'s `P` conjunct
without the runtime invariants). -/
theorem optQpPmProp_F (pk : Loc) (o : Option QpPmPropC) (h : ∀ k, o = some k → qpPmPropNoUf k) :
    optQpPmProp (GF := GF) pk o ⊢
      (match o.map qpPmPropToM with
       | none => iprop(⌜pk = null⌝)
       | some p => repPropF pk .discard p) := by
  cases o with
  | none => simp only [optQpPmProp, Option.map]; iintro H; iexact H
  | some k =>
    simp only [optQpPmProp, Option.map]
    exact qpPmPropRoC_F pk k (h k rfl)

open Iris.ProofMode in
/-- **The program's fields of a received message.** -/
theorem pmMsgU_fields (l : Loc) (m : PM) :
    pmMsgU (GF := GF) l m ⊢
      ∃ (x : raxos.replica.src.ProposerMessage) (sps : List Loc), fieldsPM l .discard x ∗
        ⌜x.unknownFields'.len = W64 0⌝ ∗
        ⌜sint.Z x.Sender' = m.sender ∧ sint.Z x.Index' = m.index ∧ sint.Z x.S' = m.s⌝ ∗
        (match m.p with
         | none => iprop(⌜x.P' = null⌝)
         | some p => repPropF x.P' .discard p) ∗
        x.DecidedSlots' ↦*{.discard} sps ∗ repList repPMSlotF sps .discard m.slots := by
  unfold pmMsgU
  rw [pbQpPmC_roC]
  unfold qpPmRoC qpPmSubs pbMsg
  iintro ⟨%c, ⟨%Hn, ⟨%pk, %ss, %ps, #H1, #H2, #H3, #H4, #HD, #Hps, #Hp, #Hk⟩, ⟨-, ⟨%us, #HU, #HUs⟩, -⟩, -⟩,
    %Hc⟩
  obtain ⟨rfl, hn⟩ := Hc
  rw [hn.1]
  ihave %Hl := ownSlice_nil_len us _ $$ HUs
  ihave Hr := repList_of_bigSepL2 repPMSlotF qpPmSlotRoC qpPmSlotToM (fun k => k.uf = [])
    (fun p k hk => qpPmSlotRoC_F p k hk) ps c.slots hn.2.2 $$ Hk
  ihave HP := optQpPmProp_F pk c.p hn.2.1 $$ Hp
  iexists (raxos.replica.src.ProposerMessage.mk (zero_val raxos.replica.src.ProposerMessage).state'
    (zero_val raxos.replica.src.ProposerMessage).sizeCache' us c.sender c.index pk c.s ss), ps
  simp only [qpPmToM]
  unfold fieldsPM
  isplitr
  · isplitr
    · ipureintro; exact Hn
    isplitr
    · iexact HU
    isplitr
    · iexact H1
    isplitr
    · iexact H2
    isplitr
    · iexact H3
    isplitr
    · iexact H4
    isplitr
    · iexact HD
    · itrivial
  isplitr
  · ipureintro; exact Hl
  isplitr
  · ipureintro; exact ⟨trivial, trivial, trivial⟩
  isplitl [HP]
  · iexact HP
  isplitr
  · iexact Hps
  · iexact Hr

open Iris.ProofMode in
/-- **The producer's route to `send`**: a struct literal (its unknown fields `nil`) with a
frozen proposal (or `nil`) and a slice of frozen slots, all without unknown fields, is an owned
`ProposerMessage` (the instance's intro law), frozen by the instance's freeze law. -/
theorem pmSendU_of_lit (hfz : qpPmFreezeLaw (GF := GF)) (l : Loc) (v : raxos.replica.src.ProposerMessage)
    (op : Option QpPmPropC) (ps : List Loc) (ks : List QpPmSlotC) (ds du : DFrac)
    (hp : ∀ k, op = some k → qpPmPropNoUf k) (hk : ∀ k ∈ ks, k.uf = [])
    (hm : pmOk (qpPmToM ⟨v.Sender', v.Index', op, v.S', ks, []⟩)) :
    l ↦ v ∗ optQpPmProp (GF := GF) v.P' op ∗ v.DecidedSlots' ↦*{ds} ps ∗
      ([∗list] p;k ∈ ps;ks, qpPmSlotRoC (GF := GF) p k) ∗ v.unknownFields' ↦*{du} ([] : List w8) ⊢
      |={⊤}=> pmSendU (GF := GF) l (qpPmToM ⟨v.Sender', v.Index', op, v.S', ks, []⟩) := by
  iintro H
  ihave Ho := qpPmOwnC_intro l v op ps ks ds du [] (ufWire_nil _) $$ H
  have hf : qpPmOwnC (GF := GF) l ⟨v.Sender', v.Index', op, v.S', ks, []⟩ ⊢
      |={⊤}=> qpPmRoC l ⟨v.Sender', v.Index', op, v.S', ks, []⟩ := hfz l _
  imod hf $$ Ho with Hr
  imodintro
  unfold pmSendU
  rw [pbQpPmC_roC]
  iexists (⟨v.Sender', v.Index', op, v.S', ks, []⟩ : QpPmC)
  iframe Hr
  ipureintro; exact ⟨rfl, ⟨rfl, hp, hk⟩, qpPmMarshals_of_ok _ hm⟩

open Iris.ProofMode in
/-- **`ProposerMessage`'s sends marshal** (`SendMarshalsW`): a sender's strings are valid UTF-8 (`pmSendU`). -/
theorem pbProposerMessageT_sendMarshals :
    (pbProposerMessageT (GF := GF)).toProtoMsg.SendMarshalsW (fun m => m) pmReqEnc pbQpPmC pbQpPmO qpPmToM := by
  intro l m
  rw [pbProposerMessageT_send]
  unfold pmSendU
  rw [pbQpPmC_roC]
  iintro ⟨%c, #Hc, %Hm⟩
  obtain ⟨rfl, hn, hm⟩ := Hm
  iexists PbHold.frozen, c
  simp only [pbHeld, pbQpPmC_roC]
  isplitr
  · ipureintro
    refine ⟨rfl, hm, ⟨c, rfl, ⟨hm, hn⟩, rfl⟩, fun _ => ?_⟩
    show qpPmSize c ≤ (encPM (qpPmToM c)).length
    rw [← qpPmEnc_length, qpPmEnc_eq c hn]; exact Nat.le_refl _
  isplitr
  · iexact Hc
  · iintro -
    iexists c
    isplitr
    · iexact Hc
    · ipureintro; exact ⟨rfl, hn, hm⟩

open Iris.ProofMode in
/-- **`pbProposerMessageT` is protobuf's codec at `pbQpPmC`** (given the instance's freeze
law). -/
theorem pbProposerMessageT_codecAt (hfz : qpPmFreezeLaw (GF := GF)) :
    (pbProposerMessageT (GF := GF)).toProtoMsg.CodecAtE pmReqEnc pbQpPmC pbQpPmO qpPmToM := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro m bs ⟨c, rfl, ⟨hm, hn⟩, rfl⟩
    exact ⟨c, rfl, hm, (pbQpPmC_ufValid c).2 (qpPmUfValid_of_noUf c hn), rfl⟩
  · -- the sender's message: frozen, comes back
    intro l m
    rw [pbProposerMessageT_send]
    unfold pmSendU
    rw [pbQpPmC_roC]
    iintro ⟨%c, #Hc, %Hm⟩
    obtain ⟨rfl, hn, hmc⟩ := Hm
    iexists PbHold.frozen, c
    simp only [pbHeld, pbQpPmC_roC]
    isplitr
    · ipureintro
      refine ⟨rfl, fun hm => ⟨c, rfl, ⟨hm, hn⟩, rfl⟩, fun _ => ?_⟩
      show qpPmSize c ≤ (encPM (qpPmToM c)).length
      rw [← qpPmEnc_length, qpPmEnc_eq c hn]; exact Nat.le_refl _
    isplitr
    · iexact Hc
    · iintro -
      iexists c
      isplitr
      · iexact Hc
      · ipureintro; exact ⟨rfl, hn, hmc⟩
  · -- a blank message is any owned message
    intro l
    change iprop(l ↦ (zero_val raxos.replica.src.ProposerMessage)) ⊢ qpPmAny l
    unfold qpPmAny
    iintro H; iexists _; iexact H
  · -- an owned message is any owned message
    intro l
    exact .rfl
  · -- the decoded message: owned, frozen by the instance's law; no unknown fields (the only content with
    -- its encoding)
    intro l c _ huniq henc
    obtain ⟨c', -, ⟨hm', hn'⟩, he⟩ := henc
    have hc' : c' = c := huniq c' hm' ((pbQpPmC_ufValid c').2 (qpPmUfValid_of_noUf c' hn')) he.symm
    rw [hc'] at hn'
    have hf : qpPmOwnC (GF := GF) l c ⊢ |={⊤}=> qpPmRoC l c := hfz l c
    change qpPmOwnC l c ⊢ |={⊤}=> pmMsgU l (qpPmToM c) ∗ iprop(True)
    iintro H
    imod hf $$ H with Hr
    imodintro
    isplitl
    · unfold pmMsgU
      rw [pbQpPmC_roC]
      iexists c
      iframe Hr
      ipureintro; exact ⟨rfl, hn'⟩
    · ipureintro; trivial

end defs

end Perennial.raxos.msg

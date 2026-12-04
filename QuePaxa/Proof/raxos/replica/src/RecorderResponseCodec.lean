/-
**`RecorderResponse`'s grpc reply model as protobuf's codec** (#81 K-a2, step S6 preparation, 2026-12-04;
survey row 42, blockers E, B): `pbRecorderResponseT` (`PerTypeConsensus.lean`, `ESP`'s reply) restated over
its instance `pbQpRrC`/`pbQpRrO` (`PbRecorderResponse.lean`), with the bridge `CodecAtE`, read through
`qpRrToM` (`ConsensusCodecBase.lean`).

- `send` (a frozen reply, as the old `rrSend`): the instance's frozen message (`roC`) at a content whose value
  is `r`, with no unknown fields at any level and its encoding below `2 ^ 32` (the old send's bound,
  `grpcRepliesBounded`) (`rrSendU`). No UTF-8 conjunct (question B (ii)), no `isPkgInit` (`EmptyCodec.lean`).
- **The decoded reply is the caller's, owned** (`recvOwn`, `rrOwnU`: the instance's `ownC` at a content whose
  value is `r`, no unknown fields at any level), and `recv` is `True`. The old model split it in two, the
  program's fields read-only (`rrRecv`) and the top-level runtime fields owned (`rrRtOwn`), because the
  proposer copies the reply by value (`*r`, `proposer.go:509`), which reads `state` and `sizeCache` too; a
  frozen `roC` keeps those two in protobuf's `pbMsg` invariant, from which no struct load can read them, so the
  restated reply is owned whole (the old model's own justification: grpc-go keeps no reference to the reply
  once `Invoke` returns). The receive clause then needs no freeze law (`decC` is `ownC`).
- **Compat, the consumer's side** (`rrOwnU_copy`): the owned reply gives the proposer's copy, the whole
  top-level struct `↦□` (`repRRc`'s first conjuncts), with its `F`/`M` proposals' **fields** (`repRRPropF`,
  `repRRProp` without its runtime invariant); not `repRRc` itself: its `repOpt repRRProp _ .discard` holds
  each proposal's `ptRRProp l .discard`, whose `inv pbRtN (rtRRProp l)` (QuePaxa's sealed invariant) no
  instance predicate gives (blocker E).
- **Compat, the producer's side** (`rrSendU_of_lit`): a literal with frozen `Proposal`s (the instance's
  sub-message `roC`, `optQpRrProp`), its unknown fields `nil`, is frozen by #37's `qpRrOwnC_freeze` (landed).
  A producer that builds its `Proposal`s owned also needs `RecorderResponse_Proposal`'s freeze law (`qpRrPropOwnC
  l k ⊢ |={E}=> qpRrPropRoC l k`), which #37 has not stated (an ask).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCodec
public import QuePaxa.Proof.raxos.replica.src.PerTypeConsensus
public import QuePaxa.Proof.raxos.replica.src.PbOwnFreeze
public import QuePaxa.Proof.raxos.replica.src.ConsensusCodecBase

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial.raxos.msg

open Iris Iris.BI Perennial.EtcdGrove Perennial.EtcdGrove.QpxPb

/-- **The encodings of a `RecorderResponse` holding `r`** (heap-free): `qpRrEnc` of a content whose value is
`r`, which marshals, with no unknown fields at any level. -/
def rrRepEnc : RR → List w8 → Prop :=
  wireEncRel qpRrToM (fun c => qpRrMarshals c ∧ qpRrNoUf c) qpRrEnc

theorem qpRrUfValid_of_noUf (c : QpRrC) (h : qpRrNoUf c) : qpRrUfValid c := by
  obtain ⟨hu, hf, hm⟩ := h
  refine ⟨by rw [hu]; exact ufWire_nil _, fun k e => ?_, fun k e => ?_⟩
  · rw [hf k e]; exact ufWire_nil _
  · rw [hm k e]; exact ufWire_nil _

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A sender's `*RecorderResponse` holding `r`** (S6's restated `send`, a frozen reply): the instance's
frozen message at a content whose value is `r`, with no unknown fields at any level, its encoding below
`2 ^ 32`. -/
def rrSendU (l : Loc) (r : RR) : IProp GF :=
  iprop(∃ c : QpRrC, (pbQpRrC (GF := GF)).data.roC l c ∗
    ⌜qpRrToM c = r ∧ qpRrNoUf c ∧ (encRR r).length < 2 ^ 32⌝)

/-- **A decoded `*RecorderResponse` holding `r`, the caller's** (S6's restated `recvOwn`): the instance's
owned message at a content whose value is `r`, with no unknown fields at any level. -/
def rrOwnU (l : Loc) (r : RR) : IProp GF :=
  iprop(∃ c : QpRrC, (pbQpRrO (GF := GF)).ownC l c ∗ ⌜qpRrToM c = r ∧ qpRrNoUf c⌝)

/-- **`pbRecorderResponseT` restated over the instance** (`send` frozen; the decoded reply owned, `recvOwn`;
`recv` nothing). -/
def pbRecorderResponseTU : ProtoMsg GF :=
  { (pbRecorderResponseT (GF := GF)).toProtoMsg with
    send := rrSendU, recv := fun _ _ => iprop(True), recv_persistent := fun _ _ => inferInstance,
    recvOwn := rrOwnU }

theorem pbRecorderResponseTU_send : (pbRecorderResponseTU (GF := GF)).send = rrSendU := rfl

theorem pbQpRrO_ownC_eq : (pbQpRrO (GF := GF)).ownC = qpRrOwnC := rfl

/-- **A `*RecorderResponse_Proposal` at `l` holding `p`, its program's fields** (`repRRProp` without
QuePaxa's runtime invariant: see the file header). -/
def repRRPropF (l : Loc) (dq : DFrac) (p : RRProp) : IProp GF :=
  iprop(∃ x : raxos.replica.src.RecorderResponse_Proposal,
    fieldsRRProp l dq x ∗ ⌜x.unknownFields'.len = W64 0⌝ ∗
    ⌜sint.Z x.Priority' = p.prio ∧ sint.Z x.ProposerId' = p.pid ∧ sint.Z x.ThreadId' = p.tid⌝ ∗
    x.Ids' ↦*{dq} p.ids)

open Iris.ProofMode in
/-- A frozen `Proposal` with no unknown fields gives its program's fields. -/
theorem optQpRrProp_fields (p : Loc) (o : Option QpRrPropC) (h : ∀ k, o = some k → k.uf = []) :
    optQpRrProp (GF := GF) p o ⊢ repOpt repRRPropF p .discard (o.map qpRrPropToM) := by
  cases o with
  | none => simp only [optQpRrProp, Option.map, repOpt]; iintro H; iexact H
  | some k =>
    have hk := h k rfl
    simp only [optQpRrProp, Option.map, repOpt, qpRrPropToM]
    unfold qpRrPropRoC qpRrPropCells qpRrPropFields pbMsg repRRPropF
    iintro ⟨%Hn, ⟨%s1, ⟨#H1, #H2, #H3, #H4⟩, #HIs⟩, ⟨-, ⟨%us, #HU, #HUs⟩, -⟩, -⟩
    ihave %Hl := ownSlice_len _ _ _ $$ HUs
    iexists (raxos.replica.src.RecorderResponse_Proposal.mk
      (zero_val raxos.replica.src.RecorderResponse_Proposal).state'
      (zero_val raxos.replica.src.RecorderResponse_Proposal).sizeCache' us k.priority k.proposerId k.threadId s1)
    unfold fieldsRRProp
    isplitl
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
      · itrivial
    isplitr
    · ipureintro
      rw [hk] at Hl
      simp only [List.length_nil] at Hl
      show us.len = W64 0
      obtain ⟨h1, h2⟩ := Hl
      word
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl⟩
    · iexact HIs

open Iris.ProofMode in
/-- **The consumer's copy** (what the proposer keeps of a reply, `repRRc` but for its proposals' runtime
invariants, see the file header): the owned reply's top-level struct made read-only, its proposals' fields. -/
theorem rrOwnU_copy (l : Loc) (r : RR) :
    rrOwnU (GF := GF) l r ⊢ |==> ∃ x : raxos.replica.src.RecorderResponse, l ↦□ x ∗
      ⌜x.unknownFields'.len = W64 0⌝ ∗ ⌜sint.Z x.S' = r.s ∧ x.ClientBatchesNotFound' = r.notFound⌝ ∗
      repOpt repRRPropF x.F' .discard r.f ∗ repOpt repRRPropF x.M' .discard r.m := by
  unfold rrOwnU
  change iprop(∃ c : QpRrC, qpRrOwnC l c ∗ ⌜qpRrToM c = r ∧ qpRrNoUf c⌝) ⊢ _
  unfold qpRrOwnC qpRrOwnP
  iintro ⟨%c, ⟨%sc, %pf, %pm, %v, Hl, %Hv, #Hf, #Hm, %du, HUs⟩, %Hc⟩
  obtain ⟨rfl, hn⟩ := Hc
  obtain ⟨hS, hF, hM, hN, -, -⟩ := Hv
  ihave %Hlen := ownSlice_len _ _ _ $$ HUs
  ihave Hf' := optQpRrProp_fields pf c.f hn.2.1 $$ Hf
  ihave Hm' := optQpRrProp_fields pm c.m hn.2.2 $$ Hm
  ipersist Hl
  imodintro
  iexists v
  isplitr
  · iexact Hl
  isplitr
  · ipureintro
    rw [hn.1] at Hlen
    simp only [List.length_nil] at Hlen
    obtain ⟨h1, h2⟩ := Hlen
    word
  isplitr
  · ipureintro; simp only [qpRrToM]; exact ⟨by rw [hS], hN⟩
  rw [hF, hM]
  simp only [qpRrToM]
  isplitl [Hf']
  · iexact Hf'
  · iexact Hm'

open Iris.ProofMode in
/-- **The producer's route to the restated `send`**: a struct literal (its unknown fields `nil`, `↦* []` by
`ownSlice_nil`) with frozen `Proposal`s without unknown fields is an owned `RecorderResponse` (the instance's
intro law), frozen by #37's `qpRrOwnC_freeze`. -/
theorem rrSendU_of_lit (l : Loc) (v : raxos.replica.src.RecorderResponse) (ok op : Option QpRrPropC)
    (du : DFrac) (hk : ∀ k, ok = some k → k.uf = []) (hp : ∀ k, op = some k → k.uf = [])
    (hb : (encRR (qpRrToM ⟨v.S', ok, op, v.ClientBatchesNotFound', []⟩)).length < 2 ^ 32) :
    l ↦ v ∗ optQpRrProp v.F' ok ∗ optQpRrProp v.M' op ∗ v.unknownFields' ↦*{du} ([] : List w8) ⊢
      |={⊤}=> rrSendU (GF := GF) l (qpRrToM ⟨v.S', ok, op, v.ClientBatchesNotFound', []⟩) := by
  iintro H
  ihave Ho := qpRrOwnC_intro l v ok op du [] (ufWire_nil _) $$ H
  have hf : qpRrOwnC (GF := GF) l ⟨v.S', ok, op, v.ClientBatchesNotFound', []⟩ ⊢
      |={⊤}=> qpRrRoC l ⟨v.S', ok, op, v.ClientBatchesNotFound', []⟩ := qpRrOwnC_freeze l _ ⊤
  imod hf $$ Ho with Hr
  imodintro
  unfold rrSendU
  rw [pbQpRrC_roC]
  iexists (⟨v.S', ok, op, v.ClientBatchesNotFound', []⟩ : QpRrC)
  iframe Hr
  ipureintro; exact ⟨rfl, ⟨rfl, hk, hp⟩, hb⟩

open Iris.ProofMode in
/-- **The restated `pbRecorderResponseT` is protobuf's codec at `pbQpRrC`** (closed: no freeze law is
used, the decoded reply is owned). -/
theorem pbRecorderResponseTU_codecAt :
    (pbRecorderResponseTU (GF := GF)).CodecAtE rrRepEnc pbQpRrC pbQpRrO qpRrToM := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro m bs ⟨c, rfl, ⟨hm, hn⟩, rfl⟩
    exact ⟨c, rfl, hm, (pbQpRrC_ufValid c).2 (qpRrUfValid_of_noUf c hn), rfl⟩
  · -- the sender's message: frozen, comes back
    intro l m
    rw [pbRecorderResponseTU_send]
    unfold rrSendU
    rw [pbQpRrC_roC]
    iintro ⟨%c, #Hc, %Hm⟩
    obtain ⟨rfl, hn, hb⟩ := Hm
    iexists PbHold.frozen, c
    simp only [pbHeld, pbQpRrC_roC]
    isplitr
    · ipureintro
      refine ⟨rfl, fun hm => ⟨c, rfl, ⟨hm, hn⟩, rfl⟩, fun _ => ?_⟩
      show qpRrSize c ≤ (encRR (qpRrToM c)).length
      rw [← qpRrEnc_length, qpRrEnc_eq c hn]; exact Nat.le_refl _
    isplitr
    · iexact Hc
    · iintro -
      iexists c
      isplitr
      · iexact Hc
      · ipureintro; exact ⟨rfl, hn, hb⟩
  · -- a blank message is any owned message
    intro l
    change iprop(l ↦ (zero_val raxos.replica.src.RecorderResponse)) ⊢ qpRrAny l
    unfold qpRrAny
    iintro H; iexists _; iexact H
  · -- an owned message is any owned message
    intro l
    exact .rfl
  · -- the decoded message: owned, the caller's; no unknown fields (the only content with its encoding)
    intro l c _ huniq henc
    obtain ⟨c', -, ⟨hm', hn'⟩, he⟩ := henc
    have hc' : c' = c :=
      huniq c' hm' ((pbQpRrC_ufValid c').2 (qpRrUfValid_of_noUf c' hn')) he.symm
    rw [hc'] at hn'
    change qpRrOwnC l c ⊢ |={⊤}=> iprop(True) ∗ rrOwnU l (qpRrToM c)
    iintro H
    imodintro
    isplitr
    · ipureintro; trivial
    unfold rrOwnU
    simp only [pbQpRrO_ownC_eq]
    iexists c
    iframe H
    ipureintro; exact ⟨rfl, hn'⟩

end defs

end Perennial.raxos.msg

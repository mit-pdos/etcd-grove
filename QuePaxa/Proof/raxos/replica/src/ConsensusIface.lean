/-
**The interface of QuePaxa's six grpc message models** (#81 step S-B, `notes/` of the helper: LAWS.md): what
the replica and the proposer use of `pbProposerMessageT`, `pbDecideRequestT`, `pbDecisionsT`,
`pbRecorderResponseT`, `pbDecideResponseT` and `pbEmptyT` (`PerTypeConsensus.lean`), so that no consumer
unfolds a model's `send`/`recv`/`recvOwn` or the `rep*` of a message that crosses gRPC.

- **Producer laws** (`pb*T_send_intro`): a Go composite literal (`pbLit`: `state` and unknown fields zero),
  its sub-messages in their sender form, is the model's `send`.
- **Reader laws** (`pb*T_recv_view`): the model's `recv` (and `recvOwn`) gives the consumer's view, the
  message's program fields (`rep*F`, `rrCopyF`: `ConsensusCodecRep.lean`).
- **Sub-message sender predicates** (`pmSingleS`, `pmBatchS`, `pmSlotS`, `pmPropS`, `rrPropS`, `drSingleS`,
  `drBatchS`, `decSlotS`), each with its producer law (`*_intro`) and view (`*_view`).

Every statement here names only the models' fields, points-to of literals, pure values, the views and the
sender predicates, and is proved again for the models restated over protobuf's instances
(`ConsensusIfaceU.lean`, the `pb*TU` of the `*Codec.lean` files). At the switch, the models' texts and the
sender predicates' bodies are replaced by those, with these proofs; the consumers do not change.

The proofs here are over the old texts (`rep*` at `.discard`): a producer allocates each message's runtime
invariant (`pt*_share`), a reader forgets it.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PerTypeConsensus
public import QuePaxa.Proof.raxos.replica.src.ConsensusIfaceBase

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial.raxos.msg

open Iris Iris.BI Iris.ProofMode Perennial.EtcdGrove
open Perennial.raxos.pure (Batch)
open raxos.replica.src

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-! ## The sub-messages' sender predicates (old bodies: shared `rep*`) -/

/-- A sender's `*ProposerMessage_ClientBatch_SingleMessage` holding `s`. -/
def pmSingleS (l : Loc) (s : GoString) : IProp GF := repPMSingle l .discard s
/-- A sender's `*ProposerMessage_ClientBatch` holding `b`. -/
def pmBatchS (l : Loc) (b : Batch) : IProp GF := repPMBatch l .discard b
/-- A sender's `*ProposerMessage_DecidedSlot` holding `d`. -/
def pmSlotS (l : Loc) (d : DSlot) : IProp GF := repPMSlot l .discard d
/-- A sender's `*ProposerMessage_Proposal` holding `p`. -/
def pmPropS (l : Loc) (p : Prop') : IProp GF := repProp l .discard p
/-- A sender's `*RecorderResponse_Proposal` holding `p`. -/
def rrPropS (l : Loc) (p : RRProp) : IProp GF := repRRProp l .discard p
/-- A sender's `*DecideResponse_ClientBatch_SingleMessage` holding `s`. -/
def drSingleS (l : Loc) (s : GoString) : IProp GF := repDRSingle l .discard s
/-- A sender's `*DecideResponse_ClientBatch` holding `b`. -/
def drBatchS (l : Loc) (b : Batch) : IProp GF := repDRBatch l .discard b
/-- A sender's `*Decisions_DecidedSlot` holding `d`. -/
def decSlotS (l : Loc) (d : DSlot) : IProp GF := repDecSlot l .discard d

instance pmSingleS_persistent (l : Loc) (s : GoString) : Persistent (pmSingleS (GF := GF) l s) := by
  unfold pmSingleS; infer_instance
instance pmBatchS_persistent (l : Loc) (b : Batch) : Persistent (pmBatchS (GF := GF) l b) := by
  unfold pmBatchS; infer_instance
instance pmSlotS_persistent (l : Loc) (d : DSlot) : Persistent (pmSlotS (GF := GF) l d) := by
  unfold pmSlotS; infer_instance
instance pmPropS_persistent (l : Loc) (p : Prop') : Persistent (pmPropS (GF := GF) l p) := by
  unfold pmPropS; infer_instance
instance rrPropS_persistent (l : Loc) (p : RRProp) : Persistent (rrPropS (GF := GF) l p) := by
  unfold rrPropS; infer_instance
instance drSingleS_persistent (l : Loc) (s : GoString) : Persistent (drSingleS (GF := GF) l s) := by
  unfold drSingleS; infer_instance
instance drBatchS_persistent (l : Loc) (b : Batch) : Persistent (drBatchS (GF := GF) l b) := by
  unfold drBatchS; infer_instance
instance decSlotS_persistent (l : Loc) (d : DSlot) : Persistent (decSlotS (GF := GF) l d) := by
  unfold decSlotS; infer_instance

/-! ### Producer laws -/

theorem pmSingleS_intro (l : Loc) (v : ProposerMessage_ClientBatch_SingleMessage)
    (h : pbLit v.state' v.unknownFields') :
    l ↦ v ⊢ |={⊤}=> pmSingleS (GF := GF) l v.Message' := by
  iintro Hv
  imod ptPMSingle_share ⊤ l v (by rw [h.1]; exact stateOk_zero _) $$ Hv with #Hv
  imodintro
  unfold pmSingleS repPMSingle
  iexists v
  iframe #
  ipureintro; exact ⟨by rw [h.2]; rfl, rfl⟩

theorem drSingleS_intro (l : Loc) (v : DecideResponse_ClientBatch_SingleMessage)
    (h : pbLit v.state' v.unknownFields') :
    l ↦ v ⊢ |={⊤}=> drSingleS (GF := GF) l v.Message' := by
  iintro Hv
  imod ptDRSingle_share ⊤ l v (by rw [h.1]; exact stateOk_zero _) $$ Hv with #Hv
  imodintro
  unfold drSingleS repDRSingle
  iexists v
  iframe #
  ipureintro; exact ⟨by rw [h.2]; rfl, rfl⟩

theorem pmBatchS_intro (l : Loc) (v : ProposerMessage_ClientBatch) (ps : List Loc) (ss : List GoString)
    (h : pbLit v.state' v.unknownFields') :
    l ↦ v ∗ v.Messages' ↦*□ ps ∗ repListS pmSingleS ps ss ⊢
      |={⊤}=> pmBatchS (GF := GF) l ⟨v.Id', sint.Z v.Sender', ss⟩ := by
  iintro ⟨Hv, #Hps, #Hss⟩
  imod ptPMBatch_share ⊤ l v (by rw [h.1]; exact stateOk_zero _) $$ Hv with #Hv
  imodintro
  unfold pmBatchS repPMBatch
  iexists v, ps
  iframe #
  isplitr
  · ipureintro; rw [h.2]; rfl
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  ihave Hss' := repList_mono (fun p _ x => pmSingleS p x) repPMSingle .discard .discard
    (fun _ _ => .rfl) _ _ $$ Hss
  iexact Hss'

theorem drBatchS_intro (l : Loc) (v : DecideResponse_ClientBatch) (ps : List Loc) (ss : List GoString)
    (h : pbLit v.state' v.unknownFields') :
    l ↦ v ∗ v.Messages' ↦*□ ps ∗ repListS drSingleS ps ss ⊢
      |={⊤}=> drBatchS (GF := GF) l ⟨v.Id', sint.Z v.Sender', ss⟩ := by
  iintro ⟨Hv, #Hps, #Hss⟩
  imod ptDRBatch_share ⊤ l v (by rw [h.1]; exact stateOk_zero _) $$ Hv with #Hv
  imodintro
  unfold drBatchS repDRBatch
  iexists v, ps
  iframe #
  isplitr
  · ipureintro; rw [h.2]; rfl
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  ihave Hss' := repList_mono (fun p _ x => drSingleS p x) repDRSingle .discard .discard
    (fun _ _ => .rfl) _ _ $$ Hss
  iexact Hss'

theorem pmSlotS_intro (l : Loc) (v : ProposerMessage_DecidedSlot) (ids : List GoString)
    (h : pbLit v.state' v.unknownFields') :
    l ↦ v ∗ v.Ids' ↦*□ ids ⊢ |={⊤}=> pmSlotS (GF := GF) l ⟨sint.Z v.Index', ids, sint.Z v.Proposer'⟩ := by
  iintro ⟨Hv, #Hids⟩
  imod ptPMSlot_share ⊤ l v (by rw [h.1]; exact stateOk_zero _) $$ Hv with #Hv
  imodintro
  unfold pmSlotS repPMSlot
  iexists v
  iframe #
  ipureintro; exact ⟨by rw [h.2]; rfl, rfl, rfl⟩

theorem decSlotS_intro (l : Loc) (v : Decisions_DecidedSlot) (ids : List GoString)
    (h : pbLit v.state' v.unknownFields') :
    l ↦ v ∗ v.Ids' ↦*□ ids ⊢ |={⊤}=> decSlotS (GF := GF) l ⟨sint.Z v.Index', ids, sint.Z v.Proposer'⟩ := by
  iintro ⟨Hv, #Hids⟩
  imod ptDecSlot_share ⊤ l v (by rw [h.1]; exact stateOk_zero _) $$ Hv with #Hv
  imodintro
  unfold decSlotS repDecSlot
  iexists v
  iframe #
  ipureintro; exact ⟨by rw [h.2]; rfl, rfl, rfl⟩

theorem rrPropS_intro (l : Loc) (v : RecorderResponse_Proposal) (ids : List GoString)
    (h : pbLit v.state' v.unknownFields') :
    l ↦ v ∗ v.Ids' ↦*□ ids ⊢
      |={⊤}=> rrPropS (GF := GF) l ⟨sint.Z v.Priority', sint.Z v.ProposerId', sint.Z v.ThreadId', ids⟩ := by
  iintro ⟨Hv, #Hids⟩
  imod ptRRProp_share ⊤ l v (by rw [h.1]; exact stateOk_zero _) $$ Hv with #Hv
  imodintro
  unfold rrPropS repRRProp
  iexists v
  iframe #
  ipureintro; exact ⟨by rw [h.2]; rfl, rfl, rfl, rfl⟩

theorem pmPropS_intro (l : Loc) (v : ProposerMessage_Proposal) (ids : List GoString) (ps : List Loc)
    (bs : List Batch) (h : pbLit v.state' v.unknownFields') :
    l ↦ v ∗ v.Ids' ↦*□ ids ∗ v.ClientBatches' ↦*□ ps ∗ repListS pmBatchS ps bs ⊢
      |={⊤}=> pmPropS (GF := GF) l
        ⟨sint.Z v.Priority', sint.Z v.ProposerId', sint.Z v.ThreadId', ids, bs⟩ := by
  iintro ⟨Hv, #Hids, #Hps, #Hbs⟩
  imod ptProp_share ⊤ l v (by rw [h.1]; exact stateOk_zero _) $$ Hv with #Hv
  imodintro
  unfold pmPropS repProp
  iexists v, ps
  iframe #
  isplitr
  · ipureintro; rw [h.2]; rfl
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl⟩
  ihave Hbs' := repList_mono (fun p _ x => pmBatchS p x) repPMBatch .discard .discard
    (fun _ _ => .rfl) _ _ $$ Hbs
  iexact Hbs'

/-! ### Views (a sender form's program fields) -/

theorem pmSingleS_view (l : Loc) (s : GoString) :
    pmSingleS (GF := GF) l s ⊢ repPMSingleF l .discard s := by
  unfold pmSingleS repPMSingle repPMSingleF
  iintro ⟨%x, Hx, %Hu, %Hm⟩
  ihave Hf := ptPMSingle_fields _ _ $$ Hx
  iexists x; iframe Hf; ipureintro; exact ⟨Hu, Hm⟩

theorem drSingleS_view (l : Loc) (s : GoString) :
    drSingleS (GF := GF) l s ⊢ repDRSingleF l .discard s := by
  unfold drSingleS repDRSingle repDRSingleF
  iintro ⟨%x, Hx, %Hu, %Hm⟩
  ihave Hf := ptDRSingle_fields _ _ $$ Hx
  iexists x; iframe Hf; ipureintro; exact ⟨Hu, Hm⟩

theorem pmSlotS_view (l : Loc) (d : DSlot) :
    pmSlotS (GF := GF) l d ⊢ repPMSlotF l .discard d := by
  unfold pmSlotS repPMSlot repPMSlotF
  iintro ⟨%x, Hx, %Hu, %Hm, Hids⟩
  ihave Hf := ptPMSlot_fields _ _ $$ Hx
  iexists x; iframe Hf Hids; ipureintro; exact ⟨Hu, Hm⟩

theorem decSlotS_view (l : Loc) (d : DSlot) :
    decSlotS (GF := GF) l d ⊢ repDecSlotF l .discard d := by
  unfold decSlotS repDecSlot repDecSlotF
  iintro ⟨%x, Hx, %Hu, %Hm, Hids⟩
  ihave Hf := ptDecSlot_fields _ _ $$ Hx
  iexists x; iframe Hf Hids; ipureintro; exact ⟨Hu, Hm⟩

theorem rrPropS_view (l : Loc) (p : RRProp) :
    rrPropS (GF := GF) l p ⊢ repRRPropF l .discard p := by
  unfold rrPropS repRRProp repRRPropF
  iintro ⟨%x, Hx, %Hu, %Hm, Hids⟩
  ihave Hf := ptRRProp_fields _ _ $$ Hx
  iexists x; iframe Hf Hids; ipureintro; exact ⟨Hu, Hm⟩

theorem pmBatchS_view (l : Loc) (b : Batch) :
    pmBatchS (GF := GF) l b ⊢ repPMBatchF l .discard b := by
  unfold pmBatchS repPMBatch repPMBatchF
  iintro ⟨%x, %ps, Hx, %Hu, %Hm, Hps, Hl⟩
  ihave Hf := ptPMBatch_fields _ _ $$ Hx
  ihave Hl := repList_mono repPMSingle repPMSingleF .discard .discard
    (fun p s => pmSingleS_view p s) _ _ $$ Hl
  iexists x, ps; iframe Hf Hps Hl; ipureintro; exact ⟨Hu, Hm⟩

theorem drBatchS_view (l : Loc) (b : Batch) :
    drBatchS (GF := GF) l b ⊢ repDRBatchF l .discard b := by
  unfold drBatchS repDRBatch repDRBatchF
  iintro ⟨%x, %ps, Hx, %Hu, %Hm, Hps, Hl⟩
  ihave Hf := ptDRBatch_fields _ _ $$ Hx
  ihave Hl := repList_mono repDRSingle repDRSingleF .discard .discard
    (fun p s => drSingleS_view p s) _ _ $$ Hl
  iexists x, ps; iframe Hf Hps Hl; ipureintro; exact ⟨Hu, Hm⟩

theorem pmPropS_view (l : Loc) (p : Prop') :
    pmPropS (GF := GF) l p ⊢ repPropF l .discard p := by
  unfold pmPropS repProp repPropF
  iintro ⟨%x, %ps, Hx, %Hu, %Hm, Hids, Hps, Hl⟩
  ihave Hf := ptProp_fields _ _ $$ Hx
  ihave Hl := repList_mono repPMBatch repPMBatchF .discard .discard
    (fun p b => pmBatchS_view p b) _ _ $$ Hl
  iexists x, ps; iframe Hf Hids Hps Hl; ipureintro; exact ⟨Hu, Hm⟩

/-! ### Ranges (the old sends' `*In` conjuncts; internal to the old proofs) -/

theorem pmBatchS_in (l : Loc) (b : Batch) : pmBatchS (GF := GF) l b ⊢ ⌜batchIn b⌝ := by
  unfold pmBatchS repPMBatch
  iintro ⟨%x, %ps, -, -, %Hm, -, -⟩
  ipureintro; unfold batchIn; rw [← Hm.1]; exact i64Ok_sintZ _

theorem drBatchS_in (l : Loc) (b : Batch) : drBatchS (GF := GF) l b ⊢ ⌜batchIn b⌝ := by
  unfold drBatchS repDRBatch
  iintro ⟨%x, %ps, -, -, %Hm, -, -⟩
  ipureintro; unfold batchIn; rw [← Hm.1]; exact i64Ok_sintZ _

theorem pmSlotS_in (l : Loc) (d : DSlot) : pmSlotS (GF := GF) l d ⊢ ⌜dslotIn d⌝ := by
  unfold pmSlotS repPMSlot
  iintro ⟨%x, -, -, %Hm, -⟩
  ipureintro; unfold dslotIn; rw [← Hm.1, ← Hm.2]; exact ⟨i64Ok_sintZ _, i64Ok_sintZ _⟩

theorem decSlotS_in (l : Loc) (d : DSlot) : decSlotS (GF := GF) l d ⊢ ⌜dslotIn d⌝ := by
  unfold decSlotS repDecSlot
  iintro ⟨%x, -, -, %Hm, -⟩
  ipureintro; unfold dslotIn; rw [← Hm.1, ← Hm.2]; exact ⟨i64Ok_sintZ _, i64Ok_sintZ _⟩

theorem rrPropS_in (l : Loc) (p : RRProp) : rrPropS (GF := GF) l p ⊢ ⌜rrPropIn p⌝ := by
  unfold rrPropS repRRProp
  iintro ⟨%x, -, -, %Hm, -⟩
  ipureintro; unfold rrPropIn; rw [← Hm.1, ← Hm.2.1, ← Hm.2.2]
  exact ⟨i64Ok_sintZ _, i64Ok_sintZ _, i64Ok_sintZ _⟩

theorem pmPropS_in (l : Loc) (p : Prop') : pmPropS (GF := GF) l p ⊢ ⌜propIn p⌝ := by
  unfold pmPropS repProp
  iintro ⟨%x, %ps, -, -, %Hm, -, -, Hl⟩
  ihave %Hb := repList_pure repPMBatch .discard batchIn (fun p b => pmBatchS_in p b) _ _ $$ Hl
  ipureintro; unfold propIn; rw [← Hm.1, ← Hm.2.1, ← Hm.2.2]
  exact ⟨i64Ok_sintZ _, i64Ok_sintZ _, i64Ok_sintZ _, Hb⟩

theorem optS_rrPropS_in (l : Loc) (o : Option RRProp) :
    optS (rrPropS (GF := GF)) l o ⊢ ⌜∀ p, o = some p → rrPropIn p⌝ := by
  cases o with
  | none => iintro -; ipureintro; intro p hp; cases hp
  | some q =>
    unfold optS
    iintro H
    ihave %Hq := rrPropS_in _ _ $$ H
    ipureintro; intro p hp; cases hp; exact Hq

theorem optS_rrPropS_rep (l : Loc) (o : Option RRProp) :
    optS (rrPropS (GF := GF)) l o ⊢ repOpt repRRProp l .discard o := by
  cases o <;> (unfold optS repOpt; try unfold rrPropS) <;> iintro H <;> iexact H

end defs

/-! ## The models' laws -/

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-! ### Every `send` is persistent (a sender's message is frozen) -/

instance pbProposerMessageT_send_persistent (l : Loc) (m : PM) :
    Persistent ((pbProposerMessageT (GF := GF)).send l m) := pmSend_persistent l m
instance pbDecideRequestT_send_persistent (l : Loc) (ids : List GoString) :
    Persistent ((pbDecideRequestT (GF := GF)).send l ids) := dReqSend_persistent l ids
instance pbDecisionsT_send_persistent (l : Loc) (ds : List DSlot) :
    Persistent ((pbDecisionsT (GF := GF)).send l ds) := decsSend_persistent l ds
instance pbRecorderResponseT_send_persistent (l : Loc) (r : RR) :
    Persistent ((pbRecorderResponseT (GF := GF)).send l r) := rrSend_persistent l r
instance pbDecideResponseT_send_persistent (l : Loc) (bs : List Batch) :
    Persistent ((pbDecideResponseT (GF := GF)).send l bs) := dRespSend_persistent l bs
instance pbEmptyT_send_persistent (l : Loc) (u : Unit) :
    Persistent ((pbEmptyT (GF := GF)).send l u) := emptySend_persistent l

/-! ### `ProposerMessage` (`ESP`'s request) -/

theorem pbProposerMessageT_wireLen (m : PM) :
    (pbProposerMessageT (GF := GF)).wireLen m = (encPM m).length := rfl

/-- **The producer's law**: a literal with its proposal (or `nil`) and its decided slots in sender form. -/
theorem pbProposerMessageT_send_intro (l : Loc) (v : ProposerMessage) (op : Option Prop')
    (sps : List Loc) (ds : List DSlot) (h : pbLit v.state' v.unknownFields') :
    isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗ l ↦ v ∗ optS pmPropS v.P' op ∗
      v.DecidedSlots' ↦*□ sps ∗ repListS pmSlotS sps ds ⊢
      |={⊤}=> (pbProposerMessageT (GF := GF)).send l
        ⟨sint.Z v.Sender', sint.Z v.Index', op, sint.Z v.S', ds⟩ := by
  iintro ⟨#Hpkg, Hv, #Hp, #Hsps, #Hds⟩
  ihave %Hdin := repList_pure (fun p _ x => pmSlotS p x) .discard dslotIn (fun p d => pmSlotS_in p d) _ _ $$ Hds
  ihave %Hpin : ⌜∀ p, op = some p → propIn p⌝ $$ [Hp]
  · cases op with
    | none => ipureintro; intro p hp; cases hp
    | some q =>
      unfold optS
      ihave %Hq := pmPropS_in _ _ $$ Hp
      ipureintro; intro p hp; cases hp; exact Hq
  imod ptPM_share ⊤ l v (by rw [h.1]; exact stateOk_zero _) $$ Hv with #Hv
  imodintro
  simp only [pbProposerMessageT]
  unfold pmSend repPM
  isplitr
  · ipureintro
    exact ⟨i64Ok_sintZ _, i64Ok_sintZ _, i64Ok_sintZ _, Hpin, Hdin⟩
  isplitr
  · iexact Hpkg
  iexists v, sps
  iframe #
  isplitr
  · ipureintro; rw [h.2]; rfl
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl⟩
  isplitr
  · cases op with
    | none => unfold optS; dsimp only; iexact Hp
    | some q => unfold optS pmPropS; dsimp only; iexact Hp
  ihave Hds' := repList_mono (fun p _ x => pmSlotS p x) repPMSlot .discard .discard
    (fun _ _ => .rfl) _ _ $$ Hds
  iexact Hds'

/-- **The reader's law**: a decoded request's view. -/
theorem pbProposerMessageT_recv_view (l : Loc) (m : PM) :
    (pbProposerMessageT (GF := GF)).recv l m ⊢ repPMF l .discard m := by
  show repPM l .discard m ⊢ _
  unfold repPM repPMF
  iintro ⟨%x, %sps, Hx, %Hu, %Hm, HP, Hsps, Hl⟩
  ihave Hf := ptPM_fields _ _ $$ Hx
  ihave Hl := repList_mono repPMSlot repPMSlotF .discard .discard
    (fun p d => pmSlotS_view p d) _ _ $$ Hl
  iexists x, sps
  iframe Hf Hsps Hl
  isplitr
  · ipureintro; exact Hu
  isplitr
  · ipureintro; exact Hm
  cases m.p with
  | none => dsimp only; iexact HP
  | some q => dsimp only; iapply pmPropS_view; unfold pmPropS; iexact HP

/-! ### `DecideRequest` (`FetchBatches`' request) -/

theorem pbDecideRequestT_wireLen (ids : List GoString) :
    (pbDecideRequestT (GF := GF)).wireLen ids = (encDReq ids).length := rfl

theorem pbDecideRequestT_send_intro (l : Loc) (v : DecideRequest) (ids : List GoString)
    (h : pbLit v.state' v.unknownFields') :
    isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗ l ↦ v ∗ v.Ids' ↦*□ ids ⊢
      |={⊤}=> (pbDecideRequestT (GF := GF)).send l ids := by
  iintro ⟨#Hpkg, Hv, #Hids⟩
  imod ptDReq_share ⊤ l v (by rw [h.1]; exact stateOk_zero _) $$ Hv with #Hv
  imodintro
  simp only [pbDecideRequestT]
  unfold dReqSend repDReq
  isplitr
  · iexact Hpkg
  iexists v
  iframe #
  ipureintro; rw [h.2]; rfl

theorem pbDecideRequestT_recv_view (l : Loc) (ids : List GoString) :
    (pbDecideRequestT (GF := GF)).recv l ids ⊢ repDReqF l .discard ids := by
  show repDReq l .discard ids ⊢ _
  unfold repDReq repDReqF
  iintro ⟨%x, Hx, %Hu, Hids⟩
  ihave Hf := ptDReq_fields _ _ $$ Hx
  iexists x; iframe Hf Hids; ipureintro; exact Hu

/-! ### `Decisions` (`InformDecision`'s request) -/

theorem pbDecisionsT_wireLen (ds : List DSlot) :
    (pbDecisionsT (GF := GF)).wireLen ds = (encDecs ds).length := rfl

theorem pbDecisionsT_send_intro (l : Loc) (v : Decisions) (ps : List Loc) (ds : List DSlot)
    (h : pbLit v.state' v.unknownFields') :
    isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗ l ↦ v ∗ v.DecidedSlots' ↦*□ ps ∗
      repListS decSlotS ps ds ⊢ |={⊤}=> (pbDecisionsT (GF := GF)).send l ds := by
  iintro ⟨#Hpkg, Hv, #Hps, #Hds⟩
  ihave %Hdin := repList_pure (fun p _ x => decSlotS p x) .discard dslotIn (fun p d => decSlotS_in p d) _ _ $$ Hds
  imod ptDecs_share ⊤ l v (by rw [h.1]; exact stateOk_zero _) $$ Hv with #Hv
  imodintro
  simp only [pbDecisionsT]
  unfold decsSend repDecs
  isplitr
  · ipureintro; exact Hdin
  isplitr
  · iexact Hpkg
  iexists v, ps
  iframe #
  isplitr
  · ipureintro; rw [h.2]; rfl
  ihave Hds' := repList_mono (fun p _ x => decSlotS p x) repDecSlot .discard .discard
    (fun _ _ => .rfl) _ _ $$ Hds
  iexact Hds'

theorem pbDecisionsT_recv_view (l : Loc) (ds : List DSlot) :
    (pbDecisionsT (GF := GF)).recv l ds ⊢ repDecsF l .discard ds := by
  show repDecs l .discard ds ⊢ _
  unfold repDecs repDecsF
  iintro ⟨%x, %ps, Hx, %Hu, Hps, Hl⟩
  ihave Hf := ptDecs_fields _ _ $$ Hx
  ihave Hl := repList_mono repDecSlot repDecSlotF .discard .discard
    (fun p d => decSlotS_view p d) _ _ $$ Hl
  iexists x, ps; iframe Hf Hps Hl; ipureintro; exact Hu

/-! ### `RecorderResponse` (`ESP`'s reply) -/

theorem pbRecorderResponseT_wireLen (r : RR) :
    (pbRecorderResponseT (GF := GF)).wireLen r = (encRR r).length := rfl

theorem pbRecorderResponseT_send_intro (l : Loc) (v : RecorderResponse) (f m : Option RRProp)
    (h : pbLit v.state' v.unknownFields')
    (hb : (encRR ⟨sint.Z v.S', f, m, v.ClientBatchesNotFound'⟩).length < 2 ^ 32) :
    isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗ l ↦ v ∗ optS rrPropS v.F' f ∗
      optS rrPropS v.M' m ⊢
      |={⊤}=> (pbRecorderResponseT (GF := GF)).send l ⟨sint.Z v.S', f, m, v.ClientBatchesNotFound'⟩ := by
  iintro ⟨#Hpkg, Hv, #HF, #HM⟩
  ihave %HFi := optS_rrPropS_in _ _ $$ HF
  ihave %HMi := optS_rrPropS_in _ _ $$ HM
  ihave #HF' := optS_rrPropS_rep _ _ $$ HF
  ihave #HM' := optS_rrPropS_rep _ _ $$ HM
  imod ptRR_share ⊤ l v (by rw [h.1]; exact stateOk_zero _) $$ Hv with #Hv
  imodintro
  simp only [pbRecorderResponseT]
  unfold rrSend repRR
  isplitr
  · ipureintro; exact ⟨⟨i64Ok_sintZ _, HFi, HMi⟩, hb⟩
  isplitr
  · iexact Hpkg
  iexists v
  iframe #
  ipureintro; exact ⟨by rw [h.2]; rfl, rfl, rfl⟩

theorem pbRecorderResponseT_send_wire (l : Loc) (r : RR) :
    (pbRecorderResponseT (GF := GF)).send l r ⊢ ⌜(encRR r).length < 2 ^ 32⌝ :=
  rrSend_wire l r

theorem repOpt_rrProp_view (l : Loc) (o : Option RRProp) :
    repOpt (GF := GF) repRRProp l .discard o ⊢ repOpt repRRPropF l .discard o := by
  cases o with
  | none => unfold repOpt; iintro H; iexact H
  | some p => unfold repOpt; exact rrPropS_view l p

/-- **The reader's law**: the decoded reply, whose runtime fields the caller owns, is the proposer's copy. -/
theorem pbRecorderResponseT_recv_view (l : Loc) (r : RR) :
    (pbRecorderResponseT (GF := GF)).recv l r ∗ (pbRecorderResponseT (GF := GF)).recvOwn l r ⊢
      |==> rrCopyF l r := by
  iintro ⟨Hr, Ho⟩
  ihave Hr' := (show (pbRecorderResponseT (GF := GF)).recv l r ⊢ rrRecv l r from .rfl) $$ Hr
  ihave Ho' := (show (pbRecorderResponseT (GF := GF)).recvOwn l r ⊢ rrRtOwn l from .rfl) $$ Ho
  imod rrRecv_copy l r $$ [$Hr' $Ho'] with Hc
  unfold repRRc
  icases Hc with ⟨%x, #Hx, %Hu, %Hs, #HF, #HM⟩
  ihave #HF' := repOpt_rrProp_view _ _ $$ HF
  ihave #HM' := repOpt_rrProp_view _ _ $$ HM
  imodintro
  unfold rrCopyF
  iexists x
  iframe #
  ipureintro; exact ⟨Hu, Hs⟩

/-! ### `DecideResponse` (`FetchBatches`' reply) -/

theorem pbDecideResponseT_wireLen (bs : List Batch) :
    (pbDecideResponseT (GF := GF)).wireLen bs = (encDResp bs).length := rfl

theorem pbDecideResponseT_send_intro (l : Loc) (v : DecideResponse) (ps : List Loc) (bs : List Batch)
    (h : pbLit v.state' v.unknownFields') (hb : (encDResp bs).length < 2 ^ 32) :
    isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗ l ↦ v ∗ v.ClientBatches' ↦*□ ps ∗
      repListS drBatchS ps bs ⊢ |={⊤}=> (pbDecideResponseT (GF := GF)).send l bs := by
  iintro ⟨#Hpkg, Hv, #Hps, #Hbs⟩
  ihave %Hbin := repList_pure (fun p _ x => drBatchS p x) .discard batchIn (fun p b => drBatchS_in p b) _ _ $$ Hbs
  imod ptDResp_share ⊤ l v (by rw [h.1]; exact stateOk_zero _) $$ Hv with #Hv
  imodintro
  simp only [pbDecideResponseT]
  unfold dRespSend repDResp
  isplitr
  · ipureintro; exact ⟨Hbin, hb⟩
  isplitr
  · iexact Hpkg
  iexists v, ps
  iframe #
  isplitr
  · ipureintro; rw [h.2]; rfl
  ihave Hbs' := repList_mono (fun p _ x => drBatchS p x) repDRBatch .discard .discard
    (fun _ _ => .rfl) _ _ $$ Hbs
  iexact Hbs'

theorem pbDecideResponseT_send_wire (l : Loc) (bs : List Batch) :
    (pbDecideResponseT (GF := GF)).send l bs ⊢ ⌜(encDResp bs).length < 2 ^ 32⌝ :=
  dRespSend_wire l bs

theorem pbDecideResponseT_recv_view (l : Loc) (bs : List Batch) :
    (pbDecideResponseT (GF := GF)).recv l bs ⊢ repDRespF l .discard bs := by
  show repDResp l .discard bs ⊢ _
  unfold repDResp repDRespF
  iintro ⟨%x, %ps, Hx, %Hu, Hps, Hl⟩
  ihave Hf := ptDResp_fields _ _ $$ Hx
  ihave Hl := repList_mono repDRBatch repDRBatchF .discard .discard
    (fun p b => drBatchS_view p b) _ _ $$ Hl
  iexists x, ps; iframe Hf Hps Hl; ipureintro; exact Hu

/-! ### `Empty` (`InformDecision`'s reply) -/

theorem pbEmptyT_wireLen (u : Unit) :
    (pbEmptyT (GF := GF)).wireLen u = encEmpty.length := rfl

theorem pbEmptyT_send_intro (l : Loc) (v : raxos.replica.src.Empty)
    (h : pbLit v.state' v.unknownFields') :
    isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗ l ↦ v ⊢
      |={⊤}=> (pbEmptyT (GF := GF)).send l () := by
  iintro ⟨#Hpkg, Hv⟩
  imod ptEmpty_share ⊤ l v (by rw [h.1]; exact stateOk_zero _) $$ Hv with #Hv
  imodintro
  simp only [pbEmptyT]
  unfold emptySend repEmpty
  isplitr
  · iexact Hpkg
  iexists v
  iframe #
  ipureintro; rw [h.2]; rfl

end laws

end Perennial.raxos.msg

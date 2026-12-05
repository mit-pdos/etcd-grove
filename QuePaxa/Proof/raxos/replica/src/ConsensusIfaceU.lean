/-
**The interface laws of QuePaxa's six grpc message models, for the models restated over protobuf's
instances** (#81 step S-B): every law of `ConsensusIface.lean`, with the same statement but for
`pb*T` ↦ `pb*TU` (the `*Codec.lean` files) and the sub-message sender predicates' new bodies (`*SU`: the
instance's frozen sub-message `qp*RoC` at a content holding the value, no unknown fields at any level). At
the switch these replace `ConsensusIface.lean`'s bodies and proofs; the consumers, which use only the laws,
do not change.

The producer laws are the instances' intro laws (`*OwnC_intro`, the unknown fields `nil`: `ownSlice_nil`)
with #37's freeze laws (`PbOwnFreeze*.lean`); the reader laws are the codec files' `*_fields` and
`rrOwnU_copy`.
-/
module

public import QuePaxa.Proof.raxos.replica.src.ConsensusIfaceBase
public import QuePaxa.Proof.raxos.replica.src.ProposerMessageCodec
public import QuePaxa.Proof.raxos.replica.src.DecideRequestCodec
public import QuePaxa.Proof.raxos.replica.src.DecisionsCodec
public import QuePaxa.Proof.raxos.replica.src.RecorderResponseCodec
public import QuePaxa.Proof.raxos.replica.src.DecideResponseCodec
public import QuePaxa.Proof.raxos.replica.src.EmptyCodec
public import QuePaxa.Proof.raxos.replica.src.PbOwnFreeze
public import QuePaxa.Proof.raxos.replica.src.PbOwnFreezeSub

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial.raxos.msg

open Iris Iris.BI Iris.ProofMode Perennial.EtcdGrove Perennial.EtcdGrove.QpxPb
open Perennial.raxos.pure (Batch)
open raxos.replica.src

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- An optional existentially packed sub-message, unpacked. -/
theorem optS_ex {A C : Type} (R : Loc → C → IProp GF) (f : C → A) (P : C → Prop) (l : Loc)
    (o : Option A) :
    optS (fun p x => iprop(∃ k, R p k ∗ ⌜f k = x ∧ P k⌝)) l o ⊢
      ∃ ok : Option C, ⌜ok.map f = o ∧ ∀ k, ok = some k → P k⌝ ∗
        (match ok with
         | none => iprop(⌜l = null⌝)
         | some k => R l k) := by
  cases o with
  | none =>
    unfold optS
    iintro H
    iexists none
    isplitr
    · ipureintro; exact ⟨rfl, fun _ h => by cases h⟩
    · iexact H
  | some a =>
    unfold optS
    iintro ⟨%k, H, %Hk⟩
    iexists (some k)
    isplitr
    · ipureintro; exact ⟨by simp [Hk.1], fun k' h => by cases h; exact Hk.2⟩
    · iexact H

/-- The unknown fields of a literal: `nil`, no bytes. -/
theorem lit_uf (uf : GoSlice) (h : uf = slice.nil) : ⊢ (uf ↦*□ ([] : List w8) : IProp GF) := by
  subst h; exact ownSlice_nil _

/-! ## The sub-messages' sender predicates (new bodies) -/

def pmSingleSU (l : Loc) (s : GoString) : IProp GF :=
  iprop(∃ k : QpPmSingleC, qpPmSingleRoC l k ∗ ⌜k.name = s ∧ k.uf = []⌝)
def pmBatchSU (l : Loc) (b : Batch) : IProp GF :=
  iprop(∃ k : QpPmBatchC, qpPmBatchRoC l k ∗ ⌜qpPmBatchToM k = b ∧ qpPmBatchNoUf k⌝)
def pmSlotSU (l : Loc) (d : DSlot) : IProp GF :=
  iprop(∃ k : QpPmSlotC, qpPmSlotRoC l k ∗ ⌜qpPmSlotToM k = d ∧ k.uf = []⌝)
def pmPropSU (l : Loc) (p : Prop') : IProp GF :=
  iprop(∃ k : QpPmPropC, qpPmPropRoC l k ∗ ⌜qpPmPropToM k = p ∧ qpPmPropNoUf k⌝)
def rrPropSU (l : Loc) (p : RRProp) : IProp GF :=
  iprop(∃ k : QpRrPropC, qpRrPropRoC l k ∗ ⌜qpRrPropToM k = p ∧ k.uf = []⌝)
def drSingleSU (l : Loc) (s : GoString) : IProp GF :=
  iprop(∃ k : QpDrSingleC, qpDrSingleRoC l k ∗ ⌜k.name = s ∧ k.uf = []⌝)
def drBatchSU (l : Loc) (b : Batch) : IProp GF :=
  iprop(∃ k : QpDrBatchC, qpDrBatchRoC l k ∗ ⌜qpDrBatchToM k = b ∧ qpDrBatchNoUf k⌝)
def decSlotSU (l : Loc) (d : DSlot) : IProp GF :=
  iprop(∃ k : QpDecSlotC, qpDecSlotRoC l k ∗ ⌜qpDecSlotToM k = d ∧ k.uf = []⌝)

instance pmSingleSU_persistent (l : Loc) (s : GoString) : Persistent (pmSingleSU (GF := GF) l s) := by
  unfold pmSingleSU; infer_instance
instance pmBatchSU_persistent (l : Loc) (b : Batch) : Persistent (pmBatchSU (GF := GF) l b) := by
  unfold pmBatchSU; infer_instance
instance pmSlotSU_persistent (l : Loc) (d : DSlot) : Persistent (pmSlotSU (GF := GF) l d) := by
  unfold pmSlotSU; infer_instance
instance pmPropSU_persistent (l : Loc) (p : Prop') : Persistent (pmPropSU (GF := GF) l p) := by
  unfold pmPropSU; infer_instance
instance rrPropSU_persistent (l : Loc) (p : RRProp) : Persistent (rrPropSU (GF := GF) l p) := by
  unfold rrPropSU; infer_instance
instance drSingleSU_persistent (l : Loc) (s : GoString) : Persistent (drSingleSU (GF := GF) l s) := by
  unfold drSingleSU; infer_instance
instance drBatchSU_persistent (l : Loc) (b : Batch) : Persistent (drBatchSU (GF := GF) l b) := by
  unfold drBatchSU; infer_instance
instance decSlotSU_persistent (l : Loc) (d : DSlot) : Persistent (decSlotSU (GF := GF) l d) := by
  unfold decSlotSU; infer_instance

/-! ### Producer laws -/

theorem pmSingleSU_intro (l : Loc) (v : ProposerMessage_ClientBatch_SingleMessage)
    (h : pbLit v.state' v.unknownFields') :
    l ↦ v ⊢ |={⊤}=> pmSingleSU (GF := GF) l v.Message' := by
  iintro Hv
  ihave Hu := lit_uf (GF := GF) _ h.2
  ihave Ho := qpPmSingleOwnC_intro l v .discard [] (ufWire_nil _) $$ [$Hv $Hu]
  have hf : qpPmSingleOwnC (GF := GF) l ⟨v.Message', []⟩ ⊢ |={⊤}=> qpPmSingleRoC l ⟨v.Message', []⟩ :=
    qpPmSingleOwnC_freeze l _ ⊤
  imod hf $$ Ho with Hr
  imodintro
  unfold pmSingleSU
  iexists _
  iframe Hr
  ipureintro; exact ⟨rfl, rfl⟩

theorem drSingleSU_intro (l : Loc) (v : DecideResponse_ClientBatch_SingleMessage)
    (h : pbLit v.state' v.unknownFields') :
    l ↦ v ⊢ |={⊤}=> drSingleSU (GF := GF) l v.Message' := by
  iintro Hv
  ihave Hu := lit_uf (GF := GF) _ h.2
  ihave Ho := qpDrSingleOwnC_intro l v .discard [] (ufWire_nil _) $$ [$Hv $Hu]
  have hf : qpDrSingleOwnC (GF := GF) l ⟨v.Message', []⟩ ⊢ |={⊤}=> qpDrSingleRoC l ⟨v.Message', []⟩ :=
    qpDrSingleOwnC_freeze l _ ⊤
  imod hf $$ Ho with Hr
  imodintro
  unfold drSingleSU
  iexists _
  iframe Hr
  ipureintro; exact ⟨rfl, rfl⟩

theorem pmBatchSU_intro (l : Loc) (v : ProposerMessage_ClientBatch) (ps : List Loc) (ss : List GoString)
    (h : pbLit v.state' v.unknownFields') :
    l ↦ v ∗ v.Messages' ↦*□ ps ∗ repListS pmSingleSU ps ss ⊢
      |={⊤}=> pmBatchSU (GF := GF) l ⟨v.Id', sint.Z v.Sender', ss⟩ := by
  iintro ⟨Hv, #Hps, #Hss⟩
  ihave ⟨%ks, %Hks, Hks⟩ := (show repListS (pmSingleSU (GF := GF)) ps ss ⊢ _ from
    repList_ex qpPmSingleRoC (·.name) (·.uf = []) ps ss) $$ Hss
  ihave Hu := lit_uf (GF := GF) _ h.2
  ihave Ho := qpPmBatchOwnC_intro l v ps ks .discard .discard [] (ufWire_nil _) $$ [$Hv $Hps $Hks $Hu]
  have hf : qpPmBatchOwnC (GF := GF) l ⟨v.Sender', ks, v.Id', []⟩ ⊢
      |={⊤}=> qpPmBatchRoC l ⟨v.Sender', ks, v.Id', []⟩ := qpPmBatchOwnC_freeze l _ ⊤
  imod hf $$ Ho with Hr
  imodintro
  unfold pmBatchSU
  iexists _
  iframe Hr
  ipureintro
  exact ⟨by simp only [qpPmBatchToM, Hks.1], rfl, Hks.2⟩

theorem drBatchSU_intro (l : Loc) (v : DecideResponse_ClientBatch) (ps : List Loc) (ss : List GoString)
    (h : pbLit v.state' v.unknownFields') :
    l ↦ v ∗ v.Messages' ↦*□ ps ∗ repListS drSingleSU ps ss ⊢
      |={⊤}=> drBatchSU (GF := GF) l ⟨v.Id', sint.Z v.Sender', ss⟩ := by
  iintro ⟨Hv, #Hps, #Hss⟩
  ihave ⟨%ks, %Hks, Hks⟩ := (show repListS (drSingleSU (GF := GF)) ps ss ⊢ _ from
    repList_ex qpDrSingleRoC (·.name) (·.uf = []) ps ss) $$ Hss
  ihave Hu := lit_uf (GF := GF) _ h.2
  ihave Ho := qpDrBatchOwnC_intro l v ps ks .discard .discard [] (ufWire_nil _) $$ [$Hv $Hps $Hks $Hu]
  have hf : qpDrBatchOwnC (GF := GF) l ⟨v.Sender', ks, v.Id', []⟩ ⊢
      |={⊤}=> qpDrBatchRoC l ⟨v.Sender', ks, v.Id', []⟩ := qpDrBatchOwnC_freeze l _ ⊤
  imod hf $$ Ho with Hr
  imodintro
  unfold drBatchSU
  iexists _
  iframe Hr
  ipureintro
  exact ⟨by simp only [qpDrBatchToM, Hks.1], rfl, Hks.2⟩

theorem pmSlotSU_intro (l : Loc) (v : ProposerMessage_DecidedSlot) (ids : List GoString)
    (h : pbLit v.state' v.unknownFields') :
    l ↦ v ∗ v.Ids' ↦*□ ids ⊢ |={⊤}=> pmSlotSU (GF := GF) l ⟨sint.Z v.Index', ids, sint.Z v.Proposer'⟩ := by
  iintro ⟨Hv, #Hids⟩
  ihave Hu := lit_uf (GF := GF) _ h.2
  ihave Ho := qpPmSlotOwnC_intro l v .discard .discard ids [] (ufWire_nil _) $$ [$Hv $Hids $Hu]
  have hf : qpPmSlotOwnC (GF := GF) l ⟨v.Index', ids, v.Proposer', []⟩ ⊢
      |={⊤}=> qpPmSlotRoC l ⟨v.Index', ids, v.Proposer', []⟩ := qpPmSlotOwnC_freeze l _ ⊤
  imod hf $$ Ho with Hr
  imodintro
  unfold pmSlotSU
  iexists _
  iframe Hr
  ipureintro; exact ⟨rfl, rfl⟩

theorem decSlotSU_intro (l : Loc) (v : Decisions_DecidedSlot) (ids : List GoString)
    (h : pbLit v.state' v.unknownFields') :
    l ↦ v ∗ v.Ids' ↦*□ ids ⊢ |={⊤}=> decSlotSU (GF := GF) l ⟨sint.Z v.Index', ids, sint.Z v.Proposer'⟩ := by
  iintro ⟨Hv, #Hids⟩
  ihave Hu := lit_uf (GF := GF) _ h.2
  ihave Ho := qpDecSlotOwnC_intro l v .discard .discard ids [] (ufWire_nil _) $$ [$Hv $Hids $Hu]
  have hf : qpDecSlotOwnC (GF := GF) l ⟨v.Index', ids, v.Proposer', []⟩ ⊢
      |={⊤}=> qpDecSlotRoC l ⟨v.Index', ids, v.Proposer', []⟩ := qpDecSlotOwnC_freeze l _ ⊤
  imod hf $$ Ho with Hr
  imodintro
  unfold decSlotSU
  iexists _
  iframe Hr
  ipureintro; exact ⟨rfl, rfl⟩

theorem rrPropSU_intro (l : Loc) (v : RecorderResponse_Proposal) (ids : List GoString)
    (h : pbLit v.state' v.unknownFields') :
    l ↦ v ∗ v.Ids' ↦*□ ids ⊢
      |={⊤}=> rrPropSU (GF := GF) l ⟨sint.Z v.Priority', sint.Z v.ProposerId', sint.Z v.ThreadId', ids⟩ := by
  iintro ⟨Hv, #Hids⟩
  ihave Hu := lit_uf (GF := GF) _ h.2
  ihave Ho := qpRrPropOwnC_intro l v .discard .discard ids [] (ufWire_nil _) $$ [$Hv $Hids $Hu]
  have hf : qpRrPropOwnC (GF := GF) l ⟨v.Priority', v.ProposerId', v.ThreadId', ids, []⟩ ⊢
      |={⊤}=> qpRrPropRoC l ⟨v.Priority', v.ProposerId', v.ThreadId', ids, []⟩ :=
    qpRrPropOwnC_freeze l _ ⊤
  imod hf $$ Ho with Hr
  imodintro
  unfold rrPropSU
  iexists _
  iframe Hr
  ipureintro; exact ⟨rfl, rfl⟩

theorem pmPropSU_intro (l : Loc) (v : ProposerMessage_Proposal) (ids : List GoString) (ps : List Loc)
    (bs : List Batch) (h : pbLit v.state' v.unknownFields') :
    l ↦ v ∗ v.Ids' ↦*□ ids ∗ v.ClientBatches' ↦*□ ps ∗ repListS pmBatchSU ps bs ⊢
      |={⊤}=> pmPropSU (GF := GF) l
        ⟨sint.Z v.Priority', sint.Z v.ProposerId', sint.Z v.ThreadId', ids, bs⟩ := by
  iintro ⟨Hv, #Hids, #Hps, #Hbs⟩
  ihave ⟨%ks, %Hks, Hks⟩ := (show repListS (pmBatchSU (GF := GF)) ps bs ⊢ _ from
    repList_ex qpPmBatchRoC qpPmBatchToM qpPmBatchNoUf ps bs) $$ Hbs
  ihave Hu := lit_uf (GF := GF) _ h.2
  ihave Ho := qpPmPropOwnC_intro l v ids ps ks .discard .discard .discard [] (ufWire_nil _)
    $$ [$Hv $Hids $Hps $Hks $Hu]
  have hf : qpPmPropOwnC (GF := GF) l ⟨v.Priority', v.ProposerId', v.ThreadId', ids, ks, []⟩ ⊢
      |={⊤}=> qpPmPropRoC l ⟨v.Priority', v.ProposerId', v.ThreadId', ids, ks, []⟩ :=
    qpPmPropOwnC_freeze l _ ⊤
  imod hf $$ Ho with Hr
  imodintro
  unfold pmPropSU
  iexists _
  iframe Hr
  ipureintro
  exact ⟨by simp only [qpPmPropToM, Hks.1], rfl, Hks.2⟩

/-! ### Views -/

theorem pmSingleSU_view (l : Loc) (s : GoString) :
    pmSingleSU (GF := GF) l s ⊢ repPMSingleF l .discard s := by
  unfold pmSingleSU
  iintro ⟨%k, Hk, %Hk⟩
  obtain ⟨rfl, hu⟩ := Hk
  iapply qpPmSingleRoC_F l k hu; iexact Hk

theorem drSingleSU_view (l : Loc) (s : GoString) :
    drSingleSU (GF := GF) l s ⊢ repDRSingleF l .discard s := by
  unfold drSingleSU
  iintro ⟨%k, Hk, %Hk⟩
  obtain ⟨rfl, hu⟩ := Hk
  iapply qpDrSingleRoC_F l k hu; iexact Hk

theorem pmSlotSU_view (l : Loc) (d : DSlot) :
    pmSlotSU (GF := GF) l d ⊢ repPMSlotF l .discard d := by
  unfold pmSlotSU
  iintro ⟨%k, Hk, %Hk⟩
  obtain ⟨rfl, hu⟩ := Hk
  iapply qpPmSlotRoC_F l k hu; iexact Hk

theorem decSlotSU_view (l : Loc) (d : DSlot) :
    decSlotSU (GF := GF) l d ⊢ repDecSlotF l .discard d := by
  unfold decSlotSU
  iintro ⟨%k, Hk, %Hk⟩
  obtain ⟨rfl, hu⟩ := Hk
  iapply qpDecSlotRoC_F l k hu; iexact Hk

theorem rrPropSU_view (l : Loc) (p : RRProp) :
    rrPropSU (GF := GF) l p ⊢ repRRPropF l .discard p := by
  unfold rrPropSU
  iintro ⟨%k, Hk, %Hk⟩
  obtain ⟨rfl, hu⟩ := Hk
  iapply (show qpRrPropRoC (GF := GF) l k ⊢ repRRPropF l .discard (qpRrPropToM k) from
    optQpRrProp_fields l (some k) (fun k' h => by cases h; exact hu))
  iexact Hk

theorem pmBatchSU_view (l : Loc) (b : Batch) :
    pmBatchSU (GF := GF) l b ⊢ repPMBatchF l .discard b := by
  unfold pmBatchSU
  iintro ⟨%k, Hk, %Hk⟩
  obtain ⟨rfl, hu⟩ := Hk
  iapply qpPmBatchRoC_F l k hu; iexact Hk

theorem drBatchSU_view (l : Loc) (b : Batch) :
    drBatchSU (GF := GF) l b ⊢ repDRBatchF l .discard b := by
  unfold drBatchSU
  iintro ⟨%k, Hk, %Hk⟩
  obtain ⟨rfl, hu⟩ := Hk
  iapply qpDrBatchRoC_F l k hu; iexact Hk

theorem pmPropSU_view (l : Loc) (p : Prop') :
    pmPropSU (GF := GF) l p ⊢ repPropF l .discard p := by
  unfold pmPropSU
  iintro ⟨%k, Hk, %Hk⟩
  obtain ⟨rfl, hu⟩ := Hk
  iapply qpPmPropRoC_F l k hu; iexact Hk

end defs

/-! ## The models' laws -/

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-! ### Every `send` is persistent (a sender's message is frozen) -/

instance pbProposerMessageTU_send_persistent (l : Loc) (m : PM) :
    Persistent ((pbProposerMessageTU (GF := GF)).send l m) := by
  rw [pbProposerMessageTU_send]; infer_instance
instance pbDecideRequestTU_send_persistent (l : Loc) (ids : List GoString) :
    Persistent ((pbDecideRequestTU (GF := GF)).send l ids) := by
  rw [pbDecideRequestTU_send]; infer_instance
instance pbDecisionsTU_send_persistent (l : Loc) (ds : List DSlot) :
    Persistent ((pbDecisionsTU (GF := GF)).send l ds) := by
  rw [pbDecisionsTU_send]; infer_instance
instance pbRecorderResponseTU_send_persistent (l : Loc) (r : RR) :
    Persistent ((pbRecorderResponseTU (GF := GF)).send l r) := by
  rw [pbRecorderResponseTU_send]; unfold rrSendU; rw [pbQpRrC_roC]; infer_instance
instance pbDecideResponseTU_send_persistent (l : Loc) (bs : List Batch) :
    Persistent ((pbDecideResponseTU (GF := GF)).send l bs) := by
  rw [pbDecideResponseTU_send]; unfold dRespSendU; rw [pbQpDecRespC_roC]; infer_instance
instance pbEmptyTU_send_persistent (l : Loc) (u : Unit) :
    Persistent ((pbEmptyTU (GF := GF)).send l u) := by
  rw [pbEmptyTU_send]; infer_instance

/-! ### `ProposerMessage` -/

theorem pbProposerMessageTU_wireLen (m : PM) :
    (pbProposerMessageTU (GF := GF)).wireLen m = (encPM m).length := rfl

theorem pbProposerMessageTU_send_intro (l : Loc) (v : ProposerMessage) (op : Option Prop')
    (sps : List Loc) (ds : List DSlot) (h : pbLit v.state' v.unknownFields') :
    isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗ l ↦ v ∗ optS pmPropSU v.P' op ∗
      v.DecidedSlots' ↦*□ sps ∗ repListS pmSlotSU sps ds ⊢
      |={⊤}=> (pbProposerMessageTU (GF := GF)).send l
        ⟨sint.Z v.Sender', sint.Z v.Index', op, sint.Z v.S', ds⟩ := by
  iintro ⟨-, Hv, #Hp, #Hsps, #Hds⟩
  ihave ⟨%ok, %Hok, Hok⟩ := (show optS (pmPropSU (GF := GF)) v.P' op ⊢ _ from
    optS_ex qpPmPropRoC qpPmPropToM qpPmPropNoUf v.P' op) $$ Hp
  ihave ⟨%ks, %Hks, Hks⟩ := (show repListS (pmSlotSU (GF := GF)) sps ds ⊢ _ from
    repList_ex qpPmSlotRoC qpPmSlotToM (·.uf = []) sps ds) $$ Hds
  ihave Hu := lit_uf (GF := GF) _ h.2
  ihave Hok' : optQpPmProp (GF := GF) v.P' ok $$ [Hok]
  · cases ok <;> (unfold optQpPmProp; iexact Hok)
  rw [pbProposerMessageTU_send, ← Hok.1, ← Hks.1]
  rw [show (⟨sint.Z v.Sender', sint.Z v.Index', ok.map qpPmPropToM, sint.Z v.S', ks.map qpPmSlotToM⟩ : PM) =
    qpPmToM ⟨v.Sender', v.Index', ok, v.S', ks, []⟩ from rfl]
  iapply (pmMsgU_of_lit (fun l c => qpPmOwnC_freeze l c ⊤) l v ok sps ks .discard .discard Hok.2 Hks.2)
  iframe
  try iframe #

theorem pbProposerMessageTU_recv_view (l : Loc) (m : PM) :
    (pbProposerMessageTU (GF := GF)).recv l m ⊢ repPMF l .discard m := by
  unfold repPMF
  exact pmMsgU_fields l m

/-! ### `DecideRequest` -/

theorem pbDecideRequestTU_wireLen (ids : List GoString) :
    (pbDecideRequestTU (GF := GF)).wireLen ids = (encDReq ids).length := rfl

theorem pbDecideRequestTU_send_intro (l : Loc) (v : DecideRequest) (ids : List GoString)
    (h : pbLit v.state' v.unknownFields') :
    isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗ l ↦ v ∗ v.Ids' ↦*□ ids ⊢
      |={⊤}=> (pbDecideRequestTU (GF := GF)).send l ids := by
  iintro ⟨-, Hv, #Hids⟩
  ihave Hu := lit_uf (GF := GF) _ h.2
  rw [pbDecideRequestTU_send]
  iapply (dReqMsgU_of_lit (fun l c => qpDecReqOwnC_freeze l c ⊤) l v .discard .discard ids)
  iframe
  try iframe #

theorem pbDecideRequestTU_recv_view (l : Loc) (ids : List GoString) :
    (pbDecideRequestTU (GF := GF)).recv l ids ⊢ repDReqF l .discard ids := by
  unfold repDReqF
  exact dReqMsgU_fields l ids

/-! ### `Decisions` -/

theorem pbDecisionsTU_wireLen (ds : List DSlot) :
    (pbDecisionsTU (GF := GF)).wireLen ds = (encDecs ds).length := rfl

theorem pbDecisionsTU_send_intro (l : Loc) (v : Decisions) (ps : List Loc) (ds : List DSlot)
    (h : pbLit v.state' v.unknownFields') :
    isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗ l ↦ v ∗ v.DecidedSlots' ↦*□ ps ∗
      repListS decSlotSU ps ds ⊢ |={⊤}=> (pbDecisionsTU (GF := GF)).send l ds := by
  iintro ⟨-, Hv, #Hps, #Hds⟩
  ihave ⟨%ks, %Hks, Hks⟩ := (show repListS (decSlotSU (GF := GF)) ps ds ⊢ _ from
    repList_ex qpDecSlotRoC qpDecSlotToM (·.uf = []) ps ds) $$ Hds
  ihave Hu := lit_uf (GF := GF) _ h.2
  rw [pbDecisionsTU_send, ← Hks.1]
  iapply (decsMsgU_of_lit (fun l c => qpDecsOwnC_freeze l c ⊤) l v ps ks .discard .discard Hks.2)
  iframe
  try iframe #

theorem pbDecisionsTU_recv_view (l : Loc) (ds : List DSlot) :
    (pbDecisionsTU (GF := GF)).recv l ds ⊢ repDecsF l .discard ds := by
  unfold repDecsF
  exact decsMsgU_fields l ds

/-! ### `RecorderResponse` -/

theorem pbRecorderResponseTU_wireLen (r : RR) :
    (pbRecorderResponseTU (GF := GF)).wireLen r = (encRR r).length := rfl

theorem pbRecorderResponseTU_send_intro (l : Loc) (v : RecorderResponse) (f m : Option RRProp)
    (h : pbLit v.state' v.unknownFields')
    (hb : (encRR ⟨sint.Z v.S', f, m, v.ClientBatchesNotFound'⟩).length < 2 ^ 32) :
    isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗ l ↦ v ∗ optS rrPropSU v.F' f ∗
      optS rrPropSU v.M' m ⊢
      |={⊤}=> (pbRecorderResponseTU (GF := GF)).send l ⟨sint.Z v.S', f, m, v.ClientBatchesNotFound'⟩ := by
  iintro ⟨-, Hv, #HF, #HM⟩
  ihave ⟨%ok, %Hok, Hok⟩ := (show optS (rrPropSU (GF := GF)) v.F' f ⊢ _ from
    optS_ex qpRrPropRoC qpRrPropToM (·.uf = []) v.F' f) $$ HF
  ihave ⟨%om, %Hom, Hom⟩ := (show optS (rrPropSU (GF := GF)) v.M' m ⊢ _ from
    optS_ex qpRrPropRoC qpRrPropToM (·.uf = []) v.M' m) $$ HM
  ihave Hu := lit_uf (GF := GF) _ h.2
  ihave Hok' : optQpRrProp (GF := GF) v.F' ok $$ [Hok]
  · cases ok <;> (unfold optQpRrProp; iexact Hok)
  ihave Hom' : optQpRrProp (GF := GF) v.M' om $$ [Hom]
  · cases om <;> (unfold optQpRrProp; iexact Hom)
  rw [pbRecorderResponseTU_send]
  rw [← Hok.1, ← Hom.1] at hb ⊢
  rw [show (⟨sint.Z v.S', ok.map qpRrPropToM, om.map qpRrPropToM, v.ClientBatchesNotFound'⟩ : RR) =
    qpRrToM ⟨v.S', ok, om, v.ClientBatchesNotFound', []⟩ from rfl] at hb ⊢
  iapply (rrSendU_of_lit l v ok om .discard Hok.2 Hom.2 hb)
  iframe
  try iframe #

theorem pbRecorderResponseTU_send_wire (l : Loc) (r : RR) :
    (pbRecorderResponseTU (GF := GF)).send l r ⊢ ⌜(encRR r).length < 2 ^ 32⌝ := by
  rw [pbRecorderResponseTU_send]
  unfold rrSendU
  iintro ⟨%c, -, %Hc⟩
  ipureintro; exact Hc.2.2

theorem pbRecorderResponseTU_recv_view (l : Loc) (r : RR) :
    (pbRecorderResponseTU (GF := GF)).recv l r ∗ (pbRecorderResponseTU (GF := GF)).recvOwn l r ⊢
      |==> rrCopyF l r := by
  iintro ⟨-, Ho⟩
  ihave Ho' := (show (pbRecorderResponseTU (GF := GF)).recvOwn l r ⊢ rrOwnU l r from .rfl) $$ Ho
  unfold rrCopyF
  iapply rrOwnU_copy
  iexact Ho'

/-! ### `DecideResponse` -/

theorem pbDecideResponseTU_wireLen (bs : List Batch) :
    (pbDecideResponseTU (GF := GF)).wireLen bs = (encDResp bs).length := rfl

theorem pbDecideResponseTU_send_intro (l : Loc) (v : DecideResponse) (ps : List Loc) (bs : List Batch)
    (h : pbLit v.state' v.unknownFields') (hb : (encDResp bs).length < 2 ^ 32) :
    isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗ l ↦ v ∗ v.ClientBatches' ↦*□ ps ∗
      repListS drBatchSU ps bs ⊢ |={⊤}=> (pbDecideResponseTU (GF := GF)).send l bs := by
  iintro ⟨-, Hv, #Hps, #Hbs⟩
  ihave ⟨%ks, %Hks, Hks⟩ := (show repListS (drBatchSU (GF := GF)) ps bs ⊢ _ from
    repList_ex qpDrBatchRoC qpDrBatchToM qpDrBatchNoUf ps bs) $$ Hbs
  ihave Hu := lit_uf (GF := GF) _ h.2
  rw [pbDecideResponseTU_send, ← Hks.1]
  rw [← Hks.1] at hb
  iapply (dRespSendU_of_lit l v ps ks .discard .discard Hks.2 hb)
  iframe
  try iframe #

theorem pbDecideResponseTU_send_wire (l : Loc) (bs : List Batch) :
    (pbDecideResponseTU (GF := GF)).send l bs ⊢ ⌜(encDResp bs).length < 2 ^ 32⌝ := by
  rw [pbDecideResponseTU_send]
  unfold dRespSendU
  iintro ⟨%c, -, %Hc⟩
  ipureintro; exact Hc.2.2

theorem pbDecideResponseTU_recv_view (l : Loc) (bs : List Batch) :
    (pbDecideResponseTU (GF := GF)).recv l bs ⊢ repDRespF l .discard bs := by
  unfold repDRespF
  exact dRespRecvU_fields l bs

/-! ### `Empty` -/

theorem pbEmptyTU_wireLen (u : Unit) :
    (pbEmptyTU (GF := GF)).wireLen u = encEmpty.length := rfl

theorem pbEmptyTU_send_intro (l : Loc) (v : raxos.replica.src.Empty)
    (h : pbLit v.state' v.unknownFields') :
    isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗ l ↦ v ⊢
      |={⊤}=> (pbEmptyTU (GF := GF)).send l () := by
  iintro ⟨-, Hv⟩
  ihave Hu := lit_uf (GF := GF) _ h.2
  rw [pbEmptyTU_send]
  iapply (emptyMsgU_of_lit l v .discard)
  iframe
  try iframe #

end laws

end Perennial.raxos.msg

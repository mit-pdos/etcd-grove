/-
**The interface of QuePaxa's six grpc message models** (#81 step S-B): what the replica and the proposer use of
`pbProposerMessageT`, `pbDecideRequestT`, `pbDecisionsT`, `pbRecorderResponseT`, `pbDecideResponseT` and `pbEmptyT`
(`*Codec.lean`), so that no consumer unfolds a model's `send`/`recv`/`recvOwn`.

- **Producer laws** (`pb*T_send_intro`): a Go composite literal (`pbLit`: `state` and unknown fields zero), its
  sub-messages in their sender form, is the model's `send`. A `ProposerMessage` and a `DecideResponse` are sent
  well formed (`pmOk`, `batchOk`: their strings valid UTF-8, so that they marshal).
- **Reader laws** (`pb*T_recv_view`): the model's `recv` (and `recvOwn`) gives the consumer's view, the message's
  program fields (`rep*F`, `rrCopyF`: `ConsensusCodecRep.lean`).
- **Sub-message sender predicates** (`pmSingleS`, `pmBatchS`, `pmSlotS`, `pmPropS`, `rrPropS`, `drSingleS`,
  `drBatchS`, `decSlotS`: the instance's frozen sub-message `qp*RoC` at a content holding the value, no unknown
  fields at any level), each with its producer law (`*_intro`) and view (`*_view`).

The producer laws are the instances' intro laws (`*OwnC_intro`, the unknown fields `nil`: `ownSlice_nil`) with
their freeze laws (`PbOwnFreeze*.lean`); the reader laws are the codec files' `*_fields` and `rrOwnU_copy`.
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

/-! ## The sub-messages' sender predicates -/

def pmSingleS (l : Loc) (s : GoString) : IProp GF :=
  iprop(∃ k : QpPmSingleC, qpPmSingleRoC l k ∗ ⌜k.name = s ∧ k.uf = []⌝)
def pmBatchS (l : Loc) (b : Batch) : IProp GF :=
  iprop(∃ k : QpPmBatchC, qpPmBatchRoC l k ∗ ⌜qpPmBatchToM k = b ∧ qpPmBatchNoUf k⌝)
def pmSlotS (l : Loc) (d : DSlot) : IProp GF :=
  iprop(∃ k : QpPmSlotC, qpPmSlotRoC l k ∗ ⌜qpPmSlotToM k = d ∧ k.uf = []⌝)
def pmPropS (l : Loc) (p : Prop') : IProp GF :=
  iprop(∃ k : QpPmPropC, qpPmPropRoC l k ∗ ⌜qpPmPropToM k = p ∧ qpPmPropNoUf k⌝)
def rrPropS (l : Loc) (p : RRProp) : IProp GF :=
  iprop(∃ k : QpRrPropC, qpRrPropRoC l k ∗ ⌜qpRrPropToM k = p ∧ k.uf = []⌝)
def drSingleS (l : Loc) (s : GoString) : IProp GF :=
  iprop(∃ k : QpDrSingleC, qpDrSingleRoC l k ∗ ⌜k.name = s ∧ k.uf = []⌝)
def drBatchS (l : Loc) (b : Batch) : IProp GF :=
  iprop(∃ k : QpDrBatchC, qpDrBatchRoC l k ∗ ⌜qpDrBatchToM k = b ∧ qpDrBatchNoUf k⌝)
def decSlotS (l : Loc) (d : DSlot) : IProp GF :=
  iprop(∃ k : QpDecSlotC, qpDecSlotRoC l k ∗ ⌜qpDecSlotToM k = d ∧ k.uf = []⌝)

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
  ihave Hu := lit_uf (GF := GF) _ h.2
  ihave Ho := qpPmSingleOwnC_intro l v .discard [] (ufWire_nil _) $$ [$Hv $Hu]
  have hf : qpPmSingleOwnC (GF := GF) l ⟨v.Message', []⟩ ⊢ |={⊤}=> qpPmSingleRoC l ⟨v.Message', []⟩ :=
    qpPmSingleOwnC_freeze l _ ⊤
  imod hf $$ Ho with Hr
  imodintro
  unfold pmSingleS
  iexists _
  iframe Hr
  ipureintro; exact ⟨rfl, rfl⟩

theorem drSingleS_intro (l : Loc) (v : DecideResponse_ClientBatch_SingleMessage)
    (h : pbLit v.state' v.unknownFields') :
    l ↦ v ⊢ |={⊤}=> drSingleS (GF := GF) l v.Message' := by
  iintro Hv
  ihave Hu := lit_uf (GF := GF) _ h.2
  ihave Ho := qpDrSingleOwnC_intro l v .discard [] (ufWire_nil _) $$ [$Hv $Hu]
  have hf : qpDrSingleOwnC (GF := GF) l ⟨v.Message', []⟩ ⊢ |={⊤}=> qpDrSingleRoC l ⟨v.Message', []⟩ :=
    qpDrSingleOwnC_freeze l _ ⊤
  imod hf $$ Ho with Hr
  imodintro
  unfold drSingleS
  iexists _
  iframe Hr
  ipureintro; exact ⟨rfl, rfl⟩

theorem pmBatchS_intro (l : Loc) (v : ProposerMessage_ClientBatch) (ps : List Loc) (ss : List GoString)
    (h : pbLit v.state' v.unknownFields') :
    l ↦ v ∗ v.Messages' ↦*□ ps ∗ repListS pmSingleS ps ss ⊢
      |={⊤}=> pmBatchS (GF := GF) l ⟨v.Id', sint.Z v.Sender', ss⟩ := by
  iintro ⟨Hv, #Hps, #Hss⟩
  ihave ⟨%ks, %Hks, Hks⟩ := (show repListS (pmSingleS (GF := GF)) ps ss ⊢ _ from
    repList_ex qpPmSingleRoC (·.name) (·.uf = []) ps ss) $$ Hss
  ihave Hu := lit_uf (GF := GF) _ h.2
  ihave Ho := qpPmBatchOwnC_intro l v ps ks .discard .discard [] (ufWire_nil _) $$ [$Hv $Hps $Hks $Hu]
  have hf : qpPmBatchOwnC (GF := GF) l ⟨v.Sender', ks, v.Id', []⟩ ⊢
      |={⊤}=> qpPmBatchRoC l ⟨v.Sender', ks, v.Id', []⟩ := qpPmBatchOwnC_freeze l _ ⊤
  imod hf $$ Ho with Hr
  imodintro
  unfold pmBatchS
  iexists _
  iframe Hr
  ipureintro
  exact ⟨by simp only [qpPmBatchToM, Hks.1], rfl, Hks.2⟩

theorem drBatchS_intro (l : Loc) (v : DecideResponse_ClientBatch) (ps : List Loc) (ss : List GoString)
    (h : pbLit v.state' v.unknownFields') :
    l ↦ v ∗ v.Messages' ↦*□ ps ∗ repListS drSingleS ps ss ⊢
      |={⊤}=> drBatchS (GF := GF) l ⟨v.Id', sint.Z v.Sender', ss⟩ := by
  iintro ⟨Hv, #Hps, #Hss⟩
  ihave ⟨%ks, %Hks, Hks⟩ := (show repListS (drSingleS (GF := GF)) ps ss ⊢ _ from
    repList_ex qpDrSingleRoC (·.name) (·.uf = []) ps ss) $$ Hss
  ihave Hu := lit_uf (GF := GF) _ h.2
  ihave Ho := qpDrBatchOwnC_intro l v ps ks .discard .discard [] (ufWire_nil _) $$ [$Hv $Hps $Hks $Hu]
  have hf : qpDrBatchOwnC (GF := GF) l ⟨v.Sender', ks, v.Id', []⟩ ⊢
      |={⊤}=> qpDrBatchRoC l ⟨v.Sender', ks, v.Id', []⟩ := qpDrBatchOwnC_freeze l _ ⊤
  imod hf $$ Ho with Hr
  imodintro
  unfold drBatchS
  iexists _
  iframe Hr
  ipureintro
  exact ⟨by simp only [qpDrBatchToM, Hks.1], rfl, Hks.2⟩

theorem pmSlotS_intro (l : Loc) (v : ProposerMessage_DecidedSlot) (ids : List GoString)
    (h : pbLit v.state' v.unknownFields') :
    l ↦ v ∗ v.Ids' ↦*□ ids ⊢ |={⊤}=> pmSlotS (GF := GF) l ⟨sint.Z v.Index', ids, sint.Z v.Proposer'⟩ := by
  iintro ⟨Hv, #Hids⟩
  ihave Hu := lit_uf (GF := GF) _ h.2
  ihave Ho := qpPmSlotOwnC_intro l v .discard .discard ids [] (ufWire_nil _) $$ [$Hv $Hids $Hu]
  have hf : qpPmSlotOwnC (GF := GF) l ⟨v.Index', ids, v.Proposer', []⟩ ⊢
      |={⊤}=> qpPmSlotRoC l ⟨v.Index', ids, v.Proposer', []⟩ := qpPmSlotOwnC_freeze l _ ⊤
  imod hf $$ Ho with Hr
  imodintro
  unfold pmSlotS
  iexists _
  iframe Hr
  ipureintro; exact ⟨rfl, rfl⟩

theorem decSlotS_intro (l : Loc) (v : Decisions_DecidedSlot) (ids : List GoString)
    (h : pbLit v.state' v.unknownFields') :
    l ↦ v ∗ v.Ids' ↦*□ ids ⊢ |={⊤}=> decSlotS (GF := GF) l ⟨sint.Z v.Index', ids, sint.Z v.Proposer'⟩ := by
  iintro ⟨Hv, #Hids⟩
  ihave Hu := lit_uf (GF := GF) _ h.2
  ihave Ho := qpDecSlotOwnC_intro l v .discard .discard ids [] (ufWire_nil _) $$ [$Hv $Hids $Hu]
  have hf : qpDecSlotOwnC (GF := GF) l ⟨v.Index', ids, v.Proposer', []⟩ ⊢
      |={⊤}=> qpDecSlotRoC l ⟨v.Index', ids, v.Proposer', []⟩ := qpDecSlotOwnC_freeze l _ ⊤
  imod hf $$ Ho with Hr
  imodintro
  unfold decSlotS
  iexists _
  iframe Hr
  ipureintro; exact ⟨rfl, rfl⟩

theorem rrPropS_intro (l : Loc) (v : RecorderResponse_Proposal) (ids : List GoString)
    (h : pbLit v.state' v.unknownFields') :
    l ↦ v ∗ v.Ids' ↦*□ ids ⊢
      |={⊤}=> rrPropS (GF := GF) l ⟨sint.Z v.Priority', sint.Z v.ProposerId', sint.Z v.ThreadId', ids⟩ := by
  iintro ⟨Hv, #Hids⟩
  ihave Hu := lit_uf (GF := GF) _ h.2
  ihave Ho := qpRrPropOwnC_intro l v .discard .discard ids [] (ufWire_nil _) $$ [$Hv $Hids $Hu]
  have hf : qpRrPropOwnC (GF := GF) l ⟨v.Priority', v.ProposerId', v.ThreadId', ids, []⟩ ⊢
      |={⊤}=> qpRrPropRoC l ⟨v.Priority', v.ProposerId', v.ThreadId', ids, []⟩ :=
    qpRrPropOwnC_freeze l _ ⊤
  imod hf $$ Ho with Hr
  imodintro
  unfold rrPropS
  iexists _
  iframe Hr
  ipureintro; exact ⟨rfl, rfl⟩

theorem pmPropS_intro (l : Loc) (v : ProposerMessage_Proposal) (ids : List GoString) (ps : List Loc)
    (bs : List Batch) (h : pbLit v.state' v.unknownFields') :
    l ↦ v ∗ v.Ids' ↦*□ ids ∗ v.ClientBatches' ↦*□ ps ∗ repListS pmBatchS ps bs ⊢
      |={⊤}=> pmPropS (GF := GF) l
        ⟨sint.Z v.Priority', sint.Z v.ProposerId', sint.Z v.ThreadId', ids, bs⟩ := by
  iintro ⟨Hv, #Hids, #Hps, #Hbs⟩
  ihave ⟨%ks, %Hks, Hks⟩ := (show repListS (pmBatchS (GF := GF)) ps bs ⊢ _ from
    repList_ex qpPmBatchRoC qpPmBatchToM qpPmBatchNoUf ps bs) $$ Hbs
  ihave Hu := lit_uf (GF := GF) _ h.2
  ihave Ho := qpPmPropOwnC_intro l v ids ps ks .discard .discard .discard [] (ufWire_nil _)
    $$ [$Hv $Hids $Hps $Hks $Hu]
  have hf : qpPmPropOwnC (GF := GF) l ⟨v.Priority', v.ProposerId', v.ThreadId', ids, ks, []⟩ ⊢
      |={⊤}=> qpPmPropRoC l ⟨v.Priority', v.ProposerId', v.ThreadId', ids, ks, []⟩ :=
    qpPmPropOwnC_freeze l _ ⊤
  imod hf $$ Ho with Hr
  imodintro
  unfold pmPropS
  iexists _
  iframe Hr
  ipureintro
  exact ⟨by simp only [qpPmPropToM, Hks.1], rfl, Hks.2⟩

/-! ### Views -/

theorem pmSingleS_view (l : Loc) (s : GoString) :
    pmSingleS (GF := GF) l s ⊢ repPMSingleF l .discard s := by
  unfold pmSingleS
  iintro ⟨%k, Hk, %Hk⟩
  obtain ⟨rfl, hu⟩ := Hk
  iapply qpPmSingleRoC_F l k hu; iexact Hk

theorem drSingleS_view (l : Loc) (s : GoString) :
    drSingleS (GF := GF) l s ⊢ repDRSingleF l .discard s := by
  unfold drSingleS
  iintro ⟨%k, Hk, %Hk⟩
  obtain ⟨rfl, hu⟩ := Hk
  iapply qpDrSingleRoC_F l k hu; iexact Hk

theorem pmSlotS_view (l : Loc) (d : DSlot) :
    pmSlotS (GF := GF) l d ⊢ repPMSlotF l .discard d := by
  unfold pmSlotS
  iintro ⟨%k, Hk, %Hk⟩
  obtain ⟨rfl, hu⟩ := Hk
  iapply qpPmSlotRoC_F l k hu; iexact Hk

theorem decSlotS_view (l : Loc) (d : DSlot) :
    decSlotS (GF := GF) l d ⊢ repDecSlotF l .discard d := by
  unfold decSlotS
  iintro ⟨%k, Hk, %Hk⟩
  obtain ⟨rfl, hu⟩ := Hk
  iapply qpDecSlotRoC_F l k hu; iexact Hk

theorem rrPropS_view (l : Loc) (p : RRProp) :
    rrPropS (GF := GF) l p ⊢ repRRPropF l .discard p := by
  unfold rrPropS
  iintro ⟨%k, Hk, %Hk⟩
  obtain ⟨rfl, hu⟩ := Hk
  iapply (show qpRrPropRoC (GF := GF) l k ⊢ repRRPropF l .discard (qpRrPropToM k) from
    optQpRrProp_fields l (some k) (fun k' h => by cases h; exact hu))
  iexact Hk

theorem pmBatchS_view (l : Loc) (b : Batch) :
    pmBatchS (GF := GF) l b ⊢ repPMBatchF l .discard b := by
  unfold pmBatchS
  iintro ⟨%k, Hk, %Hk⟩
  obtain ⟨rfl, hu⟩ := Hk
  iapply qpPmBatchRoC_F l k hu; iexact Hk

theorem drBatchS_view (l : Loc) (b : Batch) :
    drBatchS (GF := GF) l b ⊢ repDRBatchF l .discard b := by
  unfold drBatchS
  iintro ⟨%k, Hk, %Hk⟩
  obtain ⟨rfl, hu⟩ := Hk
  iapply qpDrBatchRoC_F l k hu; iexact Hk

theorem pmPropS_view (l : Loc) (p : Prop') :
    pmPropS (GF := GF) l p ⊢ repPropF l .discard p := by
  unfold pmPropS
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

instance pbProposerMessageT_send_persistent (l : Loc) (m : PM) :
    Persistent ((pbProposerMessageT (GF := GF)).send l m) := by
  rw [pbProposerMessageT_send]; infer_instance
instance pbDecideRequestT_send_persistent (l : Loc) (ids : List GoString) :
    Persistent ((pbDecideRequestT (GF := GF)).send l ids) := by
  rw [pbDecideRequestT_send]; infer_instance
instance pbDecisionsT_send_persistent (l : Loc) (ds : List DSlot) :
    Persistent ((pbDecisionsT (GF := GF)).send l ds) := by
  rw [pbDecisionsT_send]; infer_instance
instance pbRecorderResponseT_send_persistent (l : Loc) (r : RR) :
    Persistent ((pbRecorderResponseT (GF := GF)).send l r) := by
  rw [pbRecorderResponseT_send]; unfold rrSendU; rw [pbQpRrC_roC]; infer_instance
instance pbDecideResponseT_send_persistent (l : Loc) (bs : List Batch) :
    Persistent ((pbDecideResponseT (GF := GF)).send l bs) := by
  rw [pbDecideResponseT_send]; unfold dRespSendU; rw [pbQpDecRespC_roC]; infer_instance
instance pbEmptyT_send_persistent (l : Loc) (u : Unit) :
    Persistent ((pbEmptyT (GF := GF)).send l u) := by
  rw [pbEmptyT_send]; infer_instance

/-! ### `ProposerMessage` -/

theorem pbProposerMessageT_wireLen (m : PM) :
    (pbProposerMessageT (GF := GF)).wireLen m = (encPM m).length := rfl

theorem pbProposerMessageT_send_intro (l : Loc) (v : ProposerMessage) (op : Option Prop')
    (sps : List Loc) (ds : List DSlot) (h : pbLit v.state' v.unknownFields')
    (hm : pmOk ⟨sint.Z v.Sender', sint.Z v.Index', op, sint.Z v.S', ds⟩) :
    isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗ l ↦ v ∗ optS pmPropS v.P' op ∗
      v.DecidedSlots' ↦*□ sps ∗ repListS pmSlotS sps ds ⊢
      |={⊤}=> (pbProposerMessageT (GF := GF)).send l
        ⟨sint.Z v.Sender', sint.Z v.Index', op, sint.Z v.S', ds⟩ := by
  iintro ⟨-, Hv, #Hp, #Hsps, #Hds⟩
  ihave ⟨%ok, %Hok, Hok⟩ := (show optS (pmPropS (GF := GF)) v.P' op ⊢ _ from
    optS_ex qpPmPropRoC qpPmPropToM qpPmPropNoUf v.P' op) $$ Hp
  ihave ⟨%ks, %Hks, Hks⟩ := (show repListS (pmSlotS (GF := GF)) sps ds ⊢ _ from
    repList_ex qpPmSlotRoC qpPmSlotToM (·.uf = []) sps ds) $$ Hds
  ihave Hu := lit_uf (GF := GF) _ h.2
  ihave Hok' : optQpPmProp (GF := GF) v.P' ok $$ [Hok]
  · cases ok <;> (unfold optQpPmProp; iexact Hok)
  rw [← Hok.1, ← Hks.1] at hm ⊢
  rw [pbProposerMessageT_send]
  rw [show (⟨sint.Z v.Sender', sint.Z v.Index', ok.map qpPmPropToM, sint.Z v.S', ks.map qpPmSlotToM⟩ : PM) =
    qpPmToM ⟨v.Sender', v.Index', ok, v.S', ks, []⟩ from rfl] at hm ⊢
  iapply (pmSendU_of_lit (fun l c => qpPmOwnC_freeze l c ⊤) l v ok sps ks .discard .discard Hok.2 Hks.2 hm)
  iframe
  try iframe #

theorem pbProposerMessageT_recv_view (l : Loc) (m : PM) :
    (pbProposerMessageT (GF := GF)).recv l m ⊢ repPMF l .discard m := by
  unfold repPMF
  exact pmMsgU_fields l m

/-! ### `DecideRequest` -/

theorem pbDecideRequestT_wireLen (ids : List GoString) :
    (pbDecideRequestT (GF := GF)).wireLen ids = (encDReq ids).length := rfl

theorem pbDecideRequestT_send_intro (l : Loc) (v : DecideRequest) (ids : List GoString)
    (h : pbLit v.state' v.unknownFields') :
    isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗ l ↦ v ∗ v.Ids' ↦*□ ids ⊢
      |={⊤}=> (pbDecideRequestT (GF := GF)).send l ids := by
  iintro ⟨-, Hv, #Hids⟩
  ihave Hu := lit_uf (GF := GF) _ h.2
  rw [pbDecideRequestT_send]
  iapply (dReqMsgU_of_lit (fun l c => qpDecReqOwnC_freeze l c ⊤) l v .discard .discard ids)
  iframe
  try iframe #

theorem pbDecideRequestT_recv_view (l : Loc) (ids : List GoString) :
    (pbDecideRequestT (GF := GF)).recv l ids ⊢ repDReqF l .discard ids := by
  unfold repDReqF
  exact dReqMsgU_fields l ids

/-! ### `Decisions` -/

theorem pbDecisionsT_wireLen (ds : List DSlot) :
    (pbDecisionsT (GF := GF)).wireLen ds = (encDecs ds).length := rfl

theorem pbDecisionsT_send_intro (l : Loc) (v : Decisions) (ps : List Loc) (ds : List DSlot)
    (h : pbLit v.state' v.unknownFields') :
    isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗ l ↦ v ∗ v.DecidedSlots' ↦*□ ps ∗
      repListS decSlotS ps ds ⊢ |={⊤}=> (pbDecisionsT (GF := GF)).send l ds := by
  iintro ⟨-, Hv, #Hps, #Hds⟩
  ihave ⟨%ks, %Hks, Hks⟩ := (show repListS (decSlotS (GF := GF)) ps ds ⊢ _ from
    repList_ex qpDecSlotRoC qpDecSlotToM (·.uf = []) ps ds) $$ Hds
  ihave Hu := lit_uf (GF := GF) _ h.2
  rw [pbDecisionsT_send, ← Hks.1]
  iapply (decsMsgU_of_lit (fun l c => qpDecsOwnC_freeze l c ⊤) l v ps ks .discard .discard Hks.2)
  iframe
  try iframe #

theorem pbDecisionsT_recv_view (l : Loc) (ds : List DSlot) :
    (pbDecisionsT (GF := GF)).recv l ds ⊢ repDecsF l .discard ds := by
  unfold repDecsF
  exact decsMsgU_fields l ds

/-! ### `RecorderResponse` -/

theorem pbRecorderResponseT_wireLen (r : RR) :
    (pbRecorderResponseT (GF := GF)).wireLen r = (encRR r).length := rfl

theorem pbRecorderResponseT_send_intro (l : Loc) (v : RecorderResponse) (f m : Option RRProp)
    (h : pbLit v.state' v.unknownFields')
    (hb : (encRR ⟨sint.Z v.S', f, m, v.ClientBatchesNotFound'⟩).length < 2 ^ 32) :
    isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗ l ↦ v ∗ optS rrPropS v.F' f ∗
      optS rrPropS v.M' m ⊢
      |={⊤}=> (pbRecorderResponseT (GF := GF)).send l ⟨sint.Z v.S', f, m, v.ClientBatchesNotFound'⟩ := by
  iintro ⟨-, Hv, #HF, #HM⟩
  ihave ⟨%ok, %Hok, Hok⟩ := (show optS (rrPropS (GF := GF)) v.F' f ⊢ _ from
    optS_ex qpRrPropRoC qpRrPropToM (·.uf = []) v.F' f) $$ HF
  ihave ⟨%om, %Hom, Hom⟩ := (show optS (rrPropS (GF := GF)) v.M' m ⊢ _ from
    optS_ex qpRrPropRoC qpRrPropToM (·.uf = []) v.M' m) $$ HM
  ihave Hu := lit_uf (GF := GF) _ h.2
  ihave Hok' : optQpRrProp (GF := GF) v.F' ok $$ [Hok]
  · cases ok <;> (unfold optQpRrProp; iexact Hok)
  ihave Hom' : optQpRrProp (GF := GF) v.M' om $$ [Hom]
  · cases om <;> (unfold optQpRrProp; iexact Hom)
  rw [pbRecorderResponseT_send]
  rw [← Hok.1, ← Hom.1] at hb ⊢
  rw [show (⟨sint.Z v.S', ok.map qpRrPropToM, om.map qpRrPropToM, v.ClientBatchesNotFound'⟩ : RR) =
    qpRrToM ⟨v.S', ok, om, v.ClientBatchesNotFound', []⟩ from rfl] at hb ⊢
  iapply (rrSendU_of_lit l v ok om .discard Hok.2 Hom.2 hb)
  iframe
  try iframe #

theorem pbRecorderResponseT_send_wire (l : Loc) (r : RR) :
    (pbRecorderResponseT (GF := GF)).send l r ⊢ ⌜(encRR r).length < 2 ^ 32⌝ := by
  rw [pbRecorderResponseT_send]
  unfold rrSendU
  iintro ⟨%c, -, %Hc⟩
  ipureintro; exact Hc.2.2

theorem pbRecorderResponseT_recv_view (l : Loc) (r : RR) :
    (pbRecorderResponseT (GF := GF)).recv l r ∗ (pbRecorderResponseT (GF := GF)).recvOwn l r ⊢
      |==> rrCopyF l r := by
  iintro ⟨-, Ho⟩
  ihave Ho' := (show (pbRecorderResponseT (GF := GF)).recvOwn l r ⊢ rrOwnU l r from .rfl) $$ Ho
  unfold rrCopyF
  iapply rrOwnU_copy
  iexact Ho'

/-! ### `DecideResponse` -/

theorem pbDecideResponseT_wireLen (bs : List Batch) :
    (pbDecideResponseT (GF := GF)).wireLen bs = (encDResp bs).length := rfl

theorem pbDecideResponseT_send_intro (l : Loc) (v : DecideResponse) (ps : List Loc) (bs : List Batch)
    (h : pbLit v.state' v.unknownFields') (hb : (encDResp bs).length < 2 ^ 32) (hm : ∀ b ∈ bs, batchOk b) :
    isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗ l ↦ v ∗ v.ClientBatches' ↦*□ ps ∗
      repListS drBatchS ps bs ⊢ |={⊤}=> (pbDecideResponseT (GF := GF)).send l bs := by
  iintro ⟨-, Hv, #Hps, #Hbs⟩
  ihave ⟨%ks, %Hks, Hks⟩ := (show repListS (drBatchS (GF := GF)) ps bs ⊢ _ from
    repList_ex qpDrBatchRoC qpDrBatchToM qpDrBatchNoUf ps bs) $$ Hbs
  ihave Hu := lit_uf (GF := GF) _ h.2
  rw [pbDecideResponseT_send, ← Hks.1]
  rw [← Hks.1] at hb hm
  iapply (dRespSendU_of_lit l v ps ks .discard .discard Hks.2 hb hm)
  iframe
  try iframe #

theorem pbDecideResponseT_send_wire (l : Loc) (bs : List Batch) :
    (pbDecideResponseT (GF := GF)).send l bs ⊢ ⌜(encDResp bs).length < 2 ^ 32⌝ := by
  rw [pbDecideResponseT_send]
  unfold dRespSendU
  iintro ⟨%c, -, %Hc⟩
  ipureintro; exact Hc.2.2.1

theorem pbDecideResponseT_recv_view (l : Loc) (bs : List Batch) :
    (pbDecideResponseT (GF := GF)).recv l bs ⊢ repDRespF l .discard bs := by
  unfold repDRespF
  exact dRespRecvU_fields l bs

/-! ### `Empty` -/

theorem pbEmptyT_wireLen (u : Unit) :
    (pbEmptyT (GF := GF)).wireLen u = encEmpty.length := rfl

theorem pbEmptyT_send_intro (l : Loc) (v : raxos.replica.src.Empty)
    (h : pbLit v.state' v.unknownFields') :
    isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗ l ↦ v ⊢
      |={⊤}=> (pbEmptyT (GF := GF)).send l () := by
  iintro ⟨-, Hv⟩
  ihave Hu := lit_uf (GF := GF) _ h.2
  rw [pbEmptyT_send]
  iapply (emptyMsgU_of_lit l v .discard)
  iframe
  try iframe #

end laws

end Perennial.raxos.msg

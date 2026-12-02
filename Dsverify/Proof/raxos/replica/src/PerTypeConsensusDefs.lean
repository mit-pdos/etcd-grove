/-
**The six messages of QuePaxa's `Consensus` gRPC service: their models, wire lengths and stores**
(`raxos/replica/src`, `consensus.proto`; step 1 of `notes/quepaxa-plain-plan.md` §8, the data of axioms
3-8 of its §9), in the pattern of `wrapperspb/PerTypeStringValue.lean` and `client/v3/PerTypeKV.lean`.
Requests: `ProposerMessage` (`ESP`), `DecideRequest` (`FetchBatches`), `Decisions` (`InformDecision`);
replies: `RecorderResponse`, `DecideResponse`, `Empty`.

**What is here, and what is not yet.** The `ProtoMsgT` instances and their registrations
(`grpcReqModelOf`/`grpcRepModelOf`, `Proof/google_golang_org/grpc/InvGrpcBase.lean`) need the main
tree's grpc translation, and quepaxa's part still imports its own names-only grpc
(`Dsverify/Code/google_golang_org/grpc`, which declares the same names): the two cannot be imported
together until the translation switch (plan §8 step 4, PLAN §2a). So this module holds everything of
the instances that needs no grpc, proved: each type's model `M` (`Msg.lean`'s value, countable),
`send` (`*Send`), `recv` (`rep* l .discard`), `wireLen` (`enc*`'s length), `tree` (`*Tree`), and the
stores' WPs in the exact shape of `ProtoMsgT.ReqSat`/`RepSat`'s last conjunct (`*_store`), with the
`null` lemmas (`*Send_null`); the instances, `ReqSat`/`RepSat`/`wireLen_ok` (each a one-line packaging
of the lemmas here) and the six registration axioms go in `PerTypeConsensus.lean` with the switch
(its draft: the plan's §10).

Each model `M` is `Msg.lean`'s pure value (`PM`, `List GoString`, `List DSlot`, `RR`, `List Batch`,
`Unit`), and each instance is over `Msg.lean`'s representations (`rep*`, through the `pt*`):

- **`send l m`** (`*Send`): a shared (`.discard`) `rep* l m` (the whole message tree, no unknown
  fields at any level, the runtime fields `state`/`sizeCache` in `pbRtN` invariants: protobuf-go
  stores them while sizing and marshalling, `Msg.lean` "Ownership of a message"),
  `isPkgInit pkg_id.raxos.replica.src` (dsv-fix6: the generated `ProtoReflect` indexes the package's
  message-type table, which only its generated `init` fills), and the value's `int64` fields in range
  (`*In`: the value is one a Go message holds);
- **`wireLen m`**: the length of `Msg.lean`'s exact encoding `enc*` of `m` (a message without
  unknown fields encodes to exactly those bytes: `proto.Size` of it), trusted as part of the
  instance's wire model, measured by `examples/dsverify/quepaxa/examples/raxospb/consensus_test.go`;
- **`recv l m`**: a decoded message, shared (`rep* l .discard m`): the decoded message holds `m`,
  every repeated field with no element `nil`, every absent sub-message `nil`, no unknown fields at any
  level (the sender's had none; measured through grpc's proto codec by the same test);
- **`blank`/`own`**: the zero struct / any struct at the type.
-/
module

public import Proof.google_golang_org.protobuf.proto.Store
public import Dsverify.Proof.raxos.Msg

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial.raxos.msg

open Iris Iris.BI Perennial.EtcdGrove
open Perennial.raxos.pure (Batch)
open raxos.replica.src

/-! ## The models: countable, and in range -/

instance batch_countable : Pos.Countable Batch :=
  .ofInjective (fun v => Pos.Countable.encode (v.id, v.sender, v.cmds))
    (by rintro ⟨⟩ ⟨⟩ h; have h := Pos.encode_inj h; simp_all)
instance dslot_countable : Pos.Countable DSlot :=
  .ofInjective (fun v => Pos.Countable.encode (v.index, v.ids, v.proposer))
    (by rintro ⟨⟩ ⟨⟩ h; have h := Pos.encode_inj h; simp_all)
instance prop_countable : Pos.Countable Prop' :=
  .ofInjective (fun v => Pos.Countable.encode (v.prio, v.pid, v.tid, v.ids, v.batches))
    (by rintro ⟨⟩ ⟨⟩ h; have h := Pos.encode_inj h; simp_all)
instance pm_countable : Pos.Countable PM :=
  .ofInjective (fun v => Pos.Countable.encode (v.sender, v.index, v.p, v.s, v.slots))
    (by rintro ⟨⟩ ⟨⟩ h; have h := Pos.encode_inj h; simp_all)
instance rrProp_countable : Pos.Countable RRProp :=
  .ofInjective (fun v => Pos.Countable.encode (v.prio, v.pid, v.tid, v.ids))
    (by rintro ⟨⟩ ⟨⟩ h; have h := Pos.encode_inj h; simp_all)
instance rr_countable : Pos.Countable RR :=
  .ofInjective (fun v => Pos.Countable.encode (v.s, v.f, v.m, v.notFound))
    (by rintro ⟨⟩ ⟨⟩ h; have h := Pos.encode_inj h; simp_all)

/-- A batch's `int64` field in range. -/
def batchIn (b : Batch) : Prop := i64Ok b.sender
/-- A decided slot's `int64` fields in range. -/
def dslotIn (d : DSlot) : Prop := i64Ok d.index ∧ i64Ok d.proposer
/-- A proposal's `int64` fields in range, its batches' too. -/
def propIn (p : Prop') : Prop :=
  i64Ok p.prio ∧ i64Ok p.pid ∧ i64Ok p.tid ∧ ∀ b ∈ p.batches, batchIn b
/-- **A proposer's message whose `int64` fields are in range** (every value a Go message holds). -/
def pmIn (m : PM) : Prop :=
  i64Ok m.sender ∧ i64Ok m.index ∧ i64Ok m.s ∧ (∀ p, m.p = some p → propIn p) ∧
    ∀ d ∈ m.slots, dslotIn d
/-- A recorder's proposal's `int64` fields in range. -/
def rrPropIn (p : RRProp) : Prop := i64Ok p.prio ∧ i64Ok p.pid ∧ i64Ok p.tid
/-- **A recorder's reply whose `int64` fields are in range.** -/
def rrIn (r : RR) : Prop :=
  i64Ok r.s ∧ (∀ p, r.f = some p → rrPropIn p) ∧ (∀ p, r.m = some p → rrPropIn p)

/-- A well-formed proposer's message (`pmOk`) has its `int64` fields in range. -/
theorem pmIn_of_pmOk (m : PM) (h : pmOk m) : pmIn m :=
  ⟨h.1, h.2.1, h.2.2.1, fun p hp => let q := h.2.2.2.1 p hp
    ⟨q.1, q.2.1, q.2.2.1, fun b hb => (q.2.2.2.2 b hb).1⟩, fun d hd => ⟨(h.2.2.2.2 d hd).1, (h.2.2.2.2 d hd).2.1⟩⟩

/-- An `int64` in range is the signed value of its word. -/
theorem sintZ_W64 (x : Int) (h : i64Ok x) : sint.Z (W64 x) = x := by
  unfold i64Ok at h
  word

/-! ## The stores -/

section trees
variable [GooseExts] [go_gctx : GoGlobalContext]

/-- A `*ProposerMessage_ClientBatch_SingleMessage`. -/
def pmSingleTree (m : GoString) : VTree :=
  .ptr ProposerMessage_ClientBatch_SingleMessage.ty
    (.strct ProposerMessage_ClientBatch_SingleMessage.ty [(go!"Message", go.string)] [.leaf #m])

/-- A `*ProposerMessage_ClientBatch`. -/
def pmBatchTree (b : Batch) : VTree :=
  .ptr ProposerMessage_ClientBatch.ty
    (.strct ProposerMessage_ClientBatch.ty
      [(go!"Sender", go.int64),
       (go!"Messages", go.GoType.SliceType (go.GoType.PointerType ProposerMessage_ClientBatch_SingleMessage.ty)),
       (go!"Id", go.string)]
      [.leaf #(W64 b.sender),
       sliceTree (go.GoType.PointerType ProposerMessage_ClientBatch_SingleMessage.ty) (b.cmds.map pmSingleTree),
       .leaf #b.id])

/-- A `*ProposerMessage_DecidedSlot`. -/
def pmSlotTree (d : DSlot) : VTree :=
  .ptr ProposerMessage_DecidedSlot.ty
    (.strct ProposerMessage_DecidedSlot.ty
      [(go!"Index", go.int64), (go!"Ids", go.GoType.SliceType go.string), (go!"Proposer", go.int64)]
      [.leaf #(W64 d.index), bytesTree go.string d.ids, .leaf #(W64 d.proposer)])

/-- A `*ProposerMessage_Proposal`. -/
def propTree (p : Prop') : VTree :=
  .ptr ProposerMessage_Proposal.ty
    (.strct ProposerMessage_Proposal.ty
      [(go!"Priority", go.int64), (go!"ProposerId", go.int64), (go!"ThreadId", go.int64),
       (go!"Ids", go.GoType.SliceType go.string),
       (go!"ClientBatches", go.GoType.SliceType (go.GoType.PointerType ProposerMessage_ClientBatch.ty))]
      [.leaf #(W64 p.prio), .leaf #(W64 p.pid), .leaf #(W64 p.tid), bytesTree go.string p.ids,
       sliceTree (go.GoType.PointerType ProposerMessage_ClientBatch.ty) (p.batches.map pmBatchTree)])

/-- An optional proposal (`nil`: absent). -/
def propOptTree : Option Prop' → VTree
  | none => .leaf #(null : Loc)
  | some p => propTree p

/-- **A `ProposerMessage`'s store.** -/
def pmTree (m : PM) : VTree :=
  .strct ProposerMessage.ty
    [(go!"Sender", go.int64), (go!"Index", go.int64),
     (go!"P", go.GoType.PointerType ProposerMessage_Proposal.ty), (go!"S", go.int64),
     (go!"DecidedSlots", go.GoType.SliceType (go.GoType.PointerType ProposerMessage_DecidedSlot.ty))]
    [.leaf #(W64 m.sender), .leaf #(W64 m.index), propOptTree m.p, .leaf #(W64 m.s),
     sliceTree (go.GoType.PointerType ProposerMessage_DecidedSlot.ty) (m.slots.map pmSlotTree)]

/-- **A `DecideRequest`'s store.** -/
def dReqTree (ids : List GoString) : VTree :=
  .strct DecideRequest.ty [(go!"Ids", go.GoType.SliceType go.string)] [bytesTree go.string ids]

/-- A `*Decisions_DecidedSlot`. -/
def decSlotTree (d : DSlot) : VTree :=
  .ptr Decisions_DecidedSlot.ty
    (.strct Decisions_DecidedSlot.ty
      [(go!"Index", go.int64), (go!"Ids", go.GoType.SliceType go.string), (go!"Proposer", go.int64)]
      [.leaf #(W64 d.index), bytesTree go.string d.ids, .leaf #(W64 d.proposer)])

/-- **A `Decisions`' store.** -/
def decsTree (ds : List DSlot) : VTree :=
  .strct Decisions.ty
    [(go!"DecidedSlots", go.GoType.SliceType (go.GoType.PointerType Decisions_DecidedSlot.ty))]
    [sliceTree (go.GoType.PointerType Decisions_DecidedSlot.ty) (ds.map decSlotTree)]

/-- A `*RecorderResponse_Proposal`. -/
def rrPropTree (p : RRProp) : VTree :=
  .ptr RecorderResponse_Proposal.ty
    (.strct RecorderResponse_Proposal.ty
      [(go!"Priority", go.int64), (go!"ProposerId", go.int64), (go!"ThreadId", go.int64),
       (go!"Ids", go.GoType.SliceType go.string)]
      [.leaf #(W64 p.prio), .leaf #(W64 p.pid), .leaf #(W64 p.tid), bytesTree go.string p.ids])

/-- An optional recorder's proposal (`nil`: absent). -/
def rrPropOptTree : Option RRProp → VTree
  | none => .leaf #(null : Loc)
  | some p => rrPropTree p

/-- **A `RecorderResponse`'s store.** -/
def rrTree (r : RR) : VTree :=
  .strct RecorderResponse.ty
    [(go!"S", go.int64), (go!"F", go.GoType.PointerType RecorderResponse_Proposal.ty),
     (go!"M", go.GoType.PointerType RecorderResponse_Proposal.ty), (go!"ClientBatchesNotFound", go.bool)]
    [.leaf #(W64 r.s), rrPropOptTree r.f, rrPropOptTree r.m, .leaf #r.notFound]

/-- A `*DecideResponse_ClientBatch_SingleMessage`. -/
def drSingleTree (m : GoString) : VTree :=
  .ptr DecideResponse_ClientBatch_SingleMessage.ty
    (.strct DecideResponse_ClientBatch_SingleMessage.ty [(go!"Message", go.string)] [.leaf #m])

/-- A `*DecideResponse_ClientBatch`. -/
def drBatchTree (b : Batch) : VTree :=
  .ptr DecideResponse_ClientBatch.ty
    (.strct DecideResponse_ClientBatch.ty
      [(go!"Sender", go.int64),
       (go!"Messages", go.GoType.SliceType (go.GoType.PointerType DecideResponse_ClientBatch_SingleMessage.ty)),
       (go!"Id", go.string)]
      [.leaf #(W64 b.sender),
       sliceTree (go.GoType.PointerType DecideResponse_ClientBatch_SingleMessage.ty) (b.cmds.map drSingleTree),
       .leaf #b.id])

/-- **A `DecideResponse`'s store.** -/
def dRespTree (bs : List Batch) : VTree :=
  .strct DecideResponse.ty
    [(go!"ClientBatches", go.GoType.SliceType (go.GoType.PointerType DecideResponse_ClientBatch.ty))]
    [sliceTree (go.GoType.PointerType DecideResponse_ClientBatch.ty) (bs.map drBatchTree)]

/-- **An `Empty`'s store.** -/
def emptyTree (_ : Unit) : VTree := .strct Empty.ty [] []

end trees

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-! ## The representations, shared, are persistent -/

instance repList_persistentC {A : Type} (rep : Loc → DFrac → A → IProp GF) (ps : List Loc)
    (xs : List A) [h : ∀ p x, Persistent (rep p .discard x)] :
    Persistent (repList rep ps .discard xs) := by
  unfold repList; infer_instance
instance repOpt_persistentC {A : Type} (rep : Loc → DFrac → A → IProp GF) (l : Loc) (o : Option A)
    [h : ∀ l x, Persistent (rep l .discard x)] : Persistent (repOpt rep l .discard o) := by
  cases o <;> unfold repOpt <;> infer_instance
instance repPMSingle_persistentC (l : Loc) (m : GoString) :
    Persistent (repPMSingle (GF := GF) l .discard m) := by unfold repPMSingle; infer_instance
instance repPMBatch_persistentC (l : Loc) (b : Batch) :
    Persistent (repPMBatch (GF := GF) l .discard b) := by unfold repPMBatch; infer_instance
instance repPMSlot_persistentC (l : Loc) (d : DSlot) :
    Persistent (repPMSlot (GF := GF) l .discard d) := by unfold repPMSlot; infer_instance
instance repProp_persistentC (l : Loc) (p : Prop') :
    Persistent (repProp (GF := GF) l .discard p) := by unfold repProp; infer_instance
instance repPM_persistentC (l : Loc) (m : PM) :
    Persistent (repPM (GF := GF) l .discard m) := by
  unfold repPM; cases m.p <;> infer_instance
instance repDReq_persistentC (l : Loc) (ids : List GoString) :
    Persistent (repDReq (GF := GF) l .discard ids) := by unfold repDReq; infer_instance
instance repDecSlot_persistentC (l : Loc) (d : DSlot) :
    Persistent (repDecSlot (GF := GF) l .discard d) := by unfold repDecSlot; infer_instance
instance repDecs_persistentC (l : Loc) (ds : List DSlot) :
    Persistent (repDecs (GF := GF) l .discard ds) := by unfold repDecs; infer_instance
instance repRRProp_persistentC (l : Loc) (p : RRProp) :
    Persistent (repRRProp (GF := GF) l .discard p) := by unfold repRRProp; infer_instance
instance repRR_persistentC (l : Loc) (r : RR) :
    Persistent (repRR (GF := GF) l .discard r) := by unfold repRR; infer_instance
instance repDRSingle_persistentC (l : Loc) (m : GoString) :
    Persistent (repDRSingle (GF := GF) l .discard m) := by unfold repDRSingle; infer_instance
instance repDRBatch_persistentC (l : Loc) (b : Batch) :
    Persistent (repDRBatch (GF := GF) l .discard b) := by unfold repDRBatch; infer_instance
instance repDResp_persistentC (l : Loc) (bs : List Batch) :
    Persistent (repDResp (GF := GF) l .discard bs) := by unfold repDResp; infer_instance
instance repEmpty_persistentC (l : Loc) :
    Persistent (repEmpty (GF := GF) l .discard) := by unfold repEmpty; infer_instance

/-! ## The senders (each instance's `send`) -/

/-- **A sender's `*ProposerMessage` holding `m`** (`ESP`'s request; see the file header). -/
def pmSend (l : Loc) (m : PM) : IProp GF :=
  iprop(⌜pmIn m⌝ ∗ isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗ repPM l .discard m)

/-- A sender's `*DecideRequest` holding `ids` (`FetchBatches`' request). -/
def dReqSend (l : Loc) (ids : List GoString) : IProp GF :=
  iprop(isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗ repDReq l .discard ids)

/-- A sender's `*Decisions` holding `ds` (`InformDecision`'s request). -/
def decsSend (l : Loc) (ds : List DSlot) : IProp GF :=
  iprop(⌜∀ d ∈ ds, dslotIn d⌝ ∗ isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗
    repDecs l .discard ds)

/-- A sender's `*RecorderResponse` holding `r` (`ESP`'s reply), its encoding below `2 ^ 32` (gRPC's
`grpcMsgMax`: what `grpcRepliesBounded` asks of a reply; plan §8 F8). -/
def rrSend (l : Loc) (r : RR) : IProp GF :=
  iprop(⌜rrIn r ∧ (encRR r).length < 2 ^ 32⌝ ∗ isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗ repRR l .discard r)

/-- A sender's `*DecideResponse` holding `bs` (`FetchBatches`' reply), its encoding below `2 ^ 32`
(plan §8 F8). -/
def dRespSend (l : Loc) (bs : List Batch) : IProp GF :=
  iprop(⌜(∀ b ∈ bs, batchIn b) ∧ (encDResp bs).length < 2 ^ 32⌝ ∗ isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗
    repDResp l .discard bs)

/-- A sender's `*Empty` (`InformDecision`'s reply). -/
def emptySend (l : Loc) : IProp GF :=
  iprop(isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗ repEmpty l .discard)

instance pmSend_persistent (l : Loc) (m : PM) : Persistent (pmSend (GF := GF) l m) := by
  unfold pmSend; infer_instance
instance dReqSend_persistent (l : Loc) (ids : List GoString) : Persistent (dReqSend (GF := GF) l ids) := by
  unfold dReqSend; infer_instance
instance decsSend_persistent (l : Loc) (ds : List DSlot) : Persistent (decsSend (GF := GF) l ds) := by
  unfold decsSend; infer_instance
instance rrSend_persistent (l : Loc) (r : RR) : Persistent (rrSend (GF := GF) l r) := by
  unfold rrSend; infer_instance
instance dRespSend_persistent (l : Loc) (bs : List Batch) : Persistent (dRespSend (GF := GF) l bs) := by
  unfold dRespSend; infer_instance
instance emptySend_persistent (l : Loc) : Persistent (emptySend (GF := GF) l) := by
  unfold emptySend; infer_instance

/-- A sender's values are in range. -/
theorem pmSend_in (l : Loc) (m : PM) : pmSend (GF := GF) l m ⊢ ⌜pmIn m⌝ := by
  unfold pmSend; iintro ⟨%H, -, -⟩; ipureintro; exact H
theorem decsSend_in (l : Loc) (ds : List DSlot) : decsSend (GF := GF) l ds ⊢ ⌜∀ d ∈ ds, dslotIn d⌝ := by
  unfold decsSend; iintro ⟨%H, -, -⟩; ipureintro; exact H
theorem rrSend_in (l : Loc) (r : RR) : rrSend (GF := GF) l r ⊢ ⌜rrIn r⌝ := by
  unfold rrSend; iintro ⟨%H, -, -⟩; ipureintro; exact H.1
theorem dRespSend_in (l : Loc) (bs : List Batch) : dRespSend (GF := GF) l bs ⊢ ⌜∀ b ∈ bs, batchIn b⌝ := by
  unfold dRespSend; iintro ⟨%H, -, -⟩; ipureintro; exact H.1

/-- A sender's reply fits gRPC's bound (`grpcRepliesBounded`). -/
theorem rrSend_wire (l : Loc) (r : RR) : rrSend (GF := GF) l r ⊢ ⌜(encRR r).length < 2 ^ 32⌝ := by
  unfold rrSend; iintro ⟨%H, -, -⟩; ipureintro; exact H.2
theorem dRespSend_wire (l : Loc) (bs : List Batch) :
    dRespSend (GF := GF) l bs ⊢ ⌜(encDResp bs).length < 2 ^ 32⌝ := by
  unfold dRespSend; iintro ⟨%H, -, -⟩; ipureintro; exact H.2

/-- A sender's message is not `null`. -/
theorem pmSend_null (m : PM) : pmSend (GF := GF) null m ⊢ False := by
  unfold pmSend repPM
  iintro ⟨-, -, %x, %sps, Hx, -⟩
  ihave %H := ptPM_not_null _ _ _ $$ Hx
  exact absurd rfl H
theorem dReqSend_null (ids : List GoString) : dReqSend (GF := GF) null ids ⊢ False := by
  unfold dReqSend repDReq
  iintro ⟨-, %x, Hx, -⟩
  ihave %H := ptDReq_not_null _ _ _ $$ Hx
  exact absurd rfl H
theorem decsSend_null (ds : List DSlot) : decsSend (GF := GF) null ds ⊢ False := by
  unfold decsSend repDecs
  iintro ⟨-, -, %x, %ps, Hx, -⟩
  ihave %H := ptDecs_not_null _ _ _ $$ Hx
  exact absurd rfl H
theorem rrSend_null (r : RR) : rrSend (GF := GF) null r ⊢ False := by
  unfold rrSend repRR
  iintro ⟨-, -, %x, Hx, -⟩
  ihave %H := ptRR_not_null _ _ _ $$ Hx
  exact absurd rfl H
theorem dRespSend_null (bs : List Batch) : dRespSend (GF := GF) null bs ⊢ False := by
  unfold dRespSend repDResp
  iintro ⟨-, -, %x, %ps, Hx, -⟩
  ihave %H := ptDResp_not_null _ _ _ $$ Hx
  exact absurd rfl H
theorem emptySend_null : emptySend (GF := GF) null ⊢ False := by
  unfold emptySend repEmpty
  iintro ⟨-, %x, Hx, -⟩
  ihave %H := ptEmpty_not_null _ _ _ $$ Hx
  exact absurd rfl H

/-! ## The stores' WPs (the instances' `ReqSat`/`RepSat`) -/

/-- A list of shared representations, each under a premise every element meets. -/
theorem repList_of_sepL2 {A : Type} (rep : Loc → DFrac → A → IProp GF) (dq : DFrac) (P : A → Prop) :
    ∀ (xs : List A) (ps : List Loc), (∀ x ∈ xs, P x) →
      ([∗list] a;p ∈ xs;ps, ⌜P a⌝ -∗ rep p dq a) ⊢ repList rep ps dq xs
  | [], ps, _ => by
    iintro H
    ihave %Hl := BigSepL2.bigSepL2_length $$ H
    have : ps = [] := List.eq_nil_of_length_eq_zero (by simpa using Hl.symm)
    subst this
    unfold repList
    isplitr
    · ipureintro; rfl
    · iapply BigSepL.bigSepL_nil.2; iempintro
  | _ :: _, [], _ => by
    iintro H
    ihave %Hl := BigSepL2.bigSepL2_length $$ H
    simp at Hl
  | x :: xs, p :: ps, hP => by
    iintro H
    icases BigSepL2.bigSepL2_cons.1 $$ H with ⟨Hx, Hs⟩
    ihave Hr := repList_of_sepL2 rep dq P xs ps (fun y hy => hP y (List.mem_cons_of_mem _ hy)) $$ Hs
    ihave Hx := Hx $$ %(hP x List.mem_cons_self)
    unfold repList
    icases Hr with ⟨%Hl, Hr⟩
    isplitr
    · ipureintro; simp [Hl]
    iapply (BigSepL.bigSepL_cons (Φ := fun i q => iprop(∃ y, ⌜(x :: xs)[i]? = some y⌝ ∗ rep q dq y))).2
    isplitl [Hx]
    · iexists x; iframe; ipureintro; rfl
    iapply BigSepL.bigSepL_mono (Φ := fun i q => iprop(∃ y, ⌜xs[i]? = some y⌝ ∗ rep q dq y))
      (fun {i q} _ => by
        iintro ⟨%y, %Hy, H⟩
        iexists y; iframe; ipureintro; simpa using Hy) $$ Hr

/-! ## A decoded `*RecorderResponse`: `recv` and `recvOwn` (plan §8, "option (b): `recvOwn`")

grpc-go decodes `ESP`'s reply into the `*RecorderResponse` the client's stub allocated and keeps no
reference to it once `Invoke` returns (the plan cites `call.go`, `stream.go`, `rpc_util.go`,
`encoding/proto/proto.go` of v1.84.0; Go evidence `examples/raxospb/replycopy_test.go` under `-race`).
So the caller owns the top-level struct's protobuf runtime fields (`rrRtOwn`, the instance's `recvOwn`):
the proposer copies the reply by value (`proposer.go:509`, `append(responsesArray, *r)`), which reads
them. The program's fields are read-only (`rrRecv`, the instance's `recv`), and the nested proposals
`F`/`M` are shared as a sender's (their runtime fields in `pbRtN`): the program reads their fields only. -/

/-- **Protobuf's runtime fields of a decoded `*RecorderResponse` at `l`, owned** (the instance's
`recvOwn`): `state` unset or the type's own `MessageInfo` (`stateOk`), as in an owned `ptRR`. -/
def rrRtOwn (l : Loc) : IProp GF :=
  iprop(∃ (st : _root_.Perennial.google_golang_org.protobuf.internal.impl.MessageState) (sc : w32),
    typedPointsto (structFieldRef RecorderResponse go!"state" l) st (DFrac.own 1) ∗
    typedPointsto (structFieldRef RecorderResponse go!"sizeCache" l) sc (DFrac.own 1) ∗
    ⌜stateOk (replicaMI 1) st⌝)

/-- **A decoded `*RecorderResponse` at `l` holding `r`** (the instance's `recv`, persistent): the
program's fields read-only, no unknown fields, `F`/`M` shared (`repRR`'s content without the top-level
runtime fields, which are `rrRtOwn`'s). -/
def rrRecv (l : Loc) (r : RR) : IProp GF :=
  iprop(∃ x : RecorderResponse, fieldsRR l .discard x ∗ ⌜x.unknownFields'.len = W64 0⌝ ∗
    ⌜sint.Z x.S' = r.s ∧ x.ClientBatchesNotFound' = r.notFound⌝ ∗
    repOpt repRRProp x.F' .discard r.f ∗ repOpt repRRProp x.M' .discard r.m)

instance rrRecv_persistent (l : Loc) (r : RR) : Persistent (rrRecv (GF := GF) l r) := by
  unfold rrRecv; infer_instance

/-- **A `*RecorderResponse` at `l` holding `r`, the whole struct read-only** (persistent): what the
proposer keeps of a reply nothing stores into after (neither the program nor protobuf), so that it can
copy it (`*r`, a load of `l ↦□ x`). -/
def repRRc (l : Loc) (r : RR) : IProp GF :=
  iprop(∃ x : RecorderResponse, l ↦□ x ∗ ⌜x.unknownFields'.len = W64 0⌝ ∗
    ⌜sint.Z x.S' = r.s ∧ x.ClientBatchesNotFound' = r.notFound⌝ ∗
    repOpt repRRProp x.F' .discard r.f ∗ repOpt repRRProp x.M' .discard r.m)

instance repRRc_persistent (l : Loc) (r : RR) : Persistent (repRRc (GF := GF) l r) := by
  unfold repRRc; infer_instance

/-- **The copy**: a decoded reply whose runtime fields the caller owns becomes a read-only whole
struct (the runtime fields persisted with the others). -/
theorem rrRecv_copy (l : Loc) (r : RR) :
    rrRecv (GF := GF) l r ∗ rrRtOwn l ⊢ |==> repRRc l r := by
  unfold rrRecv rrRtOwn
  iintro ⟨⟨%x, Hf, %Hu, %Hs, #HF, #HM⟩, ⟨%st, %sc, Hst, Hsc, -⟩⟩
  unfold fieldsRR
  iNamed Hf
  ipersist Hst; ipersist Hsc
  imodintro
  unfold repRRc
  iexists (RecorderResponse.mk st sc x.unknownFields' x.S' x.F' x.M' x.ClientBatchesNotFound')
  isplitl [unknownFields S F M ClientBatchesNotFound]
  · iapply typedPointsto_combine _ _ _ Hl_nn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
    isplitr
    · iexact Hst
    iexact Hsc
  iframe #
  ipureintro; exact ⟨Hu, Hs⟩

/-- An owned optional proposal, shared. -/
theorem repOptRRProp_share (E : CoPset) (l : Loc) (o : Option RRProp) :
    repOpt (GF := GF) repRRProp l (DFrac.own 1) o ⊢ |={E}=> repOpt repRRProp l .discard o := by
  cases o with
  | none => unfold repOpt; iintro H; iexact H
  | some p =>
    unfold repOpt repRRProp
    iintro ⟨%y, Hy, %Hu, %Hf, Hids⟩
    imod ptRRProp_persist E _ _ _ $$ Hy with #Hy
    imod ownSlice_persist _ _ _ $$ Hids with #Hids
    imodintro
    iexists y
    iframe #
    ipureintro; exact ⟨Hu, Hf⟩

/-- **An owned reply, made read-only** (the old route's stub, whose reply is owned). -/
theorem repRR_own_copy (E : CoPset) (l : Loc) (r : RR) :
    repRR (GF := GF) l (DFrac.own 1) r ⊢ |={E}=> repRRc l r := by
  unfold repRR
  simp only [ptRR_own]
  iintro ⟨%x, ⟨Hx, -⟩, %Hu, %Hs, HF, HM⟩
  imod repOptRRProp_share E _ _ $$ HF with #HF
  imod repOptRRProp_share E _ _ $$ HM with #HM
  ipersist Hx
  imodintro
  unfold repRRc
  iexists x
  iframe #
  ipureintro; exact ⟨Hu, Hs⟩

section sat
variable [package_sem : raxos.replica.src.Assumptions]

theorem treeWp_pmSingle (m : GoString) (Φ : val → IProp GF) :
    (∀ p : Loc, (⌜True⌝ -∗ repPMSingle p .discard m) -∗ Φ #p) ⊢ treeWp (pmSingleTree m) Φ := by
  iintro H
  unfold pmSingleTree
  iapply (treeWp_ptr_fupd (V := ProposerMessage_ClientBatch_SingleMessage))
  simp only [treeWp, treeWpL]
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %p Hp
  imod ptPMSingle_share ⊤ p _ (Or.inl rfl) $$ Hp with #Hp
  imodintro
  iapply H
  iintro -
  unfold repPMSingle
  iexists _
  iframe Hp
  ipureintro; exact ⟨rfl, rfl⟩

theorem treeWp_pmBatch (b : Batch) (Φ : val → IProp GF) :
    (∀ p : Loc, (⌜batchIn b⌝ -∗ repPMBatch p .discard b) -∗ Φ #p) ⊢ treeWp (pmBatchTree b) Φ := by
  iintro H
  unfold pmBatchTree
  iapply (treeWp_ptr_fupd (V := ProposerMessage_ClientBatch))
  simp only [treeWp, treeWpL, isPanic_intoVal]
  isplitr
  · ipureintro; trivial
  iapply (treeWp_sliceMap (V := Loc) pmSingleTree
    (fun s p => iprop(⌜True⌝ -∗ repPMSingle (GF := GF) p .discard s)) (fun a Φ => treeWp_pmSingle a Φ))
  iintro %ps %sl %Hps Hs Hsl -
  isplitr
  · ipureintro; exact isPanic_intoVal sl
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %p Hp
  imod ptPMBatch_share ⊤ p _ (Or.inl rfl) $$ Hp with #Hp
  imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
  ihave Hl := repList_of_sepL2 repPMSingle .discard (fun _ => True) b.cmds ps (fun _ _ => trivial) $$ Hs
  imodintro
  iapply H
  iintro %hb
  unfold repPMBatch
  iexists _, ps
  iframe Hp Hsl Hl
  isplitr
  · ipureintro; rfl
  ipureintro; exact ⟨sintZ_W64 _ hb, rfl⟩

theorem treeWp_pmSlot (d : DSlot) (Φ : val → IProp GF) :
    (∀ p : Loc, (⌜dslotIn d⌝ -∗ repPMSlot p .discard d) -∗ Φ #p) ⊢ treeWp (pmSlotTree d) Φ := by
  iintro H
  unfold pmSlotTree
  iapply (treeWp_ptr_fupd (V := ProposerMessage_DecidedSlot))
  simp only [treeWp, treeWpL, isPanic_intoVal]
  isplitr
  · ipureintro; trivial
  iapply treeWp_bytes
  iintro %isl %Hisl Hisl -
  isplitr
  · ipureintro; exact isPanic_intoVal isl
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %p Hp
  imod ptPMSlot_share ⊤ p _ (Or.inl rfl) $$ Hp with #Hp
  imod ownSlice_persist _ _ _ $$ Hisl with #Hisl
  imodintro
  iapply H
  iintro %hd
  unfold repPMSlot
  iexists _
  iframe Hp Hisl
  isplitr
  · ipureintro; rfl
  ipureintro; exact ⟨sintZ_W64 _ hd.1, sintZ_W64 _ hd.2⟩

theorem treeWp_prop (p : Prop') (Φ : val → IProp GF) :
    (∀ l : Loc, (⌜propIn p⌝ -∗ repProp l .discard p) -∗ Φ #l) ⊢ treeWp (propTree p) Φ := by
  iintro H
  unfold propTree
  iapply (treeWp_ptr_fupd (V := ProposerMessage_Proposal))
  simp only [treeWp, treeWpL, isPanic_intoVal]
  isplitr
  · ipureintro; trivial
  isplitr
  · ipureintro; trivial
  isplitr
  · ipureintro; trivial
  iapply treeWp_bytes
  iintro %isl %Hisl Hisl -
  isplitr
  · ipureintro; exact isPanic_intoVal isl
  iapply (treeWp_sliceMap (V := Loc) pmBatchTree
    (fun b q => iprop(⌜batchIn b⌝ -∗ repPMBatch (GF := GF) q .discard b)) (fun a Φ => treeWp_pmBatch a Φ))
  iintro %bps %bsl %Hbps Hbs Hbsl -
  isplitr
  · ipureintro; exact isPanic_intoVal bsl
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %q Hq
  imod ptProp_share ⊤ q _ (Or.inl rfl) $$ Hq with #Hq
  imod ownSlice_persist _ _ _ $$ Hisl with #Hisl
  imod ownSlice_persist _ _ _ $$ Hbsl with #Hbsl
  imodintro
  iapply H
  iintro %hp
  ihave Hl := repList_of_sepL2 repPMBatch .discard batchIn p.batches bps hp.2.2.2 $$ Hbs
  unfold repProp
  iexists _, bps
  iframe Hq Hisl Hbsl Hl
  isplitr
  · ipureintro; rfl
  ipureintro; exact ⟨sintZ_W64 _ hp.1, sintZ_W64 _ hp.2.1, sintZ_W64 _ hp.2.2.1⟩

/-- An optional proposal's store. -/
theorem treeWp_propOpt (o : Option Prop') (Φ : val → IProp GF) :
    (∀ l : Loc, (⌜∀ p, o = some p → propIn p⌝ -∗
        match o with | none => iprop(⌜l = null⌝) | some p => repProp (GF := GF) l .discard p) -∗
      Φ #l) ⊢ treeWp (propOptTree o) Φ := by
  cases o with
  | none =>
    simp only [propOptTree, treeWp]
    iintro H
    iapply H
    iintro -
    ipureintro; rfl
  | some p =>
    simp only [propOptTree]
    iintro H
    iapply treeWp_prop
    iintro %l Hl
    iapply H
    iintro %h
    iapply Hl
    ipureintro; exact h p rfl

/-- **`ProposerMessage`'s store** (`ReqSat`'s last conjunct, for `φ` the size premise). -/
theorem pm_store (ls l : Loc) (m : PM) (φ : Prop) :
    pmSend (GF := GF) ls m ∗ ⌜φ⌝ ∗ l ↦ (zero_val ProposerMessage) ⊢
      WP (storeInto ProposerMessage.ty l (pmTree m))
        {{ _v, pmSend ls m ∗ repPM l .discard m ∗ iprop(True) }} := by
  iintro ⟨#Hs, -, Hl⟩
  ihave %Hin := pmSend_in ls m $$ Hs
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := ProposerMessage) (ty := ProposerMessage.ty) l
    (zero_val ProposerMessage))
  simp only [pmTree, treeWp, treeWpL, isPanic_intoVal]
  isplitr
  · ipureintro; trivial
  isplitr
  · ipureintro; trivial
  iapply treeWp_propOpt
  iintro %pl Hp
  isplitr
  · ipureintro; exact isPanic_intoVal pl
  try simp only [treeWp, treeWpL, isPanic_intoVal]
  isplitr
  · ipureintro; trivial
  iapply (treeWp_sliceMap (V := Loc) pmSlotTree
    (fun d q => iprop(⌜dslotIn d⌝ -∗ repPMSlot (GF := GF) q .discard d)) (fun a Φ => treeWp_pmSlot a Φ))
  iintro %sps %ssl %Hsps Hss Hssl -
  isplitr
  · ipureintro; exact isPanic_intoVal ssl
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  imod ptPM_share ⊤ l _ (Or.inl rfl) $$ Hl with #Hl
  imod ownSlice_persist _ _ _ $$ Hssl with #Hssl
  ihave Hsl := repList_of_sepL2 repPMSlot .discard dslotIn m.slots sps Hin.2.2.2.2 $$ Hss
  ihave Hp := Hp $$ %Hin.2.2.2.1
  imodintro
  iframe Hs
  isplitl
  · unfold repPM
    iexists _, sps
    iframe Hl Hssl Hsl Hp
    isplitr
    · ipureintro; rfl
    ipureintro; exact ⟨sintZ_W64 _ Hin.1, sintZ_W64 _ Hin.2.1, sintZ_W64 _ Hin.2.2.1⟩
  · itrivial

theorem treeWp_decSlot (d : DSlot) (Φ : val → IProp GF) :
    (∀ p : Loc, (⌜dslotIn d⌝ -∗ repDecSlot p .discard d) -∗ Φ #p) ⊢ treeWp (decSlotTree d) Φ := by
  iintro H
  unfold decSlotTree
  iapply (treeWp_ptr_fupd (V := Decisions_DecidedSlot))
  simp only [treeWp, treeWpL, isPanic_intoVal]
  isplitr
  · ipureintro; trivial
  iapply treeWp_bytes
  iintro %isl %Hisl Hisl -
  isplitr
  · ipureintro; exact isPanic_intoVal isl
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %p Hp
  imod ptDecSlot_share ⊤ p _ (Or.inl rfl) $$ Hp with #Hp
  imod ownSlice_persist _ _ _ $$ Hisl with #Hisl
  imodintro
  iapply H
  iintro %hd
  unfold repDecSlot
  iexists _
  iframe Hp Hisl
  isplitr
  · ipureintro; rfl
  ipureintro; exact ⟨sintZ_W64 _ hd.1, sintZ_W64 _ hd.2⟩

theorem treeWp_rrProp (p : RRProp) (Φ : val → IProp GF) :
    (∀ l : Loc, (⌜rrPropIn p⌝ -∗ repRRProp l .discard p) -∗ Φ #l) ⊢ treeWp (rrPropTree p) Φ := by
  iintro H
  unfold rrPropTree
  iapply (treeWp_ptr_fupd (V := RecorderResponse_Proposal))
  simp only [treeWp, treeWpL, isPanic_intoVal]
  isplitr
  · ipureintro; trivial
  isplitr
  · ipureintro; trivial
  isplitr
  · ipureintro; trivial
  iapply treeWp_bytes
  iintro %isl %Hisl Hisl -
  isplitr
  · ipureintro; exact isPanic_intoVal isl
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %q Hq
  imod ptRRProp_share ⊤ q _ (Or.inl rfl) $$ Hq with #Hq
  imod ownSlice_persist _ _ _ $$ Hisl with #Hisl
  imodintro
  iapply H
  iintro %hp
  unfold repRRProp
  iexists _
  iframe Hq Hisl
  isplitr
  · ipureintro; rfl
  ipureintro; exact ⟨sintZ_W64 _ hp.1, sintZ_W64 _ hp.2.1, sintZ_W64 _ hp.2.2⟩

/-- An optional recorder's proposal's store. -/
theorem treeWp_rrPropOpt (o : Option RRProp) (Φ : val → IProp GF) :
    (∀ l : Loc, (⌜∀ p, o = some p → rrPropIn p⌝ -∗ repOpt repRRProp (GF := GF) l .discard o) -∗
      Φ #l) ⊢ treeWp (rrPropOptTree o) Φ := by
  cases o with
  | none =>
    simp only [rrPropOptTree, treeWp]
    iintro H
    iapply H
    iintro -
    unfold repOpt
    ipureintro; rfl
  | some p =>
    simp only [rrPropOptTree]
    iintro H
    iapply treeWp_rrProp
    iintro %l Hl
    iapply H
    iintro %h
    unfold repOpt
    iapply Hl
    ipureintro; exact h p rfl

theorem treeWp_drSingle (m : GoString) (Φ : val → IProp GF) :
    (∀ p : Loc, (⌜True⌝ -∗ repDRSingle p .discard m) -∗ Φ #p) ⊢ treeWp (drSingleTree m) Φ := by
  iintro H
  unfold drSingleTree
  iapply (treeWp_ptr_fupd (V := DecideResponse_ClientBatch_SingleMessage))
  simp only [treeWp, treeWpL]
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %p Hp
  imod ptDRSingle_share ⊤ p _ (Or.inl rfl) $$ Hp with #Hp
  imodintro
  iapply H
  iintro -
  unfold repDRSingle
  iexists _
  iframe Hp
  ipureintro; exact ⟨rfl, rfl⟩

theorem treeWp_drBatch (b : Batch) (Φ : val → IProp GF) :
    (∀ p : Loc, (⌜batchIn b⌝ -∗ repDRBatch p .discard b) -∗ Φ #p) ⊢ treeWp (drBatchTree b) Φ := by
  iintro H
  unfold drBatchTree
  iapply (treeWp_ptr_fupd (V := DecideResponse_ClientBatch))
  simp only [treeWp, treeWpL, isPanic_intoVal]
  isplitr
  · ipureintro; trivial
  iapply (treeWp_sliceMap (V := Loc) drSingleTree
    (fun s p => iprop(⌜True⌝ -∗ repDRSingle (GF := GF) p .discard s)) (fun a Φ => treeWp_drSingle a Φ))
  iintro %ps %sl %Hps Hs Hsl -
  isplitr
  · ipureintro; exact isPanic_intoVal sl
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %p Hp
  imod ptDRBatch_share ⊤ p _ (Or.inl rfl) $$ Hp with #Hp
  imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
  ihave Hl := repList_of_sepL2 repDRSingle .discard (fun _ => True) b.cmds ps (fun _ _ => trivial) $$ Hs
  imodintro
  iapply H
  iintro %hb
  unfold repDRBatch
  iexists _, ps
  iframe Hp Hsl Hl
  isplitr
  · ipureintro; rfl
  ipureintro; exact ⟨sintZ_W64 _ hb, rfl⟩

/-- **`DecideRequest`'s store** (`ReqSat`'s last conjunct). -/
theorem dReq_store (ls l : Loc) (ids : List GoString) (φ : Prop) :
    dReqSend (GF := GF) ls ids ∗ ⌜φ⌝ ∗ l ↦ (zero_val DecideRequest) ⊢
      WP (storeInto DecideRequest.ty l (dReqTree ids))
        {{ _v, dReqSend ls ids ∗ repDReq l .discard ids ∗ iprop(True) }} := by
  iintro ⟨#Hs, -, Hl⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := DecideRequest) (ty := DecideRequest.ty) l (zero_val DecideRequest))
  simp only [dReqTree, treeWp, treeWpL]
  iapply treeWp_bytes
  iintro %isl %Hisl Hisl -
  isplitr
  · ipureintro; exact isPanic_intoVal isl
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  imod ptDReq_share ⊤ l _ (Or.inl rfl) $$ Hl with #Hl
  imod ownSlice_persist _ _ _ $$ Hisl with #Hisl
  imodintro
  iframe Hs
  isplitl
  · unfold repDReq
    iexists _
    iframe Hl Hisl
    ipureintro; rfl
  · itrivial

/-- **`Decisions`' store** (`ReqSat`'s last conjunct). -/
theorem decs_store (ls l : Loc) (ds : List DSlot) (φ : Prop) :
    decsSend (GF := GF) ls ds ∗ ⌜φ⌝ ∗ l ↦ (zero_val Decisions) ⊢
      WP (storeInto Decisions.ty l (decsTree ds))
        {{ _v, decsSend ls ds ∗ repDecs l .discard ds ∗ iprop(True) }} := by
  iintro ⟨#Hs, -, Hl⟩
  ihave %Hin := decsSend_in ls ds $$ Hs
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := Decisions) (ty := Decisions.ty) l (zero_val Decisions))
  simp only [decsTree, treeWp, treeWpL]
  iapply (treeWp_sliceMap (V := Loc) decSlotTree
    (fun d q => iprop(⌜dslotIn d⌝ -∗ repDecSlot (GF := GF) q .discard d)) (fun a Φ => treeWp_decSlot a Φ))
  iintro %sps %ssl %Hsps Hss Hssl -
  isplitr
  · ipureintro; exact isPanic_intoVal ssl
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  imod ptDecs_share ⊤ l _ (Or.inl rfl) $$ Hl with #Hl
  imod ownSlice_persist _ _ _ $$ Hssl with #Hssl
  ihave Hsl := repList_of_sepL2 repDecSlot .discard dslotIn ds sps Hin $$ Hss
  imodintro
  iframe Hs
  isplitl
  · unfold repDecs
    iexists _, sps
    iframe Hl Hssl Hsl
    ipureintro; rfl
  · itrivial

/-- **`RecorderResponse`'s store** (`RepSat`'s last conjunct): the program's fields read-only
(`rrRecv`), the runtime fields owned (`rrRtOwn`). -/
theorem rr_store (ls l : Loc) (r : RR) :
    rrSend (GF := GF) ls r ∗ (∃ v : RecorderResponse, l ↦ v) ⊢
      WP (storeInto RecorderResponse.ty l (rrTree r)) {{ _v, rrSend ls r ∗ rrRecv l r ∗ rrRtOwn l }} := by
  iintro ⟨#Hs, ⟨%x0, Hl⟩⟩
  ihave %Hin := rrSend_in ls r $$ Hs
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := RecorderResponse) (ty := RecorderResponse.ty) l x0)
  simp only [rrTree, treeWp, treeWpL, isPanic_intoVal]
  isplitr
  · ipureintro; trivial
  iapply treeWp_rrPropOpt
  iintro %fl Hf
  isplitr
  · ipureintro; exact isPanic_intoVal fl
  iapply treeWp_rrPropOpt
  iintro %ml Hm
  isplitr
  · ipureintro; exact isPanic_intoVal ml
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  iStructNamed Hl
  ipersist unknownFields; ipersist S; ipersist F; ipersist M; ipersist ClientBatchesNotFound
  ihave Hf := Hf $$ %Hin.2.1
  ihave Hm := Hm $$ %Hin.2.2
  imodintro
  iframe Hs
  isplitl [Hf Hm]
  · unfold rrRecv
    iexists (RecorderResponse.mk (zero_val _) (W32 0) slice.nil (W64 r.s) fl ml r.notFound)
    iframe Hf Hm
    unfold fieldsRR
    iframe #
    isplitr
    · ipureintro; exact Hnn
    isplitr
    · ipureintro; rfl
    ipureintro; exact ⟨sintZ_W64 _ Hin.1, rfl⟩
  · unfold rrRtOwn
    iexists _, _
    iframe state sizeCache
    ipureintro; exact Or.inl rfl

/-- **`DecideResponse`'s store** (`RepSat`'s last conjunct, in `repSat_of_recvOwn_true`'s form). -/
theorem dResp_store (ls l : Loc) (bs : List Batch) :
    dRespSend (GF := GF) ls bs ∗ (∃ v : DecideResponse, l ↦ v) ⊢
      WP (storeInto DecideResponse.ty l (dRespTree bs)) {{ _v, dRespSend ls bs ∗ repDResp l .discard bs }} := by
  iintro ⟨#Hs, ⟨%x0, Hl⟩⟩
  ihave %Hin := dRespSend_in ls bs $$ Hs
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := DecideResponse) (ty := DecideResponse.ty) l x0)
  simp only [dRespTree, treeWp, treeWpL]
  iapply (treeWp_sliceMap (V := Loc) drBatchTree
    (fun b q => iprop(⌜batchIn b⌝ -∗ repDRBatch (GF := GF) q .discard b)) (fun a Φ => treeWp_drBatch a Φ))
  iintro %bps %bsl %Hbps Hbs Hbsl -
  isplitr
  · ipureintro; exact isPanic_intoVal bsl
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  imod ptDResp_share ⊤ l _ (Or.inl rfl) $$ Hl with #Hl
  imod ownSlice_persist _ _ _ $$ Hbsl with #Hbsl
  ihave Hsl := repList_of_sepL2 repDRBatch .discard batchIn bs bps Hin $$ Hbs
  imodintro
  iframe Hs
  unfold repDResp
  iexists _, bps
  iframe Hl Hbsl Hsl
  ipureintro; rfl

/-- **`Empty`'s store** (`RepSat`'s last conjunct, in `repSat_of_recvOwn_true`'s form). -/
theorem empty_store (ls l : Loc) (u : Unit) :
    emptySend (GF := GF) ls ∗ (∃ v : raxos.replica.src.Empty, l ↦ v) ⊢
      WP (storeInto Empty.ty l (emptyTree u)) {{ _v, emptySend ls ∗ repEmpty l .discard }} := by
  iintro ⟨#Hs, ⟨%x0, Hl⟩⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := raxos.replica.src.Empty) (ty := Empty.ty) l x0)
  simp only [emptyTree, treeWp, treeWpL]
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  imod ptEmpty_share ⊤ l _ (Or.inl rfl) $$ Hl with #Hl
  imodintro
  iframe Hs
  unfold repEmpty
  iexists _
  iframe Hl
  ipureintro; rfl

end sat

end defs

end Perennial.raxos.msg

/-
**The six messages of QuePaxa's `Consensus` gRPC service: their models' data** (`raxos/replica/src`,
`consensus.proto`), without grpc: each type's model `M` (`Msg.lean`'s pure value: `PM`, `List GoString`, `List DSlot`,
`RR`, `List Batch`, `Unit`) countable, and its `tree` (`*Tree`), what a decode into its blank struct stores. The
message models themselves are in the `*Codec.lean` files (`PerTypeConsensus.lean`).
-/
module

public import Proof.google_golang_org.protobuf.proto.Store
public import QuePaxa.Proof.raxos.Msg

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial.raxos.msg

open Iris Iris.BI Perennial.EtcdGrove
open Perennial.raxos.pure (Batch)
open raxos.replica.src

/-! ## The models: countable -/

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
variable [GooseExts] [GooseSemantics] [GooseInterp]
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

/-! ## Lists of representations -/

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

end defs

end Perennial.raxos.msg

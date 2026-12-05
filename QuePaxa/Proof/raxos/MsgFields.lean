/-
**Field loads through a message's program fields** (`fields*`, Msg.lean), for the consensus messages: the
`Access` instances of the `pt*_access_load_*` (their shared case) for `fields* l dq v` itself, so that a
consumer holding a message's fields without QuePaxa's runtime invariant (the `rep*F` views of
`replica/src/ConsensusCodecRep.lean`, what the grpc models' interface laws give: #81 step S-B) loads them as
it did through `pt* l .discard v`.
-/
module

public import QuePaxa.Proof.raxos.Msg

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial.raxos.msg

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section fields
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

instance (priority := high) fieldsPMSingle_access_load_unknownFields (l : Loc) (v : raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage go!"unknownFields" l) v.unknownFields' dq) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage go!"unknownFields" l) v.unknownFields' dq) (fieldsPMSingle l dq v) (fieldsPMSingle l dq v) where
  access := by
    unfold fieldsPMSingle
    iintro H
    iNamed H
    iframe unknownFields
    iintro unknownFields
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsPMSingle_access_load_Message (l : Loc) (v : raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage go!"Message" l) v.Message' dq) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage go!"Message" l) v.Message' dq) (fieldsPMSingle l dq v) (fieldsPMSingle l dq v) where
  access := by
    unfold fieldsPMSingle
    iintro H
    iNamed H
    iframe Message
    iintro Message
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsPMBatch_access_load_unknownFields (l : Loc) (v : raxos.replica.src.ProposerMessage_ClientBatch) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage_ClientBatch go!"unknownFields" l) v.unknownFields' dq) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage_ClientBatch go!"unknownFields" l) v.unknownFields' dq) (fieldsPMBatch l dq v) (fieldsPMBatch l dq v) where
  access := by
    unfold fieldsPMBatch
    iintro H
    iNamed H
    iframe unknownFields
    iintro unknownFields
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsPMBatch_access_load_Sender (l : Loc) (v : raxos.replica.src.ProposerMessage_ClientBatch) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage_ClientBatch go!"Sender" l) v.Sender' dq) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage_ClientBatch go!"Sender" l) v.Sender' dq) (fieldsPMBatch l dq v) (fieldsPMBatch l dq v) where
  access := by
    unfold fieldsPMBatch
    iintro H
    iNamed H
    iframe Sender
    iintro Sender
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsPMBatch_access_load_Messages (l : Loc) (v : raxos.replica.src.ProposerMessage_ClientBatch) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage_ClientBatch go!"Messages" l) v.Messages' dq) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage_ClientBatch go!"Messages" l) v.Messages' dq) (fieldsPMBatch l dq v) (fieldsPMBatch l dq v) where
  access := by
    unfold fieldsPMBatch
    iintro H
    iNamed H
    iframe Messages
    iintro Messages
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsPMBatch_access_load_Id (l : Loc) (v : raxos.replica.src.ProposerMessage_ClientBatch) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage_ClientBatch go!"Id" l) v.Id' dq) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage_ClientBatch go!"Id" l) v.Id' dq) (fieldsPMBatch l dq v) (fieldsPMBatch l dq v) where
  access := by
    unfold fieldsPMBatch
    iintro H
    iNamed H
    iframe Id
    iintro Id
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsPMSlot_access_load_unknownFields (l : Loc) (v : raxos.replica.src.ProposerMessage_DecidedSlot) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage_DecidedSlot go!"unknownFields" l) v.unknownFields' dq) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage_DecidedSlot go!"unknownFields" l) v.unknownFields' dq) (fieldsPMSlot l dq v) (fieldsPMSlot l dq v) where
  access := by
    unfold fieldsPMSlot
    iintro H
    iNamed H
    iframe unknownFields
    iintro unknownFields
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsPMSlot_access_load_Index (l : Loc) (v : raxos.replica.src.ProposerMessage_DecidedSlot) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage_DecidedSlot go!"Index" l) v.Index' dq) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage_DecidedSlot go!"Index" l) v.Index' dq) (fieldsPMSlot l dq v) (fieldsPMSlot l dq v) where
  access := by
    unfold fieldsPMSlot
    iintro H
    iNamed H
    iframe Index
    iintro Index
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsPMSlot_access_load_Ids (l : Loc) (v : raxos.replica.src.ProposerMessage_DecidedSlot) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage_DecidedSlot go!"Ids" l) v.Ids' dq) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage_DecidedSlot go!"Ids" l) v.Ids' dq) (fieldsPMSlot l dq v) (fieldsPMSlot l dq v) where
  access := by
    unfold fieldsPMSlot
    iintro H
    iNamed H
    iframe Ids
    iintro Ids
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsPMSlot_access_load_Proposer (l : Loc) (v : raxos.replica.src.ProposerMessage_DecidedSlot) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage_DecidedSlot go!"Proposer" l) v.Proposer' dq) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage_DecidedSlot go!"Proposer" l) v.Proposer' dq) (fieldsPMSlot l dq v) (fieldsPMSlot l dq v) where
  access := by
    unfold fieldsPMSlot
    iintro H
    iNamed H
    iframe Proposer
    iintro Proposer
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsProp_access_load_unknownFields (l : Loc) (v : raxos.replica.src.ProposerMessage_Proposal) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage_Proposal go!"unknownFields" l) v.unknownFields' dq) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage_Proposal go!"unknownFields" l) v.unknownFields' dq) (fieldsProp l dq v) (fieldsProp l dq v) where
  access := by
    unfold fieldsProp
    iintro H
    iNamed H
    iframe unknownFields
    iintro unknownFields
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsProp_access_load_Priority (l : Loc) (v : raxos.replica.src.ProposerMessage_Proposal) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage_Proposal go!"Priority" l) v.Priority' dq) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage_Proposal go!"Priority" l) v.Priority' dq) (fieldsProp l dq v) (fieldsProp l dq v) where
  access := by
    unfold fieldsProp
    iintro H
    iNamed H
    iframe Priority
    iintro Priority
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsProp_access_load_ProposerId (l : Loc) (v : raxos.replica.src.ProposerMessage_Proposal) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage_Proposal go!"ProposerId" l) v.ProposerId' dq) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage_Proposal go!"ProposerId" l) v.ProposerId' dq) (fieldsProp l dq v) (fieldsProp l dq v) where
  access := by
    unfold fieldsProp
    iintro H
    iNamed H
    iframe ProposerId
    iintro ProposerId
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsProp_access_load_ThreadId (l : Loc) (v : raxos.replica.src.ProposerMessage_Proposal) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage_Proposal go!"ThreadId" l) v.ThreadId' dq) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage_Proposal go!"ThreadId" l) v.ThreadId' dq) (fieldsProp l dq v) (fieldsProp l dq v) where
  access := by
    unfold fieldsProp
    iintro H
    iNamed H
    iframe ThreadId
    iintro ThreadId
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsProp_access_load_Ids (l : Loc) (v : raxos.replica.src.ProposerMessage_Proposal) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage_Proposal go!"Ids" l) v.Ids' dq) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage_Proposal go!"Ids" l) v.Ids' dq) (fieldsProp l dq v) (fieldsProp l dq v) where
  access := by
    unfold fieldsProp
    iintro H
    iNamed H
    iframe Ids
    iintro Ids
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsProp_access_load_ClientBatches (l : Loc) (v : raxos.replica.src.ProposerMessage_Proposal) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage_Proposal go!"ClientBatches" l) v.ClientBatches' dq) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage_Proposal go!"ClientBatches" l) v.ClientBatches' dq) (fieldsProp l dq v) (fieldsProp l dq v) where
  access := by
    unfold fieldsProp
    iintro H
    iNamed H
    iframe ClientBatches
    iintro ClientBatches
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsPM_access_load_unknownFields (l : Loc) (v : raxos.replica.src.ProposerMessage) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage go!"unknownFields" l) v.unknownFields' dq) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage go!"unknownFields" l) v.unknownFields' dq) (fieldsPM l dq v) (fieldsPM l dq v) where
  access := by
    unfold fieldsPM
    iintro H
    iNamed H
    iframe unknownFields
    iintro unknownFields
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsPM_access_load_Sender (l : Loc) (v : raxos.replica.src.ProposerMessage) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage go!"Sender" l) v.Sender' dq) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage go!"Sender" l) v.Sender' dq) (fieldsPM l dq v) (fieldsPM l dq v) where
  access := by
    unfold fieldsPM
    iintro H
    iNamed H
    iframe Sender
    iintro Sender
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsPM_access_load_Index (l : Loc) (v : raxos.replica.src.ProposerMessage) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage go!"Index" l) v.Index' dq) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage go!"Index" l) v.Index' dq) (fieldsPM l dq v) (fieldsPM l dq v) where
  access := by
    unfold fieldsPM
    iintro H
    iNamed H
    iframe Index
    iintro Index
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsPM_access_load_P (l : Loc) (v : raxos.replica.src.ProposerMessage) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage go!"P" l) v.P' dq) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage go!"P" l) v.P' dq) (fieldsPM l dq v) (fieldsPM l dq v) where
  access := by
    unfold fieldsPM
    iintro H
    iNamed H
    iframe P
    iintro P
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsPM_access_load_S (l : Loc) (v : raxos.replica.src.ProposerMessage) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage go!"S" l) v.S' dq) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage go!"S" l) v.S' dq) (fieldsPM l dq v) (fieldsPM l dq v) where
  access := by
    unfold fieldsPM
    iintro H
    iNamed H
    iframe S
    iintro S
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsPM_access_load_DecidedSlots (l : Loc) (v : raxos.replica.src.ProposerMessage) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage go!"DecidedSlots" l) v.DecidedSlots' dq) (typedPointsto (structFieldRef raxos.replica.src.ProposerMessage go!"DecidedSlots" l) v.DecidedSlots' dq) (fieldsPM l dq v) (fieldsPM l dq v) where
  access := by
    unfold fieldsPM
    iintro H
    iNamed H
    iframe DecidedSlots
    iintro DecidedSlots
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsRRProp_access_load_unknownFields (l : Loc) (v : raxos.replica.src.RecorderResponse_Proposal) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.RecorderResponse_Proposal go!"unknownFields" l) v.unknownFields' dq) (typedPointsto (structFieldRef raxos.replica.src.RecorderResponse_Proposal go!"unknownFields" l) v.unknownFields' dq) (fieldsRRProp l dq v) (fieldsRRProp l dq v) where
  access := by
    unfold fieldsRRProp
    iintro H
    iNamed H
    iframe unknownFields
    iintro unknownFields
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsRRProp_access_load_Priority (l : Loc) (v : raxos.replica.src.RecorderResponse_Proposal) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.RecorderResponse_Proposal go!"Priority" l) v.Priority' dq) (typedPointsto (structFieldRef raxos.replica.src.RecorderResponse_Proposal go!"Priority" l) v.Priority' dq) (fieldsRRProp l dq v) (fieldsRRProp l dq v) where
  access := by
    unfold fieldsRRProp
    iintro H
    iNamed H
    iframe Priority
    iintro Priority
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsRRProp_access_load_ProposerId (l : Loc) (v : raxos.replica.src.RecorderResponse_Proposal) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.RecorderResponse_Proposal go!"ProposerId" l) v.ProposerId' dq) (typedPointsto (structFieldRef raxos.replica.src.RecorderResponse_Proposal go!"ProposerId" l) v.ProposerId' dq) (fieldsRRProp l dq v) (fieldsRRProp l dq v) where
  access := by
    unfold fieldsRRProp
    iintro H
    iNamed H
    iframe ProposerId
    iintro ProposerId
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsRRProp_access_load_ThreadId (l : Loc) (v : raxos.replica.src.RecorderResponse_Proposal) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.RecorderResponse_Proposal go!"ThreadId" l) v.ThreadId' dq) (typedPointsto (structFieldRef raxos.replica.src.RecorderResponse_Proposal go!"ThreadId" l) v.ThreadId' dq) (fieldsRRProp l dq v) (fieldsRRProp l dq v) where
  access := by
    unfold fieldsRRProp
    iintro H
    iNamed H
    iframe ThreadId
    iintro ThreadId
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsRRProp_access_load_Ids (l : Loc) (v : raxos.replica.src.RecorderResponse_Proposal) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.RecorderResponse_Proposal go!"Ids" l) v.Ids' dq) (typedPointsto (structFieldRef raxos.replica.src.RecorderResponse_Proposal go!"Ids" l) v.Ids' dq) (fieldsRRProp l dq v) (fieldsRRProp l dq v) where
  access := by
    unfold fieldsRRProp
    iintro H
    iNamed H
    iframe Ids
    iintro Ids
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsDReq_access_load_unknownFields (l : Loc) (v : raxos.replica.src.DecideRequest) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.DecideRequest go!"unknownFields" l) v.unknownFields' dq) (typedPointsto (structFieldRef raxos.replica.src.DecideRequest go!"unknownFields" l) v.unknownFields' dq) (fieldsDReq l dq v) (fieldsDReq l dq v) where
  access := by
    unfold fieldsDReq
    iintro H
    iNamed H
    iframe unknownFields
    iintro unknownFields
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsDReq_access_load_Ids (l : Loc) (v : raxos.replica.src.DecideRequest) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.DecideRequest go!"Ids" l) v.Ids' dq) (typedPointsto (structFieldRef raxos.replica.src.DecideRequest go!"Ids" l) v.Ids' dq) (fieldsDReq l dq v) (fieldsDReq l dq v) where
  access := by
    unfold fieldsDReq
    iintro H
    iNamed H
    iframe Ids
    iintro Ids
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsDRSingle_access_load_unknownFields (l : Loc) (v : raxos.replica.src.DecideResponse_ClientBatch_SingleMessage) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.DecideResponse_ClientBatch_SingleMessage go!"unknownFields" l) v.unknownFields' dq) (typedPointsto (structFieldRef raxos.replica.src.DecideResponse_ClientBatch_SingleMessage go!"unknownFields" l) v.unknownFields' dq) (fieldsDRSingle l dq v) (fieldsDRSingle l dq v) where
  access := by
    unfold fieldsDRSingle
    iintro H
    iNamed H
    iframe unknownFields
    iintro unknownFields
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsDRSingle_access_load_Message (l : Loc) (v : raxos.replica.src.DecideResponse_ClientBatch_SingleMessage) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.DecideResponse_ClientBatch_SingleMessage go!"Message" l) v.Message' dq) (typedPointsto (structFieldRef raxos.replica.src.DecideResponse_ClientBatch_SingleMessage go!"Message" l) v.Message' dq) (fieldsDRSingle l dq v) (fieldsDRSingle l dq v) where
  access := by
    unfold fieldsDRSingle
    iintro H
    iNamed H
    iframe Message
    iintro Message
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsDRBatch_access_load_unknownFields (l : Loc) (v : raxos.replica.src.DecideResponse_ClientBatch) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.DecideResponse_ClientBatch go!"unknownFields" l) v.unknownFields' dq) (typedPointsto (structFieldRef raxos.replica.src.DecideResponse_ClientBatch go!"unknownFields" l) v.unknownFields' dq) (fieldsDRBatch l dq v) (fieldsDRBatch l dq v) where
  access := by
    unfold fieldsDRBatch
    iintro H
    iNamed H
    iframe unknownFields
    iintro unknownFields
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsDRBatch_access_load_Sender (l : Loc) (v : raxos.replica.src.DecideResponse_ClientBatch) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.DecideResponse_ClientBatch go!"Sender" l) v.Sender' dq) (typedPointsto (structFieldRef raxos.replica.src.DecideResponse_ClientBatch go!"Sender" l) v.Sender' dq) (fieldsDRBatch l dq v) (fieldsDRBatch l dq v) where
  access := by
    unfold fieldsDRBatch
    iintro H
    iNamed H
    iframe Sender
    iintro Sender
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsDRBatch_access_load_Messages (l : Loc) (v : raxos.replica.src.DecideResponse_ClientBatch) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.DecideResponse_ClientBatch go!"Messages" l) v.Messages' dq) (typedPointsto (structFieldRef raxos.replica.src.DecideResponse_ClientBatch go!"Messages" l) v.Messages' dq) (fieldsDRBatch l dq v) (fieldsDRBatch l dq v) where
  access := by
    unfold fieldsDRBatch
    iintro H
    iNamed H
    iframe Messages
    iintro Messages
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsDRBatch_access_load_Id (l : Loc) (v : raxos.replica.src.DecideResponse_ClientBatch) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.DecideResponse_ClientBatch go!"Id" l) v.Id' dq) (typedPointsto (structFieldRef raxos.replica.src.DecideResponse_ClientBatch go!"Id" l) v.Id' dq) (fieldsDRBatch l dq v) (fieldsDRBatch l dq v) where
  access := by
    unfold fieldsDRBatch
    iintro H
    iNamed H
    iframe Id
    iintro Id
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsDResp_access_load_unknownFields (l : Loc) (v : raxos.replica.src.DecideResponse) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.DecideResponse go!"unknownFields" l) v.unknownFields' dq) (typedPointsto (structFieldRef raxos.replica.src.DecideResponse go!"unknownFields" l) v.unknownFields' dq) (fieldsDResp l dq v) (fieldsDResp l dq v) where
  access := by
    unfold fieldsDResp
    iintro H
    iNamed H
    iframe unknownFields
    iintro unknownFields
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsDResp_access_load_ClientBatches (l : Loc) (v : raxos.replica.src.DecideResponse) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.DecideResponse go!"ClientBatches" l) v.ClientBatches' dq) (typedPointsto (structFieldRef raxos.replica.src.DecideResponse go!"ClientBatches" l) v.ClientBatches' dq) (fieldsDResp l dq v) (fieldsDResp l dq v) where
  access := by
    unfold fieldsDResp
    iintro H
    iNamed H
    iframe ClientBatches
    iintro ClientBatches
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsDecSlot_access_load_unknownFields (l : Loc) (v : raxos.replica.src.Decisions_DecidedSlot) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.Decisions_DecidedSlot go!"unknownFields" l) v.unknownFields' dq) (typedPointsto (structFieldRef raxos.replica.src.Decisions_DecidedSlot go!"unknownFields" l) v.unknownFields' dq) (fieldsDecSlot l dq v) (fieldsDecSlot l dq v) where
  access := by
    unfold fieldsDecSlot
    iintro H
    iNamed H
    iframe unknownFields
    iintro unknownFields
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsDecSlot_access_load_Index (l : Loc) (v : raxos.replica.src.Decisions_DecidedSlot) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.Decisions_DecidedSlot go!"Index" l) v.Index' dq) (typedPointsto (structFieldRef raxos.replica.src.Decisions_DecidedSlot go!"Index" l) v.Index' dq) (fieldsDecSlot l dq v) (fieldsDecSlot l dq v) where
  access := by
    unfold fieldsDecSlot
    iintro H
    iNamed H
    iframe Index
    iintro Index
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsDecSlot_access_load_Ids (l : Loc) (v : raxos.replica.src.Decisions_DecidedSlot) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.Decisions_DecidedSlot go!"Ids" l) v.Ids' dq) (typedPointsto (structFieldRef raxos.replica.src.Decisions_DecidedSlot go!"Ids" l) v.Ids' dq) (fieldsDecSlot l dq v) (fieldsDecSlot l dq v) where
  access := by
    unfold fieldsDecSlot
    iintro H
    iNamed H
    iframe Ids
    iintro Ids
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsDecSlot_access_load_Proposer (l : Loc) (v : raxos.replica.src.Decisions_DecidedSlot) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.Decisions_DecidedSlot go!"Proposer" l) v.Proposer' dq) (typedPointsto (structFieldRef raxos.replica.src.Decisions_DecidedSlot go!"Proposer" l) v.Proposer' dq) (fieldsDecSlot l dq v) (fieldsDecSlot l dq v) where
  access := by
    unfold fieldsDecSlot
    iintro H
    iNamed H
    iframe Proposer
    iintro Proposer
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsDecs_access_load_unknownFields (l : Loc) (v : raxos.replica.src.Decisions) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.Decisions go!"unknownFields" l) v.unknownFields' dq) (typedPointsto (structFieldRef raxos.replica.src.Decisions go!"unknownFields" l) v.unknownFields' dq) (fieldsDecs l dq v) (fieldsDecs l dq v) where
  access := by
    unfold fieldsDecs
    iintro H
    iNamed H
    iframe unknownFields
    iintro unknownFields
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsDecs_access_load_DecidedSlots (l : Loc) (v : raxos.replica.src.Decisions) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.Decisions go!"DecidedSlots" l) v.DecidedSlots' dq) (typedPointsto (structFieldRef raxos.replica.src.Decisions go!"DecidedSlots" l) v.DecidedSlots' dq) (fieldsDecs l dq v) (fieldsDecs l dq v) where
  access := by
    unfold fieldsDecs
    iintro H
    iNamed H
    iframe DecidedSlots
    iintro DecidedSlots
    iframe; ipureintro; exact Hl_nn

instance (priority := high) fieldsEmpty_access_load_unknownFields (l : Loc) (v : raxos.replica.src.Empty) (dq : DFrac) :
    Access (PROP := IProp GF) (typedPointsto (structFieldRef raxos.replica.src.Empty go!"unknownFields" l) v.unknownFields' dq) (typedPointsto (structFieldRef raxos.replica.src.Empty go!"unknownFields" l) v.unknownFields' dq) (fieldsEmpty l dq v) (fieldsEmpty l dq v) where
  access := by
    unfold fieldsEmpty
    iintro H
    iNamed H
    iframe unknownFields
    iintro unknownFields
    iframe; ipureintro; exact Hl_nn

end fields

end Perennial.raxos.msg

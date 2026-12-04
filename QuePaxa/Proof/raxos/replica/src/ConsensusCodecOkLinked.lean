/-
**QuePaxa's six `Consensus` message models, restated over their instances, are protobuf's codec** (#81 K-a2,
step S6 preparation, 2026-12-04; survey rows 39-44): each `*_codecAt` (`EmptyCodec.lean`, `DecideRequestCodec`,
`DecisionsCodec`, `RecorderResponseCodec`, `DecideResponseCodec`, `ProposerMessageCodec`) with its instance's
linked contracts (`Pb*CodecOkLinked.lean`). The three replies are closed (#37's freeze laws, or none needed);
the three requests use their instance's freeze law (#37's, `PbOwnFreeze.lean`): all six closed. A linking module; nothing imports it.
-/
module

public import QuePaxa.Proof.raxos.replica.src.EmptyCodec
public import QuePaxa.Proof.raxos.replica.src.DecideRequestCodec
public import QuePaxa.Proof.raxos.replica.src.DecisionsCodec
public import QuePaxa.Proof.raxos.replica.src.RecorderResponseCodec
public import QuePaxa.Proof.raxos.replica.src.DecideResponseCodec
public import QuePaxa.Proof.raxos.replica.src.ProposerMessageCodec
public import QuePaxa.Proof.raxos.replica.src.PbEmptyCodecOkLinked
public import QuePaxa.Proof.raxos.replica.src.PbDecideRequestCodecOkLinked
public import QuePaxa.Proof.raxos.replica.src.PbDecisionsCodecOkLinked
public import QuePaxa.Proof.raxos.replica.src.PbRecorderResponseCodecOkLinked
public import QuePaxa.Proof.raxos.replica.src.PbDecideResponseCodecOkLinked
public import QuePaxa.Proof.raxos.replica.src.PbProposerMessageCodecOkLinked
public import QuePaxa.Proof.raxos.replica.src.PbOwnFreeze

@[expose] public section

noncomputable section

namespace Perennial.raxos.msg

open Iris Iris.BI Perennial.EtcdGrove Perennial.EtcdGrove.QpxPb

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.replica.src.Assumptions]
variable [models_lab.pbcodec.Assumptions]

/-- **`Empty`'s reply model, restated, is protobuf's codec** (closed). -/
theorem pbEmptyTU_codecOkE : (pbEmptyTU (GF := GF)).CodecOkE emptyRepEnc :=
  ProtoMsg.codecOkE_of pbQpEmptyC_codecOk_linked pbQpEmptyC_ownedOk_linked pbEmptyTU_codecAt

/-- **`RecorderResponse`'s reply model, restated, is protobuf's codec** (closed). -/
theorem pbRecorderResponseTU_codecOkE : (pbRecorderResponseTU (GF := GF)).CodecOkE rrRepEnc :=
  ProtoMsg.codecOkE_of pbQpRrC_codecOk_linked pbQpRrC_ownedOk_linked pbRecorderResponseTU_codecAt

/-- **`DecideResponse`'s reply model, restated, is protobuf's codec** (closed). -/
theorem pbDecideResponseTU_codecOkE : (pbDecideResponseTU (GF := GF)).CodecOkE dRespRepEnc :=
  ProtoMsg.codecOkE_of pbQpDecRespC_codecOk_linked pbQpDecRespC_ownedOk_linked pbDecideResponseTU_codecAt

/-- **`DecideRequest`'s request model, restated, is protobuf's codec** (closed). -/
theorem pbDecideRequestTU_codecOkE :
    (pbDecideRequestTU (GF := GF)).CodecOkE dReqReqEnc :=
  ProtoMsg.codecOkE_of pbQpDecReqC_codecOk_linked pbQpDecReqC_ownedOk_linked (pbDecideRequestTU_codecAt (fun l c => qpDecReqOwnC_freeze l c ⊤))

/-- **`Decisions`' request model, restated, is protobuf's codec** (closed). -/
theorem pbDecisionsTU_codecOkE :
    (pbDecisionsTU (GF := GF)).CodecOkE decsReqEnc :=
  ProtoMsg.codecOkE_of pbQpDecsC_codecOk_linked pbQpDecsC_ownedOk_linked (pbDecisionsTU_codecAt (fun l c => qpDecsOwnC_freeze l c ⊤))

/-- **`ProposerMessage`'s request model, restated, is protobuf's codec** (closed). -/
theorem pbProposerMessageTU_codecOkE :
    (pbProposerMessageTU (GF := GF)).CodecOkE pmReqEnc :=
  ProtoMsg.codecOkE_of pbQpPmC_codecOk_linked pbQpPmC_ownedOk_linked (pbProposerMessageTU_codecAt (fun l c => qpPmOwnC_freeze l c ⊤))

end linked

-- the axioms of the checks: Lean's only
#print axioms pbEmptyTU_codecOkE
#print axioms pbRecorderResponseTU_codecOkE
#print axioms pbDecideResponseTU_codecOkE
#print axioms pbDecideRequestTU_codecOkE
#print axioms pbDecisionsTU_codecOkE
#print axioms pbProposerMessageTU_codecOkE

end Perennial.raxos.msg

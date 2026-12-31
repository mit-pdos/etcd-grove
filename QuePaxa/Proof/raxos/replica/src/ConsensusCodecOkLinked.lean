/-
**grpc may use QuePaxa's six `Consensus` message models** (`ConsensusCodecs`): each model's `pb*T_codecAt`
(`*Codec.lean`) with its instance's linked contracts (`Pb*CodecOkLinked.lean`) and freeze law (`PbOwnFreeze.lean`).
A linking module: `Replica/Results.lean`'s `grpcSpecs_linked` takes it.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PerTypeConsensus
public import Proof.google_golang_org.grpc.PbgenTys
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

/-- **grpc may use QuePaxa's six message models**: each is protobuf's codec at its instance (`pb*T_codecAt`), whose
contracts are proved (`Pb*CodecOkLinked.lean`): the marshal writes the content's encoding exactly, and refuses a
content that does not marshal, or, for the two with sub-messages of sub-messages, every sender's marshals. -/
theorem consensusCodecs_linked [HasExt Net.netExt] : ConsensusCodecs GF where
  ProposerMessage := .of_seq pbQpPmC pbQpPmO (pbgen_src_ProposerMessage raxos.replica.src.ProposerMessage.ty.eq_1)
    ⟨raxos.replica.src.ProposerMessage, inferInstance, inferInstance, (inferInstance :
      IntoValTyped raxos.replica.src.ProposerMessage raxos.replica.src.ProposerMessage.ty), fun _ => .rfl⟩
    pbQpPmC_codecOk_linked pbQpPmC_ownedOk_linked pbQpPmC_exactSeqOk_linked pbProposerMessageT_sendMarshals
    (ProtoMsg.codecAtW_of_codecAtE (pbProposerMessageT_codecAt (fun l c => qpPmOwnC_freeze l c ⊤)))
  DecideRequest := .of_exact pbQpDecReqC pbQpDecReqO (pbgen_src_DecideRequest raxos.replica.src.DecideRequest.ty.eq_1)
    ⟨raxos.replica.src.DecideRequest, inferInstance, inferInstance, (inferInstance :
      IntoValTyped raxos.replica.src.DecideRequest raxos.replica.src.DecideRequest.ty), fun _ => .rfl⟩
    pbQpDecReqC_codecOk_linked pbQpDecReqC_ownedOk_linked pbQpDecReqC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE (pbDecideRequestT_codecAt (fun l c => qpDecReqOwnC_freeze l c ⊤)))
  Decisions := .of_exact pbQpDecsC pbQpDecsO (pbgen_src_Decisions raxos.replica.src.Decisions.ty.eq_1)
    ⟨raxos.replica.src.Decisions, inferInstance, inferInstance, (inferInstance :
      IntoValTyped raxos.replica.src.Decisions raxos.replica.src.Decisions.ty), fun _ => .rfl⟩
    pbQpDecsC_codecOk_linked pbQpDecsC_ownedOk_linked pbQpDecsC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE (pbDecisionsT_codecAt (fun l c => qpDecsOwnC_freeze l c ⊤)))
  RecorderResponse := .of_exact pbQpRrC pbQpRrO (pbgen_src_RecorderResponse raxos.replica.src.RecorderResponse.ty.eq_1)
    ⟨raxos.replica.src.RecorderResponse, inferInstance, inferInstance, (inferInstance :
      IntoValTyped raxos.replica.src.RecorderResponse raxos.replica.src.RecorderResponse.ty), fun _ => .rfl⟩
    pbQpRrC_codecOk_linked pbQpRrC_ownedOk_linked pbQpRrC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE (pbRecorderResponseT_codecAt))
  DecideResponse := .of_seq pbQpDecRespC pbQpDecRespO
    (pbgen_src_DecideResponse raxos.replica.src.DecideResponse.ty.eq_1)
    ⟨raxos.replica.src.DecideResponse, inferInstance, inferInstance, (inferInstance :
      IntoValTyped raxos.replica.src.DecideResponse raxos.replica.src.DecideResponse.ty), fun _ => .rfl⟩
    pbQpDecRespC_codecOk_linked pbQpDecRespC_ownedOk_linked pbQpDecRespC_exactSeqOk_linked
    pbDecideResponseT_sendMarshals (ProtoMsg.codecAtW_of_codecAtE pbDecideResponseT_codecAt)
  Empty := .of_exact pbQpEmptyC pbQpEmptyO (pbgen_src_Empty raxos.replica.src.Empty.ty.eq_1)
    ⟨raxos.replica.src.Empty, inferInstance, inferInstance, (inferInstance :
      IntoValTyped raxos.replica.src.Empty raxos.replica.src.Empty.ty), fun _ => .rfl⟩
    pbQpEmptyC_codecOk_linked pbQpEmptyC_ownedOk_linked pbQpEmptyC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE pbEmptyT_codecAt)

end linked

-- the axioms of the check: Lean's only
#print axioms consensusCodecs_linked

end Perennial.raxos.msg

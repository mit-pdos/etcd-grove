/-
**`PbCodecOk` and `PbOwnedOk` at `raxos.replica.src.RecorderResponse_Proposal`, closed** (#37 S4 QuePaxa, 2026-12-04, pb37-h-qpx2, `Decisions_DecidedSlot`'s files with three `int64`s before the strings):
`pbQpRrPropC_codecOk` and `pbQpRrPropC_ownedOk` (`PbRecorderResponse_ProposalCodecOk.lean`) applied to the proofs of
`RecorderResponse_Proposal`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`RecorderResponse_Proposal`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import QuePaxa.Proof.raxos.replica.src.PbRecorderResponse_ProposalCodecOk
public import QuePaxa.Proof.raxos.replica.src.RecorderResponse_Proposal__PbModelSize
public import QuePaxa.Proof.raxos.replica.src.RecorderResponse_Proposal__PbModelAppend
public import QuePaxa.Proof.raxos.replica.src.RecorderResponse_Proposal__PbModelIsInit
public import QuePaxa.Proof.raxos.replica.src.RecorderResponse_Proposal__PbModelIsNil
public import QuePaxa.Proof.raxos.replica.src.RecorderResponse_Proposal__PbModelDecodeField
public import QuePaxa.Proof.raxos.replica.src.RecorderResponse_Proposal__PbModelDecode
public import QuePaxa.Proof.raxos.replica.src.RecorderResponse_Proposal__PbModelUnmarshal
public import QuePaxa.Proof.raxos.replica.src.RecorderResponse_Proposal__PbModelMergeFrom
public import QuePaxa.Proof.raxos.replica.src.RecorderResponse_Proposal__PbModelClone
public import QuePaxa.Proof.raxos.replica.src.RecorderResponse_Proposal__PbModelReset

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI EtcdPb QpxPb

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.replica.src.Assumptions]
variable [models_lab.pbcodec.Assumptions]

theorem QpxRecorderResponse_Proposal.wp_PbModelSize : QpxRecorderResponse_Proposal.PbModelSize.spec (GF := GF) (hG := hG) :=
  QpxRecorderResponse_Proposal.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem QpxRecorderResponse_Proposal.wp_PbModelSizeOwned : QpxRecorderResponse_Proposal.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  QpxRecorderResponse_Proposal.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem QpxRecorderResponse_Proposal.wp_PbModelAppend : QpxRecorderResponse_Proposal.PbModelAppend.spec (GF := GF) (hG := hG) :=
  QpxRecorderResponse_Proposal.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendString.wp
    models_lab.pbcodec.ValidString.wp models_lab.pbcodec.AppendVarint.wp

open models_lab.pbcodec in
theorem QpxRecorderResponse_Proposal.wp_PbModelAppendFail : QpxRecorderResponse_Proposal.PbModelAppend.specFail (GF := GF) (hG := hG) :=
  QpxRecorderResponse_Proposal.PbModelAppend.wp_proofFail models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendString.wp
    models_lab.pbcodec.ValidString.wp models_lab.pbcodec.AppendVarint.wp

theorem QpxRecorderResponse_Proposal.wp_PbModelDecodeField : QpxRecorderResponse_Proposal.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  QpxRecorderResponse_Proposal.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeBytes.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.ValidUTF8.wp
    models_lab.pbcodec.ConsumeVarint.wp

theorem QpxRecorderResponse_Proposal.wp_PbModelDecode : QpxRecorderResponse_Proposal.PbModelDecode.spec (GF := GF) (hG := hG) :=
  QpxRecorderResponse_Proposal.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp QpxRecorderResponse_Proposal.wp_PbModelDecodeField

theorem QpxRecorderResponse_Proposal.wp_PbModelUnmarshal : QpxRecorderResponse_Proposal.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  QpxRecorderResponse_Proposal.PbModelUnmarshal.wp_proof QpxRecorderResponse_Proposal.wp_PbModelDecode

theorem QpxRecorderResponse_Proposal.wp_PbModelClone : QpxRecorderResponse_Proposal.PbModelClone.spec (GF := GF) (hG := hG) :=
  QpxRecorderResponse_Proposal.PbModelClone.wp_proof QpxRecorderResponse_Proposal.PbModelMergeFrom.wp_proof

/-- **`raxos.replica.src.RecorderResponse_Proposal`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbQpRrPropC_codecOk_linked : PbCodecOk (pbQpRrPropC (GF := GF)) :=
  pbQpRrPropC_codecOk QpxRecorderResponse_Proposal.wp_PbModelSize QpxRecorderResponse_Proposal.wp_PbModelAppend
    QpxRecorderResponse_Proposal.PbModelIsInit.wp_proof QpxRecorderResponse_Proposal.PbModelIsNil.wp_proof QpxRecorderResponse_Proposal.wp_PbModelUnmarshal
    QpxRecorderResponse_Proposal.wp_PbModelClone

/-- **`raxos.replica.src.RecorderResponse_Proposal`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbQpRrPropC_ownedOk_linked : PbOwnedOk (pbQpRrPropC (GF := GF)) pbQpRrPropO :=
  pbQpRrPropC_ownedOk QpxRecorderResponse_Proposal.wp_PbModelSizeOwned QpxRecorderResponse_Proposal.wp_PbModelAppend
    QpxRecorderResponse_Proposal.PbModelIsInit.wp_proof QpxRecorderResponse_Proposal.PbModelIsNil.wp_proof QpxRecorderResponse_Proposal.wp_PbModelUnmarshal
    QpxRecorderResponse_Proposal.PbModelReset.wp_proof

end linked

-- the axioms of the checks: Lean's only
#print axioms pbQpRrPropC_codecOk_linked
#print axioms pbQpRrPropC_ownedOk_linked

end EtcdGrove
end Perennial

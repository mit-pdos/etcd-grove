/-
**`PbCodecOk` and `PbOwnedOk` at `raxos.replica.src.RecorderResponse`, closed** (#37 S4 QuePaxa, 2026-12-04, pb37-h-qpx3):
`pbQpRrC_codecOk` and `pbQpRrC_ownedOk` (`PbRecorderResponseCodecOk.lean`) applied to the proofs of
`RecorderResponse`'s generated methods and of its `Proposal`s' (`raxos.replica.src.RecorderResponse_Proposal`, linked in
`PbRecorderResponse_ProposalCodecOkLinked.lean`), over `models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and
`sync/atomic` (Perennial's `Link`). Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A
linking module; nothing imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import QuePaxa.Proof.raxos.replica.src.PbRecorderResponseCodecOk
public import QuePaxa.Proof.raxos.replica.src.PbRecorderResponse_ProposalCodecOkLinked
public import QuePaxa.Proof.raxos.replica.src.RecorderResponse__PbModelSize
public import QuePaxa.Proof.raxos.replica.src.RecorderResponse__PbModelAppend
public import QuePaxa.Proof.raxos.replica.src.RecorderResponse__PbModelIsInit
public import QuePaxa.Proof.raxos.replica.src.RecorderResponse__PbModelIsNil
public import QuePaxa.Proof.raxos.replica.src.RecorderResponse__PbModelDecodeField
public import QuePaxa.Proof.raxos.replica.src.RecorderResponse__PbModelDecode
public import QuePaxa.Proof.raxos.replica.src.RecorderResponse__PbModelUnmarshal
public import QuePaxa.Proof.raxos.replica.src.RecorderResponse__PbModelMergeFrom
public import QuePaxa.Proof.raxos.replica.src.RecorderResponse__PbModelClone
public import QuePaxa.Proof.raxos.replica.src.RecorderResponse__PbModelReset
public import QuePaxa.Proof.raxos.replica.src.PbRecorderResponseMarshalFailOk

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

open models_lab.pbcodec in
theorem QpxRecorderResponse.wp_PbModelSize : QpxRecorderResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  QpxRecorderResponse.PbModelSize.wp_proof SizeVarint.wp EncodeBool.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 QpxRecorderResponse_Proposal.wp_PbModelSize

open models_lab.pbcodec in
theorem QpxRecorderResponse.wp_PbModelSizeOwned : QpxRecorderResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  QpxRecorderResponse.PbModelSize.wp_proofOwned SizeVarint.wp EncodeBool.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 QpxRecorderResponse_Proposal.wp_PbModelSize

open models_lab.pbcodec in
theorem QpxRecorderResponse.wp_PbModelAppend : QpxRecorderResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  QpxRecorderResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp EncodeBool.wp
    QpxRecorderResponse_Proposal.wp_PbModelSize QpxRecorderResponse_Proposal.wp_PbModelAppend

open models_lab.pbcodec in
theorem QpxRecorderResponse.wp_PbModelDecode : QpxRecorderResponse.PbModelDecode.spec (GF := GF) (hG := hG) :=
  QpxRecorderResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
    (QpxRecorderResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
      ConsumeVarint.wp QpxRecorderResponse_Proposal.wp_PbModelDecode)

theorem QpxRecorderResponse.wp_PbModelUnmarshal : QpxRecorderResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  QpxRecorderResponse.PbModelUnmarshal.wp_proof QpxRecorderResponse.wp_PbModelDecode

theorem QpxRecorderResponse.wp_PbModelMergeFrom : QpxRecorderResponse.PbModelMergeFrom.spec (GF := GF) (hG := hG) :=
  QpxRecorderResponse.PbModelMergeFrom.wp_proof QpxRecorderResponse_Proposal.PbModelMergeFrom.wp_proof

theorem QpxRecorderResponse.wp_PbModelClone : QpxRecorderResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  QpxRecorderResponse.PbModelClone.wp_proof QpxRecorderResponse.wp_PbModelMergeFrom

/-- **`raxos.replica.src.RecorderResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbQpRrC_codecOk_linked : PbCodecOk (pbQpRrC (GF := GF)) :=
  pbQpRrC_codecOk QpxRecorderResponse.wp_PbModelSize QpxRecorderResponse.wp_PbModelAppend
    QpxRecorderResponse.PbModelIsInit.wp_proof QpxRecorderResponse.PbModelIsNil.wp_proof
    QpxRecorderResponse.wp_PbModelUnmarshal QpxRecorderResponse.wp_PbModelClone

/-- **`raxos.replica.src.RecorderResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbQpRrC_ownedOk_linked : PbOwnedOk (pbQpRrC (GF := GF)) pbQpRrO :=
  pbQpRrC_ownedOk QpxRecorderResponse.wp_PbModelSizeOwned QpxRecorderResponse.wp_PbModelAppend
    QpxRecorderResponse.PbModelIsInit.wp_proof QpxRecorderResponse.PbModelIsNil.wp_proof
    QpxRecorderResponse.wp_PbModelUnmarshal QpxRecorderResponse.PbModelReset.wp_proof

open models_lab.pbcodec in
theorem QpxRecorderResponse.wp_PbModelAppendFail : QpxRecorderResponse.PbModelAppend.specFail (GF := GF) (hG := hG) :=
  QpxRecorderResponse.PbModelAppend.wp_proofFail AppendTag.wp AppendVarint.wp EncodeBool.wp
    QpxRecorderResponse_Proposal.wp_PbModelSize QpxRecorderResponse_Proposal.wp_PbModelAppend QpxRecorderResponse_Proposal.wp_PbModelAppendFail

/-- **`raxos.replica.src.RecorderResponse`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`), over its methods' linked proofs. -/
theorem pbQpRrC_marshalFailOk_linked : PbMarshalFailOk (pbQpRrC (GF := GF)) pbQpRrO :=
  pbQpRrC_marshalFailOk QpxRecorderResponse.wp_PbModelSize QpxRecorderResponse.wp_PbModelAppendFail
    QpxRecorderResponse.PbModelIsInit.wp_proof

open models_lab.pbcodec in
theorem QpxRecorderResponse.wp_PbModelAppendExact : QpxRecorderResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  QpxRecorderResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp EncodeBool.wp
    QpxRecorderResponse_Proposal.wp_PbModelSize QpxRecorderResponse_Proposal.wp_PbModelAppend
    QpxRecorderResponse_Proposal.wp_PbModelAppendFail

/-- **`raxos.replica.src.RecorderResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over
its methods' linked proofs. -/
theorem pbQpRrC_exactOk_linked : PbExactOk (pbQpRrC (GF := GF)) pbQpRrO
    (fun c => (pbQpRrC (GF := GF)).data.marshals ((pbQpRrC (GF := GF)).data.modelOf c)) :=
  pbQpRrC_exactOk QpxRecorderResponse.wp_PbModelSize QpxRecorderResponse.wp_PbModelSizeOwned QpxRecorderResponse.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbQpRrC_codecOk_linked
#print axioms pbQpRrC_ownedOk_linked
#print axioms pbQpRrC_exactOk_linked
#print axioms pbQpRrC_marshalFailOk_linked

end EtcdGrove
end Perennial

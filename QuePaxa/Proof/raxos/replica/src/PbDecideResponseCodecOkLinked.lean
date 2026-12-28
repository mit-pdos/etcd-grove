/-
**`PbCodecOk` and `PbOwnedOk` at `raxos.replica.src.DecideResponse`, closed** (#37 S4 QuePaxa, 2026-12-04, pb37-h-qpx2, `Decisions`' files renamed with `ClientBatch` elements, by the S4.1 recipe, 2026-12-03):
`pbQpDecRespC_codecOk` and `pbQpDecRespC_ownedOk` (`PbDecideResponseCodecOk.lean`) applied to the proofs of
`DecideResponse`'s generated methods and of its elements' (`DecideResponse_ClientBatch`, in
`PbDecideResponse_ClientBatchCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import QuePaxa.Proof.raxos.replica.src.PbDecideResponseCodecOk
public import QuePaxa.Proof.raxos.replica.src.PbDecideResponse_ClientBatchCodecOkLinked
public import QuePaxa.Proof.raxos.replica.src.DecideResponse__PbModelSize
public import QuePaxa.Proof.raxos.replica.src.DecideResponse__PbModelAppend
public import QuePaxa.Proof.raxos.replica.src.DecideResponse__PbModelIsInit
public import QuePaxa.Proof.raxos.replica.src.DecideResponse__PbModelIsNil
public import QuePaxa.Proof.raxos.replica.src.DecideResponse__PbModelDecodeField
public import QuePaxa.Proof.raxos.replica.src.DecideResponse__PbModelDecode
public import QuePaxa.Proof.raxos.replica.src.DecideResponse__PbModelUnmarshal
public import QuePaxa.Proof.raxos.replica.src.DecideResponse__PbModelMergeFrom
public import QuePaxa.Proof.raxos.replica.src.DecideResponse__PbModelClone
public import QuePaxa.Proof.raxos.replica.src.DecideResponse__PbModelReset
public import QuePaxa.Proof.raxos.replica.src.PbDecideResponseMarshalFailOk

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
theorem QpxDecideResponse.wp_PbModelSize : QpxDecideResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  QpxDecideResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32
    QpxDecideResponse_ClientBatch.wp_PbModelSize

open models_lab.pbcodec in
theorem QpxDecideResponse.wp_PbModelSizeOwned : QpxDecideResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  QpxDecideResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32
    QpxDecideResponse_ClientBatch.wp_PbModelSize

open models_lab.pbcodec in
theorem QpxDecideResponse.wp_PbModelAppend : QpxDecideResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  QpxDecideResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp
    QpxDecideResponse_ClientBatch.wp_PbModelSize QpxDecideResponse_ClientBatch.wp_PbModelAppend

open models_lab.pbcodec in
theorem QpxDecideResponse.wp_PbModelUnmarshal : QpxDecideResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  QpxDecideResponse.PbModelUnmarshal.wp_proof
    (QpxDecideResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (QpxDecideResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        QpxDecideResponse_ClientBatch.wp_PbModelDecode))

theorem QpxDecideResponse.wp_PbModelClone : QpxDecideResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  QpxDecideResponse.PbModelClone.wp_proof
    (QpxDecideResponse.PbModelMergeFrom.wp_proof QpxDecideResponse_ClientBatch.wp_PbModelMergeFrom)

/-- **`raxos.replica.src.DecideResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbQpDecRespC_codecOk_linked : PbCodecOk (pbQpDecRespC (GF := GF)) :=
  pbQpDecRespC_codecOk QpxDecideResponse.wp_PbModelSize QpxDecideResponse.wp_PbModelAppend
    QpxDecideResponse.PbModelIsInit.wp_proof QpxDecideResponse.PbModelIsNil.wp_proof QpxDecideResponse.wp_PbModelUnmarshal
    QpxDecideResponse.wp_PbModelClone

/-- **`raxos.replica.src.DecideResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbQpDecRespC_ownedOk_linked : PbOwnedOk (pbQpDecRespC (GF := GF)) pbQpDecRespO :=
  pbQpDecRespC_ownedOk QpxDecideResponse.wp_PbModelSizeOwned QpxDecideResponse.wp_PbModelAppend
    QpxDecideResponse.PbModelIsInit.wp_proof QpxDecideResponse.PbModelIsNil.wp_proof QpxDecideResponse.wp_PbModelUnmarshal
    QpxDecideResponse.PbModelReset.wp_proof

open models_lab.pbcodec in
theorem QpxDecideResponse.wp_PbModelAppendFail : QpxDecideResponse.PbModelAppend.specFail (GF := GF) (hG := hG) :=
  QpxDecideResponse.PbModelAppend.wp_proofFail AppendTag.wp AppendVarint.wp
    QpxDecideResponse_ClientBatch.wp_PbModelSize QpxDecideResponse_ClientBatch.wp_PbModelAppend QpxDecideResponse_ClientBatch.wp_PbModelAppendFail

/-- **`raxos.replica.src.DecideResponse`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`), over its methods' linked proofs. -/
theorem pbQpDecRespC_marshalFailOk_linked : PbMarshalFailOk (pbQpDecRespC (GF := GF)) pbQpDecRespO :=
  pbQpDecRespC_marshalFailOk QpxDecideResponse.wp_PbModelSize QpxDecideResponse.wp_PbModelAppendFail
    QpxDecideResponse.PbModelIsInit.wp_proof

open models_lab.pbcodec in
theorem QpxDecideResponse.wp_PbModelAppendExact : QpxDecideResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  QpxDecideResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp
    QpxDecideResponse_ClientBatch.wp_PbModelSize QpxDecideResponse_ClientBatch.wp_PbModelAppendExact

/-- **`raxos.replica.src.DecideResponse`'s generated marshal writes the content's encoding at every size**
(`PbExactSeqOk`), over its methods' linked proofs. -/
theorem pbQpDecRespC_exactSeqOk_linked : PbExactSeqOk (pbQpDecRespC (GF := GF)) pbQpDecRespO (fun _ => True) :=
  pbQpDecRespC_exactSeqOk QpxDecideResponse.wp_PbModelSize QpxDecideResponse.wp_PbModelSizeOwned
    QpxDecideResponse.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbQpDecRespC_codecOk_linked
#print axioms pbQpDecRespC_ownedOk_linked
#print axioms pbQpDecRespC_marshalFailOk_linked
#print axioms pbQpDecRespC_exactSeqOk_linked

end EtcdGrove
end Perennial

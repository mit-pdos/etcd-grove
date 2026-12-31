/-
**`PbCodecOk` and `PbOwnedOk` at `raxos.replica.src.DecideResponse_ClientBatch`, closed** (#37 S4 QuePaxa, 2026-12-04, Decisions' files renamed (from etcdserverpb.LeaseLeasesResponse's), by the S4.1 recipe, 2026-12-03):
`pbQpDrBatchC_codecOk` and `pbQpDrBatchC_ownedOk` (`PbDecideResponse_ClientBatchCodecOk.lean`) applied to the proofs of
`DecideResponse_ClientBatch`'s generated methods and of its elements' (`DecideResponse_ClientBatch_SingleMessage`, in
`PbDecideResponse_ClientBatch_SingleMessageCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import QuePaxa.Proof.raxos.replica.src.PbDecideResponse_ClientBatchCodecOk
public import QuePaxa.Proof.raxos.replica.src.PbDecideResponse_ClientBatch_SingleMessageCodecOkLinked
public import QuePaxa.Proof.raxos.replica.src.DecideResponse_ClientBatch__PbModelSize
public import QuePaxa.Proof.raxos.replica.src.DecideResponse_ClientBatch__PbModelAppend
public import QuePaxa.Proof.raxos.replica.src.DecideResponse_ClientBatch__PbModelIsInit
public import QuePaxa.Proof.raxos.replica.src.DecideResponse_ClientBatch__PbModelIsNil
public import QuePaxa.Proof.raxos.replica.src.DecideResponse_ClientBatch__PbModelDecodeField
public import QuePaxa.Proof.raxos.replica.src.DecideResponse_ClientBatch__PbModelDecode
public import QuePaxa.Proof.raxos.replica.src.DecideResponse_ClientBatch__PbModelUnmarshal
public import QuePaxa.Proof.raxos.replica.src.DecideResponse_ClientBatch__PbModelMergeFrom
public import QuePaxa.Proof.raxos.replica.src.DecideResponse_ClientBatch__PbModelClone
public import QuePaxa.Proof.raxos.replica.src.DecideResponse_ClientBatch__PbModelReset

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
theorem QpxDecideResponse_ClientBatch.wp_PbModelSize : QpxDecideResponse_ClientBatch.PbModelSize.spec (GF := GF) (hG := hG) :=
  QpxDecideResponse_ClientBatch.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32
    QpxDecideResponse_ClientBatch_SingleMessage.wp_PbModelSize

open models_lab.pbcodec in
theorem QpxDecideResponse_ClientBatch.wp_PbModelSizeOwned : QpxDecideResponse_ClientBatch.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  QpxDecideResponse_ClientBatch.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32
    QpxDecideResponse_ClientBatch_SingleMessage.wp_PbModelSize

open models_lab.pbcodec in
theorem QpxDecideResponse_ClientBatch.wp_PbModelAppend : QpxDecideResponse_ClientBatch.PbModelAppend.spec (GF := GF) (hG := hG) :=
  QpxDecideResponse_ClientBatch.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp
    QpxDecideResponse_ClientBatch_SingleMessage.wp_PbModelSize QpxDecideResponse_ClientBatch_SingleMessage.wp_PbModelAppend
    AppendString.wp ValidString.wp

open models_lab.pbcodec in
theorem QpxDecideResponse_ClientBatch.wp_PbModelAppendFail : QpxDecideResponse_ClientBatch.PbModelAppend.specFail (GF := GF) (hG := hG) :=
  QpxDecideResponse_ClientBatch.PbModelAppend.wp_proofFail AppendTag.wp AppendVarint.wp
    QpxDecideResponse_ClientBatch_SingleMessage.wp_PbModelSize QpxDecideResponse_ClientBatch_SingleMessage.wp_PbModelAppend QpxDecideResponse_ClientBatch_SingleMessage.wp_PbModelAppendFail
    AppendString.wp ValidString.wp

open models_lab.pbcodec in
theorem QpxDecideResponse_ClientBatch.wp_PbModelAppendExact : QpxDecideResponse_ClientBatch.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  QpxDecideResponse_ClientBatch.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp
    QpxDecideResponse_ClientBatch_SingleMessage.wp_PbModelSize QpxDecideResponse_ClientBatch_SingleMessage.wp_PbModelAppend QpxDecideResponse_ClientBatch_SingleMessage.wp_PbModelAppendFail
    AppendString.wp ValidString.wp

open models_lab.pbcodec in
theorem QpxDecideResponse_ClientBatch.wp_PbModelDecode : QpxDecideResponse_ClientBatch.PbModelDecode.spec (GF := GF) (hG := hG) :=
  QpxDecideResponse_ClientBatch.PbModelDecode.wp_proof ConsumeFieldTag.wp
    (QpxDecideResponse_ClientBatch.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
      QpxDecideResponse_ClientBatch_SingleMessage.wp_PbModelDecode ConsumeVarint.wp ValidUTF8.wp)

theorem QpxDecideResponse_ClientBatch.wp_PbModelUnmarshal : QpxDecideResponse_ClientBatch.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  QpxDecideResponse_ClientBatch.PbModelUnmarshal.wp_proof QpxDecideResponse_ClientBatch.wp_PbModelDecode

theorem QpxDecideResponse_ClientBatch.wp_PbModelMergeFrom : QpxDecideResponse_ClientBatch.PbModelMergeFrom.spec (GF := GF) (hG := hG) :=
  QpxDecideResponse_ClientBatch.PbModelMergeFrom.wp_proof QpxDecideResponse_ClientBatch_SingleMessage.PbModelMergeFrom.wp_proof

theorem QpxDecideResponse_ClientBatch.wp_PbModelClone : QpxDecideResponse_ClientBatch.PbModelClone.spec (GF := GF) (hG := hG) :=
  QpxDecideResponse_ClientBatch.PbModelClone.wp_proof QpxDecideResponse_ClientBatch.wp_PbModelMergeFrom

/-- **`raxos.replica.src.DecideResponse_ClientBatch`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbQpDrBatchC_codecOk_linked : PbCodecOk (pbQpDrBatchC (GF := GF)) :=
  pbQpDrBatchC_codecOk QpxDecideResponse_ClientBatch.wp_PbModelSize QpxDecideResponse_ClientBatch.wp_PbModelAppend
    QpxDecideResponse_ClientBatch.PbModelIsInit.wp_proof QpxDecideResponse_ClientBatch.PbModelIsNil.wp_proof QpxDecideResponse_ClientBatch.wp_PbModelUnmarshal
    QpxDecideResponse_ClientBatch.wp_PbModelClone

/-- **`raxos.replica.src.DecideResponse_ClientBatch`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbQpDrBatchC_ownedOk_linked : PbOwnedOk (pbQpDrBatchC (GF := GF)) pbQpDrBatchO :=
  pbQpDrBatchC_ownedOk QpxDecideResponse_ClientBatch.wp_PbModelSizeOwned QpxDecideResponse_ClientBatch.wp_PbModelAppend
    QpxDecideResponse_ClientBatch.PbModelIsInit.wp_proof QpxDecideResponse_ClientBatch.PbModelIsNil.wp_proof QpxDecideResponse_ClientBatch.wp_PbModelUnmarshal
    QpxDecideResponse_ClientBatch.PbModelReset.wp_proof

end linked

-- the axioms of the checks: Lean's only
#print axioms pbQpDrBatchC_codecOk_linked
#print axioms pbQpDrBatchC_ownedOk_linked

end EtcdGrove
end Perennial

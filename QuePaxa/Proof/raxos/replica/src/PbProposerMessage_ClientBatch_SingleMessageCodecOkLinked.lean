/-
**`PbCodecOk` and `PbOwnedOk` at `raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage`, closed** (#37 S4 QuePaxa, 2026-12-04, etcdserverpb.AuthRoleAddRequest's files renamed):
`pbQpPmSingleC_codecOk` and `pbQpPmSingleC_ownedOk` (`PbProposerMessage_ClientBatch_SingleMessageCodecOk.lean`) applied to the proofs of
`ProposerMessage_ClientBatch_SingleMessage`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`ProposerMessage_ClientBatch_SingleMessage`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage_ClientBatch_SingleMessageCodecOk
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage__PbModelSize
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage__PbModelAppend
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage__PbModelIsInit
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage__PbModelIsNil
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage__PbModelDecodeField
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage__PbModelDecode
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage__PbModelUnmarshal
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage__PbModelMergeFrom
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage__PbModelClone
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage__PbModelReset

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

theorem QpxProposerMessage_ClientBatch_SingleMessage.wp_PbModelSize : QpxProposerMessage_ClientBatch_SingleMessage.PbModelSize.spec (GF := GF) (hG := hG) :=
  QpxProposerMessage_ClientBatch_SingleMessage.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem QpxProposerMessage_ClientBatch_SingleMessage.wp_PbModelSizeOwned : QpxProposerMessage_ClientBatch_SingleMessage.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  QpxProposerMessage_ClientBatch_SingleMessage.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem QpxProposerMessage_ClientBatch_SingleMessage.wp_PbModelAppend : QpxProposerMessage_ClientBatch_SingleMessage.PbModelAppend.spec (GF := GF) (hG := hG) :=
  QpxProposerMessage_ClientBatch_SingleMessage.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendString.wp
    models_lab.pbcodec.ValidString.wp

open models_lab.pbcodec in
theorem QpxProposerMessage_ClientBatch_SingleMessage.wp_PbModelAppendFail : QpxProposerMessage_ClientBatch_SingleMessage.PbModelAppend.specFail (GF := GF) (hG := hG) :=
  QpxProposerMessage_ClientBatch_SingleMessage.PbModelAppend.wp_proofFail models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendString.wp
    models_lab.pbcodec.ValidString.wp

theorem QpxProposerMessage_ClientBatch_SingleMessage.wp_PbModelDecodeField : QpxProposerMessage_ClientBatch_SingleMessage.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  QpxProposerMessage_ClientBatch_SingleMessage.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeBytes.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.ValidUTF8.wp

theorem QpxProposerMessage_ClientBatch_SingleMessage.wp_PbModelDecode : QpxProposerMessage_ClientBatch_SingleMessage.PbModelDecode.spec (GF := GF) (hG := hG) :=
  QpxProposerMessage_ClientBatch_SingleMessage.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp QpxProposerMessage_ClientBatch_SingleMessage.wp_PbModelDecodeField

theorem QpxProposerMessage_ClientBatch_SingleMessage.wp_PbModelUnmarshal : QpxProposerMessage_ClientBatch_SingleMessage.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  QpxProposerMessage_ClientBatch_SingleMessage.PbModelUnmarshal.wp_proof QpxProposerMessage_ClientBatch_SingleMessage.wp_PbModelDecode

theorem QpxProposerMessage_ClientBatch_SingleMessage.wp_PbModelClone : QpxProposerMessage_ClientBatch_SingleMessage.PbModelClone.spec (GF := GF) (hG := hG) :=
  QpxProposerMessage_ClientBatch_SingleMessage.PbModelClone.wp_proof QpxProposerMessage_ClientBatch_SingleMessage.PbModelMergeFrom.wp_proof

/-- **`raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbQpPmSingleC_codecOk_linked : PbCodecOk (pbQpPmSingleC (GF := GF)) :=
  pbQpPmSingleC_codecOk QpxProposerMessage_ClientBatch_SingleMessage.wp_PbModelSize QpxProposerMessage_ClientBatch_SingleMessage.wp_PbModelAppend
    QpxProposerMessage_ClientBatch_SingleMessage.PbModelIsInit.wp_proof QpxProposerMessage_ClientBatch_SingleMessage.PbModelIsNil.wp_proof QpxProposerMessage_ClientBatch_SingleMessage.wp_PbModelUnmarshal
    QpxProposerMessage_ClientBatch_SingleMessage.wp_PbModelClone

/-- **`raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbQpPmSingleC_ownedOk_linked : PbOwnedOk (pbQpPmSingleC (GF := GF)) pbQpPmSingleO :=
  pbQpPmSingleC_ownedOk QpxProposerMessage_ClientBatch_SingleMessage.wp_PbModelSizeOwned QpxProposerMessage_ClientBatch_SingleMessage.wp_PbModelAppend
    QpxProposerMessage_ClientBatch_SingleMessage.PbModelIsInit.wp_proof QpxProposerMessage_ClientBatch_SingleMessage.PbModelIsNil.wp_proof QpxProposerMessage_ClientBatch_SingleMessage.wp_PbModelUnmarshal
    QpxProposerMessage_ClientBatch_SingleMessage.PbModelReset.wp_proof

end linked

-- the axioms of the checks: Lean's only
#print axioms pbQpPmSingleC_codecOk_linked
#print axioms pbQpPmSingleC_ownedOk_linked

end EtcdGrove
end Perennial

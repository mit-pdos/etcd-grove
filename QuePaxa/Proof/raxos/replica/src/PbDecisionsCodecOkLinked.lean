/-
**`PbCodecOk` and `PbOwnedOk` at `raxos.replica.src.Decisions`, closed** (#37 S4 QuePaxa, 2026-12-04, etcdserverpb.LeaseLeasesResponse's files renamed, by the S4.1 recipe, 2026-12-03):
`pbQpDecsC_codecOk` and `pbQpDecsC_ownedOk` (`PbDecisionsCodecOk.lean`) applied to the proofs of
`Decisions`'s generated methods and of its elements' (`Decisions_DecidedSlot`, in
`PbDecisions_DecidedSlotCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import QuePaxa.Proof.raxos.replica.src.PbDecisionsCodecOk
public import QuePaxa.Proof.raxos.replica.src.PbDecisions_DecidedSlotCodecOkLinked
public import QuePaxa.Proof.raxos.replica.src.Decisions__PbModelSize
public import QuePaxa.Proof.raxos.replica.src.Decisions__PbModelAppend
public import QuePaxa.Proof.raxos.replica.src.Decisions__PbModelIsInit
public import QuePaxa.Proof.raxos.replica.src.Decisions__PbModelIsNil
public import QuePaxa.Proof.raxos.replica.src.Decisions__PbModelDecodeField
public import QuePaxa.Proof.raxos.replica.src.Decisions__PbModelDecode
public import QuePaxa.Proof.raxos.replica.src.Decisions__PbModelUnmarshal
public import QuePaxa.Proof.raxos.replica.src.Decisions__PbModelMergeFrom
public import QuePaxa.Proof.raxos.replica.src.Decisions__PbModelClone
public import QuePaxa.Proof.raxos.replica.src.Decisions__PbModelReset
public import QuePaxa.Proof.raxos.replica.src.PbDecisionsMarshalFailOk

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
theorem QpxDecisions.wp_PbModelSize : QpxDecisions.PbModelSize.spec (GF := GF) (hG := hG) :=
  QpxDecisions.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32
    QpxDecisions_DecidedSlot.wp_PbModelSize

open models_lab.pbcodec in
theorem QpxDecisions.wp_PbModelSizeOwned : QpxDecisions.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  QpxDecisions.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32
    QpxDecisions_DecidedSlot.wp_PbModelSize

open models_lab.pbcodec in
theorem QpxDecisions.wp_PbModelAppend : QpxDecisions.PbModelAppend.spec (GF := GF) (hG := hG) :=
  QpxDecisions.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp
    QpxDecisions_DecidedSlot.wp_PbModelSize QpxDecisions_DecidedSlot.wp_PbModelAppend

open models_lab.pbcodec in
theorem QpxDecisions.wp_PbModelUnmarshal : QpxDecisions.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  QpxDecisions.PbModelUnmarshal.wp_proof
    (QpxDecisions.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (QpxDecisions.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        QpxDecisions_DecidedSlot.wp_PbModelDecode))

theorem QpxDecisions.wp_PbModelClone : QpxDecisions.PbModelClone.spec (GF := GF) (hG := hG) :=
  QpxDecisions.PbModelClone.wp_proof
    (QpxDecisions.PbModelMergeFrom.wp_proof QpxDecisions_DecidedSlot.PbModelMergeFrom.wp_proof)

/-- **`raxos.replica.src.Decisions`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbQpDecsC_codecOk_linked : PbCodecOk (pbQpDecsC (GF := GF)) :=
  pbQpDecsC_codecOk QpxDecisions.wp_PbModelSize QpxDecisions.wp_PbModelAppend
    QpxDecisions.PbModelIsInit.wp_proof QpxDecisions.PbModelIsNil.wp_proof QpxDecisions.wp_PbModelUnmarshal
    QpxDecisions.wp_PbModelClone

/-- **`raxos.replica.src.Decisions`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbQpDecsC_ownedOk_linked : PbOwnedOk (pbQpDecsC (GF := GF)) pbQpDecsO :=
  pbQpDecsC_ownedOk QpxDecisions.wp_PbModelSizeOwned QpxDecisions.wp_PbModelAppend
    QpxDecisions.PbModelIsInit.wp_proof QpxDecisions.PbModelIsNil.wp_proof QpxDecisions.wp_PbModelUnmarshal
    QpxDecisions.PbModelReset.wp_proof

open models_lab.pbcodec in
theorem QpxDecisions.wp_PbModelAppendFail : QpxDecisions.PbModelAppend.specFail (GF := GF) (hG := hG) :=
  QpxDecisions.PbModelAppend.wp_proofFail AppendTag.wp AppendVarint.wp
    QpxDecisions_DecidedSlot.wp_PbModelSize QpxDecisions_DecidedSlot.wp_PbModelAppend QpxDecisions_DecidedSlot.wp_PbModelAppendFail

/-- **`raxos.replica.src.Decisions`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`), over its methods' linked proofs. -/
theorem pbQpDecsC_marshalFailOk_linked : PbMarshalFailOk (pbQpDecsC (GF := GF)) pbQpDecsO :=
  pbQpDecsC_marshalFailOk QpxDecisions.wp_PbModelSize QpxDecisions.wp_PbModelAppendFail
    QpxDecisions.PbModelIsInit.wp_proof

open models_lab.pbcodec in
theorem QpxDecisions.wp_PbModelAppendExact : QpxDecisions.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  QpxDecisions.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp
    QpxDecisions_DecidedSlot.wp_PbModelSize QpxDecisions_DecidedSlot.wp_PbModelAppend QpxDecisions_DecidedSlot.wp_PbModelAppendFail

/-- **`raxos.replica.src.Decisions`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over
its methods' linked proofs. -/
theorem pbQpDecsC_exactOk_linked : PbExactOk (pbQpDecsC (GF := GF)) pbQpDecsO
    (fun c => (pbQpDecsC (GF := GF)).data.marshals ((pbQpDecsC (GF := GF)).data.modelOf c)) :=
  pbQpDecsC_exactOk QpxDecisions.wp_PbModelSize QpxDecisions.wp_PbModelSizeOwned QpxDecisions.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbQpDecsC_codecOk_linked
#print axioms pbQpDecsC_ownedOk_linked
#print axioms pbQpDecsC_exactOk_linked
#print axioms pbQpDecsC_marshalFailOk_linked

end EtcdGrove
end Perennial

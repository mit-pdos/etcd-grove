/-
**`PbCodecOk` and `PbOwnedOk` at `raxos.replica.src.DecideRequest`, closed** (#37 S4 QuePaxa, 2026-12-04, etcdserverpb.AuthRoleAddRequest's files renamed):
`pbQpDecReqC_codecOk` and `pbQpDecReqC_ownedOk` (`PbDecideRequestCodecOk.lean`) applied to the proofs of
`DecideRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`DecideRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import QuePaxa.Proof.raxos.replica.src.PbDecideRequestCodecOk
public import QuePaxa.Proof.raxos.replica.src.DecideRequest__PbModelSize
public import QuePaxa.Proof.raxos.replica.src.DecideRequest__PbModelAppend
public import QuePaxa.Proof.raxos.replica.src.DecideRequest__PbModelIsInit
public import QuePaxa.Proof.raxos.replica.src.DecideRequest__PbModelIsNil
public import QuePaxa.Proof.raxos.replica.src.DecideRequest__PbModelDecodeField
public import QuePaxa.Proof.raxos.replica.src.DecideRequest__PbModelDecode
public import QuePaxa.Proof.raxos.replica.src.DecideRequest__PbModelUnmarshal
public import QuePaxa.Proof.raxos.replica.src.DecideRequest__PbModelMergeFrom
public import QuePaxa.Proof.raxos.replica.src.DecideRequest__PbModelClone
public import QuePaxa.Proof.raxos.replica.src.DecideRequest__PbModelReset
public import QuePaxa.Proof.raxos.replica.src.PbDecideRequestMarshalFailOk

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

theorem QpxDecideRequest.wp_PbModelSize : QpxDecideRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  QpxDecideRequest.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem QpxDecideRequest.wp_PbModelSizeOwned : QpxDecideRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  QpxDecideRequest.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem QpxDecideRequest.wp_PbModelAppend : QpxDecideRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  QpxDecideRequest.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendString.wp
    models_lab.pbcodec.ValidString.wp

theorem QpxDecideRequest.wp_PbModelDecodeField : QpxDecideRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  QpxDecideRequest.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeBytes.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.ValidUTF8.wp

theorem QpxDecideRequest.wp_PbModelDecode : QpxDecideRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  QpxDecideRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp QpxDecideRequest.wp_PbModelDecodeField

theorem QpxDecideRequest.wp_PbModelUnmarshal : QpxDecideRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  QpxDecideRequest.PbModelUnmarshal.wp_proof QpxDecideRequest.wp_PbModelDecode

theorem QpxDecideRequest.wp_PbModelClone : QpxDecideRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  QpxDecideRequest.PbModelClone.wp_proof QpxDecideRequest.PbModelMergeFrom.wp_proof

/-- **`raxos.replica.src.DecideRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbQpDecReqC_codecOk_linked : PbCodecOk (pbQpDecReqC (GF := GF)) :=
  pbQpDecReqC_codecOk QpxDecideRequest.wp_PbModelSize QpxDecideRequest.wp_PbModelAppend
    QpxDecideRequest.PbModelIsInit.wp_proof QpxDecideRequest.PbModelIsNil.wp_proof QpxDecideRequest.wp_PbModelUnmarshal
    QpxDecideRequest.wp_PbModelClone

/-- **`raxos.replica.src.DecideRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbQpDecReqC_ownedOk_linked : PbOwnedOk (pbQpDecReqC (GF := GF)) pbQpDecReqO :=
  pbQpDecReqC_ownedOk QpxDecideRequest.wp_PbModelSizeOwned QpxDecideRequest.wp_PbModelAppend
    QpxDecideRequest.PbModelIsInit.wp_proof QpxDecideRequest.PbModelIsNil.wp_proof QpxDecideRequest.wp_PbModelUnmarshal
    QpxDecideRequest.PbModelReset.wp_proof

open models_lab.pbcodec in
theorem QpxDecideRequest.wp_PbModelAppendFail : QpxDecideRequest.PbModelAppend.specFail (GF := GF) (hG := hG) :=
  QpxDecideRequest.PbModelAppend.wp_proofFail models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendString.wp
    models_lab.pbcodec.ValidString.wp

/-- **`raxos.replica.src.DecideRequest`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`), over its methods' linked proofs. -/
theorem pbQpDecReqC_marshalFailOk_linked : PbMarshalFailOk (pbQpDecReqC (GF := GF)) pbQpDecReqO :=
  pbQpDecReqC_marshalFailOk QpxDecideRequest.wp_PbModelSize QpxDecideRequest.wp_PbModelAppendFail
    QpxDecideRequest.PbModelIsInit.wp_proof

/-- **`raxos.replica.src.DecideRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over
its methods' linked proofs. -/
theorem pbQpDecReqC_exactOk_linked : PbExactOk (pbQpDecReqC (GF := GF)) pbQpDecReqO
    (fun c => (pbQpDecReqC (GF := GF)).data.marshals ((pbQpDecReqC (GF := GF)).data.modelOf c)) :=
  pbQpDecReqC_exactOk QpxDecideRequest.wp_PbModelSize QpxDecideRequest.wp_PbModelSizeOwned QpxDecideRequest.wp_PbModelAppend
    QpxDecideRequest.wp_PbModelAppendFail

end linked

-- the axioms of the checks: Lean's only
#print axioms pbQpDecReqC_codecOk_linked
#print axioms pbQpDecReqC_ownedOk_linked
#print axioms pbQpDecReqC_exactOk_linked
#print axioms pbQpDecReqC_marshalFailOk_linked

end EtcdGrove
end Perennial

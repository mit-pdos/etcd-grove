/-
**`PbCodecOk` and `PbOwnedOk` at `raxos.replica.src.Empty`, closed** (#37 S4 QuePaxa, 2026-12-04, etcdserverpb.LeaseLeasesRequest's files renamed):
`pbQpEmptyC_codecOk` and `pbQpEmptyC_ownedOk` (`PbEmptyCodecOk.lean`) applied to the proofs of
`Empty`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`Empty`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import QuePaxa.Proof.raxos.replica.src.PbEmptyCodecOk
public import QuePaxa.Proof.raxos.replica.src.Empty__PbModelSize
public import QuePaxa.Proof.raxos.replica.src.Empty__PbModelAppend
public import QuePaxa.Proof.raxos.replica.src.Empty__PbModelIsInit
public import QuePaxa.Proof.raxos.replica.src.Empty__PbModelIsNil
public import QuePaxa.Proof.raxos.replica.src.Empty__PbModelDecodeField
public import QuePaxa.Proof.raxos.replica.src.Empty__PbModelDecode
public import QuePaxa.Proof.raxos.replica.src.Empty__PbModelUnmarshal
public import QuePaxa.Proof.raxos.replica.src.Empty__PbModelMergeFrom
public import QuePaxa.Proof.raxos.replica.src.Empty__PbModelClone
public import QuePaxa.Proof.raxos.replica.src.Empty__PbModelReset
public import Proof.google_golang_org.protobuf.proto.PbMarshalFailTotal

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

theorem QpxEmpty.wp_PbModelSize : QpxEmpty.PbModelSize.spec (GF := GF) (hG := hG) :=
  QpxEmpty.PbModelSize.wp_proof
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem QpxEmpty.wp_PbModelSizeOwned : QpxEmpty.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  QpxEmpty.PbModelSize.wp_proofOwned
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem QpxEmpty.wp_PbModelAppend : QpxEmpty.PbModelAppend.spec (GF := GF) (hG := hG) :=
  QpxEmpty.PbModelAppend.wp_proof

theorem QpxEmpty.wp_PbModelDecodeField : QpxEmpty.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  QpxEmpty.PbModelDecodeField.wp_proof
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp

theorem QpxEmpty.wp_PbModelDecode : QpxEmpty.PbModelDecode.spec (GF := GF) (hG := hG) :=
  QpxEmpty.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp QpxEmpty.wp_PbModelDecodeField

theorem QpxEmpty.wp_PbModelUnmarshal : QpxEmpty.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  QpxEmpty.PbModelUnmarshal.wp_proof QpxEmpty.wp_PbModelDecode

theorem QpxEmpty.wp_PbModelClone : QpxEmpty.PbModelClone.spec (GF := GF) (hG := hG) :=
  QpxEmpty.PbModelClone.wp_proof QpxEmpty.PbModelMergeFrom.wp_proof

/-- **`raxos.replica.src.Empty`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbQpEmptyC_codecOk_linked : PbCodecOk (pbQpEmptyC (GF := GF)) :=
  pbQpEmptyC_codecOk QpxEmpty.wp_PbModelSize QpxEmpty.wp_PbModelAppend
    QpxEmpty.PbModelIsInit.wp_proof QpxEmpty.PbModelIsNil.wp_proof QpxEmpty.wp_PbModelUnmarshal
    QpxEmpty.wp_PbModelClone

/-- **`raxos.replica.src.Empty`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbQpEmptyC_ownedOk_linked : PbOwnedOk (pbQpEmptyC (GF := GF)) pbQpEmptyO :=
  pbQpEmptyC_ownedOk QpxEmpty.wp_PbModelSizeOwned QpxEmpty.wp_PbModelAppend
    QpxEmpty.PbModelIsInit.wp_proof QpxEmpty.PbModelIsNil.wp_proof QpxEmpty.wp_PbModelUnmarshal
    QpxEmpty.PbModelReset.wp_proof

/-- **`pbQpEmptyC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbQpEmptyC_marshalFailOk_linked :
    PbMarshalFailOk (pbQpEmptyC (GF := GF)) pbQpEmptyO :=
  pbMarshalFailOk_of_total _ _ pbQpEmptyC_codecOk_linked
    pbQpEmptyC_ownedOk_linked (fun _ => trivial)

/-- **`raxos.replica.src.Empty`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over
its methods' linked proofs. -/
theorem pbQpEmptyC_exactOk_linked : PbExactOk (pbQpEmptyC (GF := GF)) pbQpEmptyO
    (fun c => (pbQpEmptyC (GF := GF)).data.marshals ((pbQpEmptyC (GF := GF)).data.modelOf c)) :=
  pbQpEmptyC_exactOk QpxEmpty.wp_PbModelSize QpxEmpty.wp_PbModelSizeOwned QpxEmpty.wp_PbModelAppend

end linked

-- the axioms of the checks: Lean's only
#print axioms pbQpEmptyC_codecOk_linked
#print axioms pbQpEmptyC_ownedOk_linked
#print axioms pbQpEmptyC_exactOk_linked
#print axioms pbQpEmptyC_marshalFailOk_linked

end EtcdGrove
end Perennial

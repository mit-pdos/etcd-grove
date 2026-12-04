/-
`(*raxos.replica.src.ProposerMessage_Proposal).PbModelAppend(b, cached)` (#37 S4 QuePaxa, 2026-12-04, pb37-h-qpx4, `DecideResponse`'s files with `RecorderResponse.Proposal`'s scalars and strings before the elements): appends `qpPmPropEnc c` and returns
`nil`: each present sub-message's tag, its size (its `PbModelSize(cached)`, under its witness when cached)
and its encoding (its `PbModelAppend`), whose length is that size (so the size check passes). Over the
level's fields at any fraction and its frozen sub-messages, so that it serves a frozen and an owned
message alike. The message must marshal (`qpPmPropMarshals`: every string of `Ids` valid UTF-8, else the
method appends the first invalid one and returns an error, `ValidString`; every element's `Id` and messages
valid UTF-8, else an element's `PbModelAppend` returns an error, which is returned) and the result fit an `int`
(`bs.length + qpPmPropSize c < 2^48`). Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage_Proposal

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI EtcdPb QpxPb

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev QpxProposerMessage_Proposal.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq d1 ds du : DFrac) (s1 ss : GoSlice) (ps : List Loc) (us : GoSlice) (c : QpPmPropC)
    (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null → qpPmPropMarshals c →
  bs.length + qpPmPropSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      qpPmPropFields l dq s1 c ∗ s1 ↦*{d1} c.ids ∗
      l.[raxos.replica.src.ProposerMessage_Proposal, go!"ClientBatches"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      ([∗list] p;k ∈ ps;c.batches, qpPmBatchRoC p k) ∗
      (if cached then qpPmPropSubFresh ps c else True) ∗
      l.[raxos.replica.src.ProposerMessage_Proposal, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType raxos.replica.src.ProposerMessage_Proposal.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      qpPmPropFields l dq s1 c ∗ s1 ↦*{d1} c.ids ∗
      l.[raxos.replica.src.ProposerMessage_Proposal, go!"ClientBatches"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      l.[raxos.replica.src.ProposerMessage_Proposal, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ qpPmPropEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

end spec

end EtcdGrove
end Perennial

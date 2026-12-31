/-
`(*raxos.replica.src.ProposerMessage_Proposal).PbModelAppend(b, cached)` (#37 S4 QuePaxa, 2026-12-04, pb37-h-qpx4, `DecideResponse`'s files with `RecorderResponse.Proposal`'s scalars and strings before the elements): appends `qpPmPropEnc c` and returns
`nil`: each present sub-message's tag, its size (its `PbModelSize(cached)`, under its witness when cached)
and its encoding (its `PbModelAppend`), whose length is that size (so the size check passes). Over the
level's fields at any fraction and its frozen sub-messages, so that it serves a frozen and an owned
message alike. The message must marshal (`qpPmPropMarshals`: every string of `Ids` valid UTF-8, else the
method appends the first invalid one and returns an error, `ValidString`; every element's `Id` and messages
valid UTF-8, else an element's `PbModelAppend` returns an error, which is returned) and the result fit an `int`
(`bs.length + qpPmPropSize c < 2^48`). Lean-first.

`specFail` (#37, `PbMarshalFailOk`, 2026-12-05): the same call at any content: the method returns `nil`
only if the content marshals (`qpPmPropMarshals`: its `Ids` and every batch's `Id` and messages valid UTF-8; a sub-message's failing append returns its error, as a failing check
does); the fields and the buffer come back, and `b`'s array (`sliceKeep`).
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

/-- See the file header (`specFail`). -/
abbrev QpxProposerMessage_Proposal.PbModelAppend.specFail : Prop :=
  ∀ (l : Loc) (dq d1 ds du : DFrac) (s1 ss : GoSlice) (ps : List Loc) (us : GoSlice) (c : QpPmPropC)
    (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null → bs.length + qpPmPropSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      qpPmPropFields l dq s1 c ∗ s1 ↦*{d1} c.ids ∗
      l.[raxos.replica.src.ProposerMessage_Proposal, go!"ClientBatches"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      ([∗list] p;k ∈ ps;c.batches, qpPmBatchRoC p k) ∗
      (if cached then qpPmPropSubFresh ps c else True) ∗
      l.[raxos.replica.src.ProposerMessage_Proposal, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType raxos.replica.src.ProposerMessage_Proposal.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      qpPmPropFields l dq s1 c ∗ s1 ↦*{d1} c.ids ∗
      l.[raxos.replica.src.ProposerMessage_Proposal, go!"ClientBatches"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      l.[raxos.replica.src.ProposerMessage_Proposal, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (∃ (bs' : List w8), b' ↦* bs' ∗ ownSliceCap w8 b' (DFrac.own 1)) ∗ sliceKeep w8 b b' ∗
      ⌜err = GoInterface.nil → qpPmPropMarshals c⌝ }}

/-- `specExact`: at every size and content: if the method returns `nil`, `b'` is `b` with exactly `qpPmPropEnc c` appended (its
size check compares what a sub-message appended with the size it wrote) and `c` marshals. The sub-messages' witnesses,
each guarded by its own size, are asked only so that a cached size call of one stores no stale size. -/
abbrev QpxProposerMessage_Proposal.PbModelAppend.specExact : Prop :=
  ∀ (l : Loc) (dq d1 ds du : DFrac) (s1 ss : GoSlice) (ps : List Loc) (us : GoSlice) (c : QpPmPropC)
    (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      qpPmPropFields l dq s1 c ∗ s1 ↦*{d1} c.ids ∗
      l.[raxos.replica.src.ProposerMessage_Proposal, go!"ClientBatches"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      ([∗list] p;k ∈ ps;c.batches, qpPmBatchRoC p k) ∗
      (if cached then qpPmPropSubFresh ps c else True) ∗
      l.[raxos.replica.src.ProposerMessage_Proposal, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType raxos.replica.src.ProposerMessage_Proposal.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      qpPmPropFields l dq s1 c ∗ s1 ↦*{d1} c.ids ∗
      l.[raxos.replica.src.ProposerMessage_Proposal, go!"ClientBatches"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      l.[raxos.replica.src.ProposerMessage_Proposal, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (⌜err = GoInterface.nil⌝ -∗
        b' ↦* (bs ++ qpPmPropEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗
        ⌜qpPmPropMarshals c⌝) }}

end spec

end EtcdGrove
end Perennial

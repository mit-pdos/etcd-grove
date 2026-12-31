/-
`(*raxos.replica.src.ProposerMessage_ClientBatch).PbModelAppend(b, cached)` (#37 S4 QuePaxa, 2026-12-04, Decisions' files renamed (from etcdserverpb.LeaseLeasesResponse's), by the S4.1 recipe): appends `qpPmBatchEnc c` and returns
`nil`: each present sub-message's tag, its size (its `PbModelSize(cached)`, under its witness when cached)
and its encoding (its `PbModelAppend`), whose length is that size (so the size check passes). Over the
level's fields at any fraction and its frozen sub-messages, so that it serves a frozen and an owned
message alike. The message must marshal (its `Id` and every element's string valid UTF-8: else the
method or an element's `PbModelAppend` returns an error) and the result fit an `int`
(`bs.length + qpPmBatchSize c < 2^48`). Lean-first.

`specFail` (#37, `PbMarshalFailOk`, 2026-12-05): the same call at any content: the method returns `nil`
only if `Id` and every message's `Message` are valid UTF-8 (a message's failing append returns its
error; the fields and the buffer come back, and `b`'s array: `sliceKeep`).
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage_ClientBatch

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
abbrev QpxProposerMessage_ClientBatch.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq ds du : DFrac) (ss : GoSlice) (ps : List Loc) (us : GoSlice) (c : QpPmBatchC)
    (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null →
  (models_lab.pbcodec.utf8Valid c.id = true ∧ ∀ k ∈ c.msgs, models_lab.pbcodec.utf8Valid k.name = true) →
  bs.length + qpPmBatchSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[raxos.replica.src.ProposerMessage_ClientBatch, go!"Sender"] ↦{dq} c.sender ∗
      l.[raxos.replica.src.ProposerMessage_ClientBatch, go!"Id"] ↦{dq} c.id ∗
      l.[raxos.replica.src.ProposerMessage_ClientBatch, go!"Messages"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      ([∗list] p;k ∈ ps;c.msgs, qpPmSingleRoC p k) ∗
      (if cached then qpPmBatchSubFresh ps c else True) ∗
      l.[raxos.replica.src.ProposerMessage_ClientBatch, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType raxos.replica.src.ProposerMessage_ClientBatch.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      l.[raxos.replica.src.ProposerMessage_ClientBatch, go!"Sender"] ↦{dq} c.sender ∗
      l.[raxos.replica.src.ProposerMessage_ClientBatch, go!"Id"] ↦{dq} c.id ∗
      l.[raxos.replica.src.ProposerMessage_ClientBatch, go!"Messages"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      l.[raxos.replica.src.ProposerMessage_ClientBatch, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ qpPmBatchEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

/-- See the file header (`specFail`). -/
abbrev QpxProposerMessage_ClientBatch.PbModelAppend.specFail : Prop :=
  ∀ (l : Loc) (dq ds du : DFrac) (ss : GoSlice) (ps : List Loc) (us : GoSlice) (c : QpPmBatchC)
    (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null →
  bs.length + qpPmBatchSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[raxos.replica.src.ProposerMessage_ClientBatch, go!"Sender"] ↦{dq} c.sender ∗
      l.[raxos.replica.src.ProposerMessage_ClientBatch, go!"Id"] ↦{dq} c.id ∗
      l.[raxos.replica.src.ProposerMessage_ClientBatch, go!"Messages"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      ([∗list] p;k ∈ ps;c.msgs, qpPmSingleRoC p k) ∗
      (if cached then qpPmBatchSubFresh ps c else True) ∗
      l.[raxos.replica.src.ProposerMessage_ClientBatch, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType raxos.replica.src.ProposerMessage_ClientBatch.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      l.[raxos.replica.src.ProposerMessage_ClientBatch, go!"Sender"] ↦{dq} c.sender ∗
      l.[raxos.replica.src.ProposerMessage_ClientBatch, go!"Id"] ↦{dq} c.id ∗
      l.[raxos.replica.src.ProposerMessage_ClientBatch, go!"Messages"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      l.[raxos.replica.src.ProposerMessage_ClientBatch, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (∃ (bs' : List w8), b' ↦* bs' ∗ ownSliceCap w8 b' (DFrac.own 1)) ∗ sliceKeep w8 b b' ∗
      ⌜err = GoInterface.nil →
        (models_lab.pbcodec.utf8Valid c.id = true ∧ ∀ k ∈ c.msgs, models_lab.pbcodec.utf8Valid k.name = true)⌝ }}

/-- `specExact`: at every size and content, with no freshness: if the method returns `nil`, `b'` is `b` with exactly
`qpPmBatchEnc c` appended (its size check compares what a sub-message appended with the size it wrote) and `c` marshals. -/
abbrev QpxProposerMessage_ClientBatch.PbModelAppend.specExact : Prop :=
  ∀ (l : Loc) (dq ds du : DFrac) (ss : GoSlice) (ps : List Loc) (us : GoSlice) (c : QpPmBatchC)
    (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[raxos.replica.src.ProposerMessage_ClientBatch, go!"Sender"] ↦{dq} c.sender ∗
      l.[raxos.replica.src.ProposerMessage_ClientBatch, go!"Id"] ↦{dq} c.id ∗
      l.[raxos.replica.src.ProposerMessage_ClientBatch, go!"Messages"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      ([∗list] p;k ∈ ps;c.msgs, qpPmSingleRoC p k) ∗
      l.[raxos.replica.src.ProposerMessage_ClientBatch, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType raxos.replica.src.ProposerMessage_ClientBatch.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      l.[raxos.replica.src.ProposerMessage_ClientBatch, go!"Sender"] ↦{dq} c.sender ∗
      l.[raxos.replica.src.ProposerMessage_ClientBatch, go!"Id"] ↦{dq} c.id ∗
      l.[raxos.replica.src.ProposerMessage_ClientBatch, go!"Messages"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      l.[raxos.replica.src.ProposerMessage_ClientBatch, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (⌜err = GoInterface.nil⌝ -∗
        b' ↦* (bs ++ qpPmBatchEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗
        ⌜(models_lab.pbcodec.utf8Valid c.id = true ∧ ∀ k ∈ c.msgs, models_lab.pbcodec.utf8Valid k.name = true)⌝) }}

end spec

end EtcdGrove
end Perennial

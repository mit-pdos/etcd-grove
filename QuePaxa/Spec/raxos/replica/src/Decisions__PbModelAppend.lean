/-
`(*raxos.replica.src.Decisions).PbModelAppend(b, cached)` (#37 S4 QuePaxa, 2026-12-04, etcdserverpb.LeaseLeasesResponse's files renamed, by the S4.1 recipe): appends `qpDecsEnc c` and returns
`nil`: each present sub-message's tag, its size (its `PbModelSize(cached)`, under its witness when cached)
and its encoding (its `PbModelAppend`), whose length is that size (so the size check passes). Over the
level's fields at any fraction and its frozen sub-messages, so that it serves a frozen and an owned
message alike. The message must marshal (every element's `ids` valid UTF-8: else an element's
`PbModelAppend` returns an error, which is returned) and the result fit an `int`
(`bs.length + qpDecsSize c < 2^48`). Lean-first.

`specFail` (#37, `PbMarshalFailOk`, 2026-12-05): the same call at any content: the method returns `nil`
only if the content marshals (every slot's `Ids` valid UTF-8; a sub-message's failing append returns its error, as a failing check
does); the fields and the buffer come back, and `b`'s array (`sliceKeep`).
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbDecisions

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
abbrev QpxDecisions.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq ds du : DFrac) (ss : GoSlice) (ps : List Loc) (us : GoSlice) (c : QpDecsC)
    (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null → (∀ k ∈ c.slots, ∀ s ∈ k.ids, models_lab.pbcodec.utf8Valid s = true) →
  bs.length + qpDecsSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[raxos.replica.src.Decisions, go!"DecidedSlots"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      ([∗list] p;k ∈ ps;c.slots, qpDecSlotRoC p k) ∗
      (if cached then qpDecsSubFresh ps c else True) ∗
      l.[raxos.replica.src.Decisions, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType raxos.replica.src.Decisions.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      l.[raxos.replica.src.Decisions, go!"DecidedSlots"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      l.[raxos.replica.src.Decisions, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ qpDecsEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

/-- See the file header (`specFail`). -/
abbrev QpxDecisions.PbModelAppend.specFail : Prop :=
  ∀ (l : Loc) (dq ds du : DFrac) (ss : GoSlice) (ps : List Loc) (us : GoSlice) (c : QpDecsC)
    (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null → bs.length + qpDecsSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[raxos.replica.src.Decisions, go!"DecidedSlots"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      ([∗list] p;k ∈ ps;c.slots, qpDecSlotRoC p k) ∗
      (if cached then qpDecsSubFresh ps c else True) ∗
      l.[raxos.replica.src.Decisions, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType raxos.replica.src.Decisions.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      l.[raxos.replica.src.Decisions, go!"DecidedSlots"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      l.[raxos.replica.src.Decisions, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (∃ (bs' : List w8), b' ↦* bs' ∗ ownSliceCap w8 b' (DFrac.own 1)) ∗ sliceKeep w8 b b' ∗
      ⌜err = GoInterface.nil → ∀ k ∈ c.slots, ∀ s ∈ k.ids, models_lab.pbcodec.utf8Valid s = true⌝ }}

/-- `specExact`: at every size and content, with no freshness: if the method returns `nil`, `b'` is `b` with exactly
`qpDecsEnc c` appended (its size check compares what a sub-message appended with the size it wrote) and `c` marshals. -/
abbrev QpxDecisions.PbModelAppend.specExact : Prop :=
  ∀ (l : Loc) (dq ds du : DFrac) (ss : GoSlice) (ps : List Loc) (us : GoSlice) (c : QpDecsC)
    (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[raxos.replica.src.Decisions, go!"DecidedSlots"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      ([∗list] p;k ∈ ps;c.slots, qpDecSlotRoC p k) ∗
      l.[raxos.replica.src.Decisions, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType raxos.replica.src.Decisions.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      l.[raxos.replica.src.Decisions, go!"DecidedSlots"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      l.[raxos.replica.src.Decisions, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (⌜err = GoInterface.nil⌝ -∗
        b' ↦* (bs ++ qpDecsEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ ⌜∀ k ∈ c.slots, ∀ s ∈ k.ids, models_lab.pbcodec.utf8Valid s = true⌝) }}

end spec

end EtcdGrove
end Perennial

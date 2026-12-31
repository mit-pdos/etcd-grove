/-
`(*raxos.replica.src.RecorderResponse).PbModelAppend(b, cached)` (#37 S4 QuePaxa, pb37-h-qpx3): appends `qpRrEnc c` and returns
`nil`: each present sub-message's tag, its size (its `PbModelSize(cached)`, under its witness when cached)
and its encoding (its `PbModelAppend`), whose length is that size (so the size check passes). Over the
level's fields at any fraction and its frozen sub-messages, so that it serves a frozen and an owned
message alike. The result must fit an `int` (`bs.length + qpRrSize c < 2^48`), and the content must marshal
(`qpRrMarshals`: each present `Proposal`'s `PbModelAppend` takes its elements' UTF-8). Lean-first.

`specFail` (#37, `PbMarshalFailOk`, 2026-12-05): the same call at any content: the method returns `nil`
only if the content marshals (`qpRrMarshals`: its `F`'s and `M`'s `Ids` valid UTF-8; a sub-message's failing append returns its error, as a failing check
does); the fields and the buffer come back, and `b`'s array (`sliceKeep`).
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbRecorderResponse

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
abbrev QpxRecorderResponse.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (pk pp : Loc) (us : GoSlice) (c : QpRrC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null → qpRrMarshals c → bs.length + qpRrSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[raxos.replica.src.RecorderResponse, go!"S"] ↦{dq} c.s ∗
      l.[raxos.replica.src.RecorderResponse, go!"F"] ↦{dq} pk ∗ l.[raxos.replica.src.RecorderResponse, go!"M"] ↦{dq} pp ∗
      l.[raxos.replica.src.RecorderResponse, go!"ClientBatchesNotFound"] ↦{dq} c.nf ∗
      optQpRrProp pk c.f ∗ optQpRrProp pp c.m ∗ (if cached then qpRrSubFresh pk pp c else True) ∗
      l.[raxos.replica.src.RecorderResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType raxos.replica.src.RecorderResponse.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      l.[raxos.replica.src.RecorderResponse, go!"S"] ↦{dq} c.s ∗
      l.[raxos.replica.src.RecorderResponse, go!"F"] ↦{dq} pk ∗ l.[raxos.replica.src.RecorderResponse, go!"M"] ↦{dq} pp ∗
      l.[raxos.replica.src.RecorderResponse, go!"ClientBatchesNotFound"] ↦{dq} c.nf ∗
      l.[raxos.replica.src.RecorderResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ qpRrEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

/-- See the file header (`specFail`). -/
abbrev QpxRecorderResponse.PbModelAppend.specFail : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (pk pp : Loc) (us : GoSlice) (c : QpRrC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null → bs.length + qpRrSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[raxos.replica.src.RecorderResponse, go!"S"] ↦{dq} c.s ∗
      l.[raxos.replica.src.RecorderResponse, go!"F"] ↦{dq} pk ∗ l.[raxos.replica.src.RecorderResponse, go!"M"] ↦{dq} pp ∗
      l.[raxos.replica.src.RecorderResponse, go!"ClientBatchesNotFound"] ↦{dq} c.nf ∗
      optQpRrProp pk c.f ∗ optQpRrProp pp c.m ∗ (if cached then qpRrSubFresh pk pp c else True) ∗
      l.[raxos.replica.src.RecorderResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType raxos.replica.src.RecorderResponse.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      l.[raxos.replica.src.RecorderResponse, go!"S"] ↦{dq} c.s ∗
      l.[raxos.replica.src.RecorderResponse, go!"F"] ↦{dq} pk ∗ l.[raxos.replica.src.RecorderResponse, go!"M"] ↦{dq} pp ∗
      l.[raxos.replica.src.RecorderResponse, go!"ClientBatchesNotFound"] ↦{dq} c.nf ∗
      l.[raxos.replica.src.RecorderResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (∃ (bs' : List w8), b' ↦* bs' ∗ ownSliceCap w8 b' (DFrac.own 1)) ∗ sliceKeep w8 b b' ∗
      ⌜err = GoInterface.nil → qpRrMarshals c⌝ }}

/-- `specExact`: at every size and content, with no freshness: if the method returns `nil`, `b'` is `b` with exactly
`qpRrEnc c` appended (its size check compares what a sub-message appended with the size it wrote) and `c` marshals. -/
abbrev QpxRecorderResponse.PbModelAppend.specExact : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (pk pp : Loc) (us : GoSlice) (c : QpRrC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[raxos.replica.src.RecorderResponse, go!"S"] ↦{dq} c.s ∗
      l.[raxos.replica.src.RecorderResponse, go!"F"] ↦{dq} pk ∗ l.[raxos.replica.src.RecorderResponse, go!"M"] ↦{dq} pp ∗
      l.[raxos.replica.src.RecorderResponse, go!"ClientBatchesNotFound"] ↦{dq} c.nf ∗
      optQpRrProp pk c.f ∗ optQpRrProp pp c.m ∗
      l.[raxos.replica.src.RecorderResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType raxos.replica.src.RecorderResponse.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      l.[raxos.replica.src.RecorderResponse, go!"S"] ↦{dq} c.s ∗
      l.[raxos.replica.src.RecorderResponse, go!"F"] ↦{dq} pk ∗ l.[raxos.replica.src.RecorderResponse, go!"M"] ↦{dq} pp ∗
      l.[raxos.replica.src.RecorderResponse, go!"ClientBatchesNotFound"] ↦{dq} c.nf ∗
      l.[raxos.replica.src.RecorderResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (⌜err = GoInterface.nil⌝ -∗
        b' ↦* (bs ++ qpRrEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ ⌜qpRrMarshals c⌝) }}

end spec

end EtcdGrove
end Perennial

/-
`(*raxos.replica.src.ProposerMessage).PbModelAppend(b, cached)` (#37 S4 QuePaxa, pb37-h-qpx5; `RecorderResponse`'s with
`Decisions`' elements): appends `qpPmEnc c` and returns `nil`: each present sub-message's tag, its size (its `PbModelSize(cached)`, under its witness when cached)
and its encoding (its `PbModelAppend`), whose length is that size (so the size check passes). Over the
level's fields at any fraction and its frozen sub-messages, so that it serves a frozen and an owned
message alike. The result must fit an `int` (`bs.length + qpPmSize c < 2^48`), and the content must marshal
(`qpPmMarshals`: the `Proposal`'s `PbModelAppend` takes its own `qpPmPropMarshals`, each `DecidedSlot`'s its
strings' UTF-8; else one of them returns an error, which is returned). Lean-first.

`specFail` (#37, `PbMarshalFailOk`, 2026-12-05): the same call at any content: the method returns `nil`
only if the content marshals (`qpPmMarshals`: its `P`'s and every slot's strings valid UTF-8; a sub-message's failing append returns its error, as a failing check
does); the fields and the buffer come back, and `b`'s array (`sliceKeep`).
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage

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
abbrev QpxProposerMessage.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq ds du : DFrac) (pk : Loc) (ss : GoSlice) (ps : List Loc) (us : GoSlice) (c : QpPmC)
    (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null → qpPmMarshals c → bs.length + qpPmSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[raxos.replica.src.ProposerMessage, go!"Sender"] ↦{dq} c.sender ∗
      l.[raxos.replica.src.ProposerMessage, go!"Index"] ↦{dq} c.index ∗
      l.[raxos.replica.src.ProposerMessage, go!"P"] ↦{dq} pk ∗ l.[raxos.replica.src.ProposerMessage, go!"S"] ↦{dq} c.s ∗
      l.[raxos.replica.src.ProposerMessage, go!"DecidedSlots"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      optQpPmProp pk c.p ∗ ([∗list] p;k ∈ ps;c.slots, qpPmSlotRoC p k) ∗
      (if cached then qpPmSubFresh pk ps c else True) ∗
      l.[raxos.replica.src.ProposerMessage, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType raxos.replica.src.ProposerMessage.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      l.[raxos.replica.src.ProposerMessage, go!"Sender"] ↦{dq} c.sender ∗
      l.[raxos.replica.src.ProposerMessage, go!"Index"] ↦{dq} c.index ∗
      l.[raxos.replica.src.ProposerMessage, go!"P"] ↦{dq} pk ∗ l.[raxos.replica.src.ProposerMessage, go!"S"] ↦{dq} c.s ∗
      l.[raxos.replica.src.ProposerMessage, go!"DecidedSlots"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      l.[raxos.replica.src.ProposerMessage, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ qpPmEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

/-- See the file header (`specFail`). -/
abbrev QpxProposerMessage.PbModelAppend.specFail : Prop :=
  ∀ (l : Loc) (dq ds du : DFrac) (pk : Loc) (ss : GoSlice) (ps : List Loc) (us : GoSlice) (c : QpPmC)
    (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null → bs.length + qpPmSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[raxos.replica.src.ProposerMessage, go!"Sender"] ↦{dq} c.sender ∗
      l.[raxos.replica.src.ProposerMessage, go!"Index"] ↦{dq} c.index ∗
      l.[raxos.replica.src.ProposerMessage, go!"P"] ↦{dq} pk ∗ l.[raxos.replica.src.ProposerMessage, go!"S"] ↦{dq} c.s ∗
      l.[raxos.replica.src.ProposerMessage, go!"DecidedSlots"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      optQpPmProp pk c.p ∗ ([∗list] p;k ∈ ps;c.slots, qpPmSlotRoC p k) ∗
      (if cached then qpPmSubFresh pk ps c else True) ∗
      l.[raxos.replica.src.ProposerMessage, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType raxos.replica.src.ProposerMessage.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      l.[raxos.replica.src.ProposerMessage, go!"Sender"] ↦{dq} c.sender ∗
      l.[raxos.replica.src.ProposerMessage, go!"Index"] ↦{dq} c.index ∗
      l.[raxos.replica.src.ProposerMessage, go!"P"] ↦{dq} pk ∗ l.[raxos.replica.src.ProposerMessage, go!"S"] ↦{dq} c.s ∗
      l.[raxos.replica.src.ProposerMessage, go!"DecidedSlots"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      l.[raxos.replica.src.ProposerMessage, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (∃ (bs' : List w8), b' ↦* bs' ∗ ownSliceCap w8 b' (DFrac.own 1)) ∗ sliceKeep w8 b b' ∗
      ⌜err = GoInterface.nil → qpPmMarshals c⌝ }}

/-- `specExact`: at every size and content: if the method returns `nil`, `b'` is `b` with exactly `qpPmEnc c` appended (its
size check compares what a sub-message appended with the size it wrote) and `c` marshals. The sub-messages' witnesses,
each guarded by its own size, are asked only so that a cached size call of one stores no stale size. -/
abbrev QpxProposerMessage.PbModelAppend.specExact : Prop :=
  ∀ (l : Loc) (dq ds du : DFrac) (pk : Loc) (ss : GoSlice) (ps : List Loc) (us : GoSlice) (c : QpPmC)
    (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[raxos.replica.src.ProposerMessage, go!"Sender"] ↦{dq} c.sender ∗
      l.[raxos.replica.src.ProposerMessage, go!"Index"] ↦{dq} c.index ∗
      l.[raxos.replica.src.ProposerMessage, go!"P"] ↦{dq} pk ∗ l.[raxos.replica.src.ProposerMessage, go!"S"] ↦{dq} c.s ∗
      l.[raxos.replica.src.ProposerMessage, go!"DecidedSlots"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      optQpPmProp pk c.p ∗ ([∗list] p;k ∈ ps;c.slots, qpPmSlotRoC p k) ∗
      (if cached then qpPmSubFresh pk ps c else True) ∗
      l.[raxos.replica.src.ProposerMessage, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType raxos.replica.src.ProposerMessage.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      l.[raxos.replica.src.ProposerMessage, go!"Sender"] ↦{dq} c.sender ∗
      l.[raxos.replica.src.ProposerMessage, go!"Index"] ↦{dq} c.index ∗
      l.[raxos.replica.src.ProposerMessage, go!"P"] ↦{dq} pk ∗ l.[raxos.replica.src.ProposerMessage, go!"S"] ↦{dq} c.s ∗
      l.[raxos.replica.src.ProposerMessage, go!"DecidedSlots"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      l.[raxos.replica.src.ProposerMessage, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (⌜err = GoInterface.nil⌝ -∗
        b' ↦* (bs ++ qpPmEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗
        ⌜qpPmMarshals c⌝) }}

end spec

end EtcdGrove
end Perennial

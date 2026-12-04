/-
`(*raxos.replica.src.ProposerMessage).PbModelAppend(b, cached)` (#37 S4 QuePaxa, pb37-h-qpx5; `RecorderResponse`'s with
`Decisions`' elements): appends `qpPmEnc c` and returns `nil`: each present sub-message's tag, its size (its `PbModelSize(cached)`, under its witness when cached)
and its encoding (its `PbModelAppend`), whose length is that size (so the size check passes). Over the
level's fields at any fraction and its frozen sub-messages, so that it serves a frozen and an owned
message alike. The result must fit an `int` (`bs.length + qpPmSize c < 2^48`), and the content must marshal
(`qpPmMarshals`: the `Proposal`'s `PbModelAppend` takes its own `qpPmPropMarshals`, each `DecidedSlot`'s its
strings' UTF-8; else one of them returns an error, which is returned). Lean-first.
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

end spec

end EtcdGrove
end Perennial

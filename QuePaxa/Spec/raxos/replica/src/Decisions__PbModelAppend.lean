/-
`(*raxos.replica.src.Decisions).PbModelAppend(b, cached)` (#37 S4 QuePaxa, 2026-12-04, etcdserverpb.LeaseLeasesResponse's files renamed, by the S4.1 recipe): appends `qpDecsEnc c` and returns
`nil`: each present sub-message's tag, its size (its `PbModelSize(cached)`, under its witness when cached)
and its encoding (its `PbModelAppend`), whose length is that size (so the size check passes). Over the
level's fields at any fraction and its frozen sub-messages, so that it serves a frozen and an owned
message alike. The message must marshal (every element's `ids` valid UTF-8: else an element's
`PbModelAppend` returns an error, which is returned) and the result fit an `int`
(`bs.length + qpDecsSize c < 2^48`). Lean-first.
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

end spec

end EtcdGrove
end Perennial

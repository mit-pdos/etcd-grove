/-
`(*raxos.replica.src.RecorderResponse_Proposal).PbModelAppend(b, cached)` (#37 S4 QuePaxa, 2026-12-04, pb37-h-qpx2, `Decisions_DecidedSlot`'s files with three `int64`s before the strings, by the S4.1 recipe): appends `qpRrPropEnc c`
to `b` and returns `nil` (no message field, so `cached` is not read), the result's array `b`'s when it
fits (`sliceKeep`). Stated over the visible fields and the unknown fields at any fraction
(`qpRrPropFields`), so that it serves a frozen message and an owned one alike. The message must marshal
(every element valid UTF-8: else the method appends the first invalid one and returns an error,
`ValidString`). Lean-first.

`specFail` (#37, `PbMarshalFailOk`, 2026-12-05): the same call at any content: the method returns `nil`
only if every `Ids` element is valid UTF-8 (the fields and the buffer come back, and `b`'s array:
`sliceKeep`).
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbRecorderResponse_Proposal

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
abbrev QpxRecorderResponse_Proposal.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq d1 du : DFrac) (s1 us : GoSlice) (c : QpRrPropC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null → (∀ s ∈ c.ids, models_lab.pbcodec.utf8Valid s = true) →
  {{ qpRrPropFields (GF := GF) l dq s1 c ∗ s1 ↦*{d1} c.ids ∗
      l.[raxos.replica.src.RecorderResponse_Proposal, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType raxos.replica.src.RecorderResponse_Proposal.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      qpRrPropFields l dq s1 c ∗ s1 ↦*{d1} c.ids ∗
      l.[raxos.replica.src.RecorderResponse_Proposal, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ qpRrPropEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

/-- See the file header (`specFail`). -/
abbrev QpxRecorderResponse_Proposal.PbModelAppend.specFail : Prop :=
  ∀ (l : Loc) (dq d1 du : DFrac) (s1 us : GoSlice) (c : QpRrPropC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null →
  {{ qpRrPropFields (GF := GF) l dq s1 c ∗ s1 ↦*{d1} c.ids ∗
      l.[raxos.replica.src.RecorderResponse_Proposal, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType raxos.replica.src.RecorderResponse_Proposal.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      qpRrPropFields l dq s1 c ∗ s1 ↦*{d1} c.ids ∗
      l.[raxos.replica.src.RecorderResponse_Proposal, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (∃ (bs' : List w8), b' ↦* bs' ∗ ownSliceCap w8 b' (DFrac.own 1)) ∗ sliceKeep w8 b b' ∗
      ⌜err = GoInterface.nil → ∀ s ∈ c.ids, models_lab.pbcodec.utf8Valid s = true⌝ }}

end spec

end EtcdGrove
end Perennial

/-
`(*raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage).PbModelAppend(b, cached)` (#37 S4 QuePaxa, 2026-12-04, etcdserverpb.AuthRoleAddRequest's files renamed, by the S4.1 recipe): appends `qpPmSingleEnc c`
to `b` and returns `nil` (no message field, so `cached` is not read), the result's array `b`'s when it
fits (`sliceKeep`). Stated over the visible fields and the unknown fields at any fraction
(`qpPmSingleFields`), so that it serves a frozen message and an owned one alike. The message must marshal
(its `Message` valid UTF-8: else the method appends it and returns an error, `ValidString`). Lean-first.

`specFail` (#37, `PbMarshalFailOk`, 2026-12-05): the same call at any content: the method returns `nil`
only if `Message` is valid UTF-8 (the fields and the buffer come back, and `b`'s array: `sliceKeep`).
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage_ClientBatch_SingleMessage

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
abbrev QpxProposerMessage_ClientBatch_SingleMessage.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (us : GoSlice) (c : QpPmSingleC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null → models_lab.pbcodec.utf8Valid c.name = true →
  {{ qpPmSingleFields (GF := GF) l dq c ∗
      l.[raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      qpPmSingleFields l dq c ∗
      l.[raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ qpPmSingleEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

/-- See the file header (`specFail`). -/
abbrev QpxProposerMessage_ClientBatch_SingleMessage.PbModelAppend.specFail : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (us : GoSlice) (c : QpPmSingleC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null →
  {{ qpPmSingleFields (GF := GF) l dq c ∗
      l.[raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      qpPmSingleFields l dq c ∗
      l.[raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (∃ (bs' : List w8), b' ↦* bs' ∗ ownSliceCap w8 b' (DFrac.own 1)) ∗ sliceKeep w8 b b' ∗
      ⌜err = GoInterface.nil → models_lab.pbcodec.utf8Valid c.name = true⌝ }}

end spec

end EtcdGrove
end Perennial

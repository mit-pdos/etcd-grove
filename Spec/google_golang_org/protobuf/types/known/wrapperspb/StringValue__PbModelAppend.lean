/-
`(*wrapperspb.StringValue).PbModelAppend(b, cached)` (#37 S4.3, 2026-12-04, pb37-h-s43p: QuePaxa's `DecideResponse.ClientBatch.SingleMessage` files renamed, themselves `etcdserverpb.AuthRoleAddRequest`'s, by the S4.1 recipe): appends `strValEnc c`
to `b` and returns `nil` (no message field, so `cached` is not read), the result's array `b`'s when it
fits (`sliceKeep`). Stated over the visible fields and the unknown fields at any fraction
(`strValFields`), so that it serves a frozen message and an owned one alike. The message must marshal
(its `Value` valid UTF-8: else the method appends it and returns an error, `ValidString`). Lean-first.

`specFail` (#37, `PbMarshalFailOk`, 2026-12-04): the same call at any content, its `Value` UTF-8 or not:
the method returns `nil` only if `Value` is valid UTF-8 (the fields and the buffer come back, and `b`'s
array: `sliceKeep`).
-/
module

public import Proof.google_golang_org.protobuf.types.known.wrapperspb.PbStringValue

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI google_golang_org.protobuf.types.known EtcdPb WrappersPb

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev StringValue.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (us : GoSlice) (c : StrValC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null → models_lab.pbcodec.utf8Valid c.value = true →
  {{ strValFields (GF := GF) l dq c ∗
      l.[wrapperspb.StringValue, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType wrapperspb.StringValue.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      strValFields l dq c ∗
      l.[wrapperspb.StringValue, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ strValEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

/-- See the file header (`specFail`). -/
abbrev StringValue.PbModelAppend.specFail : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (us : GoSlice) (c : StrValC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null →
  {{ strValFields (GF := GF) l dq c ∗
      l.[wrapperspb.StringValue, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType wrapperspb.StringValue.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      strValFields l dq c ∗
      l.[wrapperspb.StringValue, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (∃ (bs' : List w8), b' ↦* bs' ∗ ownSliceCap w8 b' (DFrac.own 1)) ∗ sliceKeep w8 b b' ∗
      ⌜err = GoInterface.nil → models_lab.pbcodec.utf8Valid c.value = true⌝ }}

end spec

end EtcdGrove
end Perennial

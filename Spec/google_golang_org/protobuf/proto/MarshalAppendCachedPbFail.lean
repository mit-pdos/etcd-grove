/-
`proto.MarshalOptions{UseCachedSize: true}.MarshalAppend` of a message type at a content that does not
marshal, the message holding `pbFailFresh` (#37, `PbMarshalFailOk`, 2026-12-04; `PbFailFresh.lean`): the
failing sibling of `proto.MarshalAppendCachedPb.spec`. A theorem, proved generically. For grpc's
`codecV2.Marshal` of a frozen message on its failing branch, at or above the buffer-pooling threshold.
**The call's form** is `proto.MarshalAppendCachedPb`'s. Lean-first.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbFailFresh
public import Spec.google_golang_org.protobuf.proto.MarshalAppendCachedRecord

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`o.MarshalAppend(b, m)`, `o` holding `{UseCachedSize: true}`, of a frozen `*T` of a `PbCodecOk` type
holding a wire content `c` that does not marshal, with `pbFailFresh`**: a non-`nil` error. As
`proto.MarshalCachedPbFail.spec`, appending to `b`. **The buffer comes back** (`b'`, owned with its
capacity: `PbMarshalFailOk`'s failing append gives it back), and with it `b`'s array: `b'` has `b`'s
array and capacity, or `b` is owned again (its contents unspecified), as the success spec's disjunction
(`PbMarshalFailOk`'s `sliceKeep`, through `sliceKeep_ptr`), for grpc's `codecV2.Marshal`, which puts the
pooled `*[]byte` back (`pool.Put(buf)`) on error. The size bound is `proto.MarshalAppendCachedPb.spec`'s. -/
abbrev proto.MarshalAppendCachedPbFail.spec : Prop :=

  ∀ (I : PbTypeC GF), PbCodecOk I →
  ∀ (o : Loc) (dq : DFrac) (l : Loc) (c : I.data.C) (b : GoSlice) (xs : List w8),
  ¬ I.data.marshals (I.data.modelOf c) → xs.length + I.data.size c < 2 ^ 47 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗
      o ↦{dq} cachedSizeOpts ∗ I.data.roC l c ∗ pbFailFresh I l c ∗
      b ↦* xs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (o @!! go.GoType.PointerType google_golang_org.protobuf.proto.MarshalOptions.ty
      @!! go!"MarshalAppend")) (Val #b))
      (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #l)))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      o ↦{dq} cachedSizeOpts ∗ (∃ (bs' : List w8), b' ↦* bs' ∗ ownSliceCap w8 b' (DFrac.own 1)) ∗
      (⌜b'.ptr = b.ptr ∧ b'.cap = b.cap⌝ ∨ ∃ (ys : List w8), b ↦* ys ∗ ownSliceCap w8 b (DFrac.own 1)) ∗
      ⌜err ≠ GoInterface.nil⌝ }}

end spec

end EtcdGrove
end Perennial

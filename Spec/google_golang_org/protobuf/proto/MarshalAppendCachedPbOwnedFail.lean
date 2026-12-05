/-
`proto.MarshalOptions{UseCachedSize: true}.MarshalAppend` of an owned message whose caches are fresh, at a
content that does not marshal (#37, `PbMarshalFailOk`, 2026-12-04): the failing sibling of
`proto.MarshalAppendCachedPbOwned.spec`. A theorem, proved generically. For grpc's `codecV2.Marshal` of a
request the client owns, on its failing branch, at or above the buffer-pooling threshold. **The call's
form** is `proto.MarshalAppendCachedPb`'s. Lean-first.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbMarshalFailOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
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

/-- **`o.MarshalAppend(b, m)`, `o` holding `{UseCachedSize: true}`, of an owned `*T` holding a wire content
`c` that does not marshal, with every cache fresh** (`ownCFresh`, taken and given back): a non-`nil`
error. As `proto.MarshalCachedPbOwnedFail.spec`, appending to `b`; the buffer and `b`'s array come
back (`proto.MarshalAppendCachedPbFail.spec`'s reason). The size bound is
`proto.MarshalAppendCachedPbOwned.spec`'s. -/
abbrev proto.MarshalAppendCachedPbOwnedFail.spec : Prop :=

  ∀ (I : PbTypeC GF), PbCodecOk I → ∀ (O : PbOwned I), PbOwnedOk I O → PbMarshalFailOk I O →
  ∀ (o : Loc) (dq : DFrac) (l : Loc) (c : I.data.C) (b : GoSlice) (xs : List w8),
  ¬ I.data.marshals (I.data.modelOf c) → xs.length + I.data.size c < 2 ^ 47 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗
      o ↦{dq} cachedSizeOpts ∗ O.ownCFresh l c ∗
      b ↦* xs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (o @!! go.GoType.PointerType google_golang_org.protobuf.proto.MarshalOptions.ty
      @!! go!"MarshalAppend")) (Val #b))
      (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #l)))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      o ↦{dq} cachedSizeOpts ∗ O.ownCFresh l c ∗
      (∃ (bs' : List w8), b' ↦* bs' ∗ ownSliceCap w8 b' (DFrac.own 1)) ∗
      (⌜b'.ptr = b.ptr ∧ b'.cap = b.cap⌝ ∨ ∃ (ys : List w8), b ↦* ys ∗ ownSliceCap w8 b (DFrac.own 1)) ∗ ⌜err ≠ GoInterface.nil⌝ }}

end spec

end EtcdGrove
end Perennial

/-
`proto.MarshalOptions{UseCachedSize: true}.MarshalAppend` of an owned message whose caches are fresh
(#37 S4.0, 2026-12-03): the owned variant of `proto.MarshalAppendCachedPb.spec`, over a type whose
generated methods meet `PbCodecOk` and whose owned predicates meet `PbOwnedOk` (`Proof/.../proto/
PbOwned.lean`, proved per type, never asserted). A theorem, proved generically. For grpc's
`codecV2.Marshal` of a request the client owns, at 1 KiB or more (#81 K-a: `proto.Size`
(`proto.SizePbOwned`), then this into a pooled buffer of the size's capacity, whose result codecV2
discards: hence the in-place case), `models/grpc/encoding/proto/proto.go:43-80`. **The call's form** is
`proto.MarshalAppendCachedPb`'s (`o ↦{dq} cachedSizeOpts` on the local's address). Lean-first.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbOwned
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

/-- **`o.MarshalAppend(b, m)`, `o` holding `{UseCachedSize: true}`, of an owned `*T` holding the wire
content `c` with every cache fresh** (`ownCFresh`, as `proto.SizePbOwned` leaves it, taken and given
back), which marshals, with the result's length below `2^47`: appends `c`'s encoding (`pbEncC I c`) to
`b` and returns the result and `nil`. If the result fits `b`'s capacity it is in `b`'s array (the same
pointer and capacity); otherwise it is a fresh array and `b`'s array comes back untouched.

As `proto.MarshalAppendCachedPb.spec` (its docstring: protobuf-go's code, why fresh caches make the
cached size the size and every nested length prefix right), with `roC ∗ pbCacheFresh` (a frozen message,
fresh for good) replaced by `ownCFresh` (an owned one, fresh while it is not written): the call stores
only `cacheStore` of each level's size, so the message comes back fresh. **Premises**:
`proto.SizePbOwned.spec`'s (`PbCodecOk I` for the dispatch, `PbOwnedOk I O`). -/
abbrev proto.MarshalAppendCachedPbOwned.spec : Prop :=
  ∀ (I : PbTypeC GF), PbCodecOk I → ∀ (O : PbOwned I), PbOwnedOk I O →
  ∀ (o : Loc) (dq : DFrac) (l : Loc) (c : I.data.C) (b : GoSlice) (xs : List w8),
  I.data.marshals (I.data.modelOf c) → xs.length + I.data.size c < 2 ^ 47 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗
      o ↦{dq} cachedSizeOpts ∗ O.ownCFresh l c ∗
      b ↦* xs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (o @!! go.GoType.PointerType google_golang_org.protobuf.proto.MarshalOptions.ty
      @!! go!"MarshalAppend")) (Val #b))
      (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #l)))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      o ↦{dq} cachedSizeOpts ∗ O.ownCFresh l c ∗
      b' ↦* (xs ++ pbEncC I c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗
      (⌜(xs ++ pbEncC I c).length ≤ uint.nat b.cap ∧ b'.ptr = b.ptr ∧ b'.cap = b.cap⌝ ∨
        ⌜uint.nat b.cap < (xs ++ pbEncC I c).length⌝ ∗ b ↦* xs ∗ ownSliceCap w8 b (DFrac.own 1)) }}

end spec

end EtcdGrove
end Perennial

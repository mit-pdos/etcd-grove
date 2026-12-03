/-
`proto.MarshalOptions{UseCachedSize: true}.Marshal` of an owned message whose caches are fresh (#37
S4.0, 2026-12-03): the owned variant of `proto.MarshalCachedPb.spec`, over a type whose generated
methods meet `PbCodecOk` and whose owned predicates meet `PbOwnedOk` (`Proof/.../proto/PbOwned.lean`,
proved per type, never asserted). A theorem, proved generically. For grpc's `codecV2.Marshal` of a
request the client owns, below its buffer-pooling threshold (#81 K-a: `proto.Size`
(`proto.SizePbOwned`), then this when `mem.IsBelowBufferPoolingThreshold(size)`, 1 KiB),
`models/grpc/encoding/proto/proto.go:43-80`. **The call's form** is `proto.MarshalCachedPb`'s. Lean-first.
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

/-- **`o.Marshal(m)`, `o` holding `{UseCachedSize: true}`, of an owned `*T` holding the wire content `c`
with every cache fresh** (`ownCFresh`, as `proto.SizePbOwned` leaves it, taken and given back), which
marshals, with its size below `2^48`: a fresh slice of its encoding `pbEncC I c`, and `nil`; not `nil`
for a non-nil `*T`.

As `proto.MarshalCachedPb.spec` (its docstring: protobuf-go's code), with `roC ∗ pbCacheFresh` replaced
by `ownCFresh` (`proto.MarshalAppendCachedPbOwned.spec`'s reason). **Premises**:
`proto.SizePbOwned.spec`'s (`PbCodecOk I` for the dispatch, `PbOwnedOk I O`). -/
abbrev proto.MarshalCachedPbOwned.spec : Prop :=
  ∀ (I : PbTypeC GF), PbCodecOk I → ∀ (O : PbOwned I), PbOwnedOk I O →
  ∀ (o : Loc) (dq : DFrac) (l : Loc) (c : I.data.C),
  I.data.marshals (I.data.modelOf c) → I.data.size c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗
      o ↦{dq} cachedSizeOpts ∗ O.ownCFresh l c }}
    (App (Val (o @!! go.GoType.PointerType google_golang_org.protobuf.proto.MarshalOptions.ty
      @!! go!"Marshal"))
      (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #l)))
  {{ (d : GoSlice), RET (PairV #d #(GoInterface.nil));
      o ↦{dq} cachedSizeOpts ∗ O.ownCFresh l c ∗
      d ↦* pbEncC I c ∗ ownSliceCap w8 d (DFrac.own 1) ∗ ⌜l ≠ null → d ≠ slice.nil⌝ }}

end spec

end EtcdGrove
end Perennial

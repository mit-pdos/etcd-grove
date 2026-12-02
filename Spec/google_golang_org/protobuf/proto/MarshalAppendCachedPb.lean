/-
`proto.MarshalOptions{UseCachedSize: true}.MarshalAppend` of a registered message type at its wire
content, its owner holding the message's cache token with every level fresh (#37 S3, the cache mode
`excl`; DRAFT for review, branch `pb37-cached`, 2026-12-02): the trust boundary (protobuf-go is
names-only), over a registered pair (`pbModelOf`, `InvProto.lean`) and the token of `PbCacheExcl.lean`.
The generic form of `proto.MarshalAppendCachedRecord.spec` (at `walpb.Record` only, on `roC` alone).
For grpc's `codecV2.Marshal` (`proto.Size`, then this, #81 K-a). Lean-first.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCacheExcl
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

/-- **`o.MarshalAppend(b, m)`, `o` holding `{UseCachedSize: true}`, of a frozen `*T` of a registered
type holding the wire content `c`**, which marshals, its owner holding the cache token with every level
fresh (`pbCacheFresh`, as `proto.SizePbExcl` leaves it), with the result's length below `2^47`: appends
`c`'s encoding (`pbEncC I c`) to `b` and returns the result and `nil`, the token given back unchanged (so
one message can be sent again). If the result fits `b`'s capacity it is in `b`'s array (the same pointer
and capacity); otherwise it is a fresh array and `b`'s array comes back untouched.

Against protobuf-go v1.36.12: `MarshalAppend` (`proto/encode.go:153-161`) returns `marshal(b, …).Buf`.
`marshal` (`:174-210`) first sizes the message with `UseCachedSize` (`:184-188`): `sizePointer` returns
the top level's cache minus one when it is above 0 (`internal/impl/encode.go:52-58`), else recomputes
(`:60`, `:63-131`) reading the nested levels' caches the same way and storing `cacheStore`; fresh caches
make that the size, so `b` is regrown exactly when the result does not fit (`:189-192`, `make` + `copy`:
`b`'s array is only read). The marshal pass appends (Go's `append`, `protowire.Append*`), and at every
nested message (`internal/impl/codec_field.go:163-172`, repeated `:420-433`) appends the level's
`sizePointer` (its cache minus one, or a recomputation stored as `cacheStore`) as the length prefix, then
the level's bytes, then checks the prefix against them (`:169-170`, `:431-432`): a stale nested cache
fails the call (`SizeMismatchError`, wrapped at `proto/encode.go:199-203`, and a nil slice), never wrong
bytes. Fresh nested caches make every prefix right, so the call succeeds; every store it makes is
`cacheStore` of the level's size, the value already there (a level holds 0 only past `MaxInt32 - 1`, and
is recomputed to 0 again), so the token comes back fresh. It fails otherwise only on a missing required
field or invalid UTF-8 in a proto3 string, which `marshals` excludes (`AllowPartial` false:
`checkInitialized`, `:206-209`).

**Why `pbCacheFresh`, not `roC` alone** (#37's S3 design, D-A, D-C): a frozen message may hold nested
caches stored before it was frozen, and a concurrent `UseCachedSize` call by another thread holding
`roC` can store a stale-derived parent cache after the owner's `Size` refreshed it
(`TestConcurrentDefaultMarshalOverStaleChild`); either makes this call fail. The token excludes both.
Concurrent readers of `m`'s fields, and other threads' uncached `Size`/default `Marshal` (`roC` alone),
are fine: they read fields and store the same cache values (`TestCachedSizeExclusiveOwner` of this
branch). The size bound is `proto.MarshalAppendPb.spec`'s (the grown allocation below `maxAlloc`). -/
abbrev proto.MarshalAppendCachedPb.spec : Prop :=
  ∀ (I : PbTypeC GF), pbModelOf GF I.data.ty = some I →
  ∀ (o : Loc) (dq : DFrac) (l : Loc) (c : I.data.C) (b : GoSlice) (xs : List w8),
  I.data.marshals (I.data.modelOf c) → xs.length + I.data.size c < 2 ^ 47 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗
      o ↦{dq} cachedSizeOpts ∗ I.data.roC l c ∗ pbCacheFresh I l c ∗
      b ↦* xs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (o @!! go.GoType.PointerType google_golang_org.protobuf.proto.MarshalOptions.ty
      @!! go!"MarshalAppend")) (Val #b))
      (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #l)))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      o ↦{dq} cachedSizeOpts ∗ pbCacheFresh I l c ∗
      b' ↦* (xs ++ pbEncC I c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗
      (⌜(xs ++ pbEncC I c).length ≤ uint.nat b.cap ∧ b'.ptr = b.ptr ∧ b'.cap = b.cap⌝ ∨
        ⌜uint.nat b.cap < (xs ++ pbEncC I c).length⌝ ∗ b ↦* xs ∗ ownSliceCap w8 b (DFrac.own 1)) }}

end spec

end EtcdGrove
end Perennial

/-
`proto.MarshalOptions{UseCachedSize: true}.MarshalAppend` of a message type at its wire
content, every level of the message fresh for good (#37 S3, design (B), 2026-12-02; a theorem since
2026-12-03, over the protobuf model and the type's `PbCodecOk`), over a message type meeting `PbCodecOk`
(`PbCodecOk.lean`; until #37 S5 a registered pair, `pbModelOf`) and the generic, persistent freshness witness of `PbCacheFresh.lean` (as
`proto.SizePbFresh` gives it).
The generic form of `proto.MarshalAppendCachedRecord.spec` (at `walpb.Record` only, on `roC` alone).
For grpc's `codecV2.Marshal` (#81 K-a: `proto.Size`, then this at 1 KiB or more, into a pooled buffer of
the size's capacity; `proto.MarshalCachedPb` below), `models/grpc/encoding/proto/proto.go:43-80`.
**The call's form**: `marshalOptions := proto.MarshalOptions{UseCachedSize: true}` is a local variable
and `marshalOptions.MarshalAppend(b, m)` a value-receiver call on it, which goose translates as a call of
the method through the variable's address (`MethodResolve (PointerType MarshalOptions) "MarshalAppend"`
applied to the local's location: the WAL's `opts.MarshalAppend`, `Code/go_etcd_io/etcd/server/v3/storage/
wal.lean`, and rafthttp's, are translated so), hence `o ↦{dq} cachedSizeOpts` on a pointer `o`. Lean-first.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCacheFresh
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

/-- **`o.MarshalAppend(b, m)`, `o` holding `{UseCachedSize: true}`, of a frozen `*T` of a `PbCodecOk`
type holding the wire content `c`**, which marshals, every level of it fresh for good (`pbCacheFresh`,
persistent, as `proto.SizePbFresh` gives it), with the result's length below `2^47`: appends `c`'s
encoding (`pbEncC I c`) to `b` and returns the result and `nil`. If the result fits `b`'s capacity it is
in `b`'s array (the same pointer and capacity); otherwise it is a fresh array and `b`'s array comes back
untouched. Any number of threads may call it on the same message (or on messages sharing levels), each
with the witness of its own root, concurrently with anything any spec offers.

Against protobuf-go v1.36.12: `MarshalAppend` (`proto/encode.go:153-161`) returns `marshal(b, …).Buf`.
`marshal` (`:174-210`) first sizes the message with `UseCachedSize` (`:184-188`): `sizePointer` returns
the top level's cache minus one when it is above 0 (`internal/impl/encode.go:52-58`), else recomputes
(`:60`, `:63-131`) reading the nested levels' caches the same way and storing `cacheStore`; fresh caches
make that the size, so `b` is regrown exactly when the result does not fit (`:189-192`, `make` + `copy`:
`b`'s array is only read). The marshal pass appends (Go's `append`, `protowire.Append*`), and at every
nested message (`internal/impl/codec_field.go:163-172`, repeated `:420-433`) appends the level's
`sizePointer` (its cache minus one, or a recomputation) as the length prefix, then the level's bytes,
then checks the prefix against them (`:169-170`, `:431-432`): a stale nested cache fails the call
(`SizeMismatchError`, wrapped at `proto/encode.go:199-203`, and a nil slice), never wrong bytes. Every
level fresh makes every prefix right, so the call succeeds, and every store it makes is `cacheStore` of
the level's size (a level holds 0 only past `MaxInt32 - 1`, and is recomputed to 0 again), so it
refreshes nothing and leaves nothing stale. It fails otherwise only on a missing required field or
invalid UTF-8 in a proto3 string, which `marshals` excludes (`AllowPartial` false: `checkInitialized`,
`:206-209`).

**Why `pbCacheFresh`, not `roC` alone** (#37's S3 design, D-A, D-C): a frozen message may hold caches
stored before it was frozen (sized, then written), which make this call fail
(`TestCachedStaleNestedFails`); and if it ran on `roC` alone it would be a `UseCachedSize` call reading
unrefreshed levels, which could store a stale-derived parent after another thread's `Size` refreshed it,
breaking every other holder's witness (`TestCachedSizeConcurrentStaleExcluded`). With the witness, the
call reads only refreshed levels: the global argument of `PbCacheFresh.lean`, which lists every spec
that runs a `UseCachedSize` size or marshal (specs, translated code and trusted models: grpc's
`codecV2`) and why each is consistent with it, and the condition on the types (`roC` freezes
every level; true of every instance today, which their `PbCodecOk` proofs need). Measured:
`TestCachedSizeFreshWitness` (two roots sharing a sub-message, each sized, then marshalled with
`UseCachedSize` concurrently and repeatedly, against concurrent field readers, `Size` and default
`Marshal`). The size bound is `proto.MarshalAppendPb.spec`'s (the grown allocation below `maxAlloc`). -/
abbrev proto.MarshalAppendCachedPb.spec : Prop :=
  ∀ (I : PbTypeC GF), PbCodecOk I →
  ∀ (o : Loc) (dq : DFrac) (l : Loc) (c : I.data.C) (b : GoSlice) (xs : List w8),
  I.data.marshals (I.data.modelOf c) → xs.length + I.data.size c < 2 ^ 47 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗
      o ↦{dq} cachedSizeOpts ∗ I.data.roC l c ∗ pbCacheFresh I l c ∗
      b ↦* xs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (o @!! go.GoType.PointerType google_golang_org.protobuf.proto.MarshalOptions.ty
      @!! go!"MarshalAppend")) (Val #b))
      (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #l)))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      o ↦{dq} cachedSizeOpts ∗
      b' ↦* (xs ++ pbEncC I c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗
      (⌜(xs ++ pbEncC I c).length ≤ uint.nat b.cap ∧ b'.ptr = b.ptr ∧ b'.cap = b.cap⌝ ∨
        ⌜uint.nat b.cap < (xs ++ pbEncC I c).length⌝ ∗ b ↦* xs ∗ ownSliceCap w8 b (DFrac.own 1)) }}

end spec

end EtcdGrove
end Perennial

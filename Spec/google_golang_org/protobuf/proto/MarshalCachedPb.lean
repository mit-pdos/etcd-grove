/-
`proto.MarshalOptions{UseCachedSize: true}.Marshal` of a registered message type at its wire content,
every level of the message fresh for good (#37 S3; DRAFT for review, branch `pb37-cached`, design (B),
2026-12-02): the trust boundary (protobuf-go is names-only), over a registered pair (`pbModelOf`,
`InvProto.lean`) and the generic, opaque, persistent freshness witness of `PbCacheFresh.lean`
(introduced only by `proto.SizePbFresh`). For grpc's `codecV2.Marshal` below its buffer-pooling
threshold (#81 K-a: `proto.Size`, then this when `mem.IsBelowBufferPoolingThreshold(size)`, 1 KiB;
`proto.MarshalAppendCachedPb` above), `models/grpc/encoding/proto/proto.go:43-80`. **The call's
form** is `proto.MarshalAppendCachedPb`'s: a value-receiver call on the local `marshalOptions`, which
goose translates through the local's address (`o ↦{dq} cachedSizeOpts`). Lean-first.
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

/-- **`o.Marshal(m)`, `o` holding `{UseCachedSize: true}`, of a frozen `*T` of a registered type holding
the wire content `c`**, which marshals, every level of it fresh for good (`pbCacheFresh`, as
`proto.SizePbFresh` gives it), with its size below `2^48`: a fresh slice of its encoding `pbEncC I c`,
and `nil`; not `nil` for a non-nil `*T`. As `proto.MarshalPb.spec` (default `Marshal`), with the
witness: any number of threads may call it on the same message, each with its root's witness,
concurrently with anything any spec offers.

Against protobuf-go v1.36.12: `MarshalOptions.Marshal` (`proto/encode.go:119-130`) is `o.marshal(nil, m)`
(`:174-210`) and, for an empty result without error, `emptyBytesForMessage(m)` (`:141-146`: the non-nil
`emptyBuf[:]` for a valid message, `nil` only for a nil `*T`). `marshal` sizes the message with
`UseCachedSize` (`:184-188`; fresh caches make it the size), allocates a fresh buffer of that capacity
(`:189-192`, `growcap(0, n) = n`, below `maxAlloc` by the premise) and appends; the nested prefixes are
read and checked as `proto.MarshalAppendCachedPb`'s docstring says (`internal/impl/codec_field.go:163-172`,
`:420-433`), so with every level fresh the call succeeds with the exact bytes and stores only the values
already there. It fails otherwise only on a missing required field or invalid UTF-8 in a proto3 string,
which `marshals` excludes (`checkInitialized`, `:206-209`).

**Why `pbCacheFresh`, not `roC` alone**: `proto.MarshalAppendCachedPb`'s reason (D-A, D-C; the global
argument and every `UseCachedSize` caller: `PbCacheFresh.lean`). Measured:
`models/internal/pbcachetest` (`TestCachedSizeFreshWitness`: cached `Marshal` and `MarshalAppend` of
two roots sharing a sub-message, concurrently; `TestCachedStaleNestedFails`: without freshness it
fails). The size bound is `proto.MarshalPb.spec`'s. -/
abbrev proto.MarshalCachedPb.spec : Prop :=
  ∀ (I : PbTypeC GF), pbModelOf GF I.data.ty = some I →
  ∀ (o : Loc) (dq : DFrac) (l : Loc) (c : I.data.C),
  I.data.marshals (I.data.modelOf c) → I.data.size c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗
      o ↦{dq} cachedSizeOpts ∗ I.data.roC l c ∗ pbCacheFresh I l c }}
    (App (Val (o @!! go.GoType.PointerType google_golang_org.protobuf.proto.MarshalOptions.ty
      @!! go!"Marshal"))
      (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #l)))
  {{ (d : GoSlice), RET (PairV #d #(GoInterface.nil));
      o ↦{dq} cachedSizeOpts ∗
      d ↦* pbEncC I c ∗ ownSliceCap w8 d (DFrac.own 1) ∗ ⌜l ≠ null → d ≠ slice.nil⌝ }}

end spec

end EtcdGrove
end Perennial

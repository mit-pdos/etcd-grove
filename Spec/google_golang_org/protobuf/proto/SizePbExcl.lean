/-
`proto.Size` of a registered message type at its wire content, its owner holding the message's cache
token (#37 S3, the cache mode `excl`; DRAFT for review, branch `pb37-cached`, 2026-12-02): the trust
boundary (protobuf-go is names-only), over a registered pair (`pbModelOf`, `InvProto.lean`) and the
token of `PbCacheExcl.lean`. Next to `proto.SizePb.spec`, which says nothing of the caches. Lean-first.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCacheExcl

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

/-- **`proto.Size(m)` of a frozen `*T` of a registered type holding the wire content `c`, its owner
holding the cache token**, with `c`'s size below `2^48`: returns the size, and every level's size cache
is left fresh (`pbCacheFresh`: each holds `cacheStore` of its level's size), the token given back.

Against protobuf-go v1.36.12: `Size` is `MarshalOptions{}.size` (`proto/size.go:19-21`, `:30-45`),
whose flags have no `UseCachedSize`, so `sizePointer` reads no cache at any level
(`internal/impl/encode.go:52`) and every level is recomputed by `sizePointerSlow` (`:63-117`, the
message fields' sizers calling `sizePointer` with the same options: `internal/impl/codec_field.go:159-161`,
`:410-417`), which stores size + 1 into the level's cache atomically, or 0 past `MaxInt32 - 1`
(`:118-129`): `cacheStore`. Measured: `models/internal/pbcachetest` (`TestSizeStoresSizePlusOne`).

**Why the token, and not `roC` alone** (#37's S3 design, D-A): `Size` itself is right on `roC` alone
(`proto.SizePb.spec`), but freshness after it is not. A frozen message may hold a cache stored before it
was frozen (sized, then written: stale). A concurrent `UseCachedSize` size or marshal of it that read
the stale cache before this `Size` refreshed it can store a parent cache derived from it after this
`Size` returns (`TestConcurrentDefaultMarshalOverStaleChild`, and `TestCachedSizeConcurrentStale` of
this branch). The token says no such call runs while it is held; uncached sizes and default marshals by
other threads (on `roC` alone) store the same values, so the post stays true.

**Why `size c < 2 ^ 48`**: Go's `int` sums wrap past `2^63` (`proto.SizePb.spec`), and the post is about
every level's stored size; a level's size is at most the whole message's (a sub-message reachable twice
is counted at each place, as the encoding has it), so below `2^48` (Go's `maxAlloc`, the bound the
marshal specs take anyway) no level's sum wraps. `marshals` is not needed: the size and the stores do
not depend on required fields or UTF-8 validity. -/
abbrev proto.SizePbExcl.spec : Prop :=
  ∀ (I : PbTypeC GF), pbModelOf GF I.data.ty = some I →
  ∀ (l : Loc) (c : I.data.C), I.data.size c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ I.data.roC l c ∗
      pbCacheTok I l c }}
    (App (Val (@! google_golang_org.protobuf.proto.Size))
      (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #l)))
  {{ (n : w64), RET #n; ⌜sint.Z n = I.data.size c⌝ ∗ pbCacheFresh I l c }}

end spec

end EtcdGrove
end Perennial

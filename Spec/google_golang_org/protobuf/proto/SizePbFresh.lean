/-
`proto.Size` of a message type at its wire content, giving the persistent size-cache
freshness witness (#37 S3, design (B); a theorem since 2026-12-03, over the protobuf model and
`PbCodecOk`: `Proof/.../proto/SizePbFresh.lean`), over a message type meeting `PbCodecOk` (`PbCodecOk.lean`; until #37 S5 a registered pair, `pbModelOf`)
and the generic witness of `PbCacheFresh.lean` (some witness meeting `PbFreshOk`). A variant of
`proto.SizePb.spec`, whose statement is unchanged. Lean-first.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCacheFresh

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

/-- **`proto.Size(m)` of a frozen `*T` of a `PbCodecOk` type holding the wire content `c`**, with `c`'s
size below `2^48`: returns the size, and every level
of the message is fresh for good (`pbCacheFresh`, persistent: each level's cache holds `cacheStore` of
its size, now and in every later state). No premise on the caches and no ownership of them: any thread
holding `roC` may call it, concurrently with anything any spec offers.

Against protobuf-go v1.36.12: `Size` is `MarshalOptions{}.size` (`proto/size.go:19-21`, `:30-45`),
whose flags have no `UseCachedSize`, so `sizePointer` reads no cache at any level
(`internal/impl/encode.go:52`); every level is recomputed by `sizePointerSlow` (`:63-117`, the message
fields' sizers calling `sizePointer` with the same options: `internal/impl/codec_field.go:159-161`,
`:410-417`), which stores size + 1 into the level's cache atomically, or 0 past `MaxInt32 - 1`
(`:118-129`): `cacheStore`. That every level stays fresh after this walk, whatever other threads do, is
`PbCacheFresh.lean`'s global argument: a stale store needs a `UseCachedSize` recomputation that reads a
stale cache, and every such call the trust base offers or runs (specs, translated code, trusted models such as
grpc's `codecV2`) reads only levels already refreshed (its root's witness, or its own size pass), or
no cache at all (`walpb.Record`). Measured:
`models/internal/pbcachetest` (`TestSizeStoresSizePlusOne`; `TestCachedSizeFreshWitness`, with other
threads' `Size` and default `Marshal` running throughout). The argument needs `roC l c` to fix the wire
content of every level of the message, which every proved instance's does
(`PbCacheFresh.lean`, "What `roC` must freeze", lists them); `PbCodecOk I` (its
`PbFreshOk`) holds only where it does.

**A variant, not a strengthened `proto.SizePb.spec`**: `SizePb`'s callers need nothing of the caches,
its statement is the one the parts copy, and keeping the witness's one introduction in a spec of its
own keeps it reviewable with its consumer. **Premises**: none on the type beyond `PbCodecOk I` (the
witness is generic); the size bound only. **Why `size c < 2 ^ 48`**: the post is about every
level's stored size; no level's size exceeds the message's (a sub-message reachable twice is counted at
each place), so below `2^48` (Go's `maxAlloc`, the marshal specs' bound) no level's `int` sum wraps.
`marshals` is not needed: sizing does not depend on required fields or UTF-8 validity. -/
abbrev proto.SizePbFresh.spec : Prop :=
  ∀ (I : PbTypeC GF), PbCodecOk I →
  ∀ (l : Loc) (c : I.data.C), I.data.size c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ I.data.roC l c }}
    (App (Val (@! google_golang_org.protobuf.proto.Size))
      (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #l)))
  {{ (n : w64), RET #n; ⌜sint.Z n = I.data.size c⌝ ∗ pbCacheFresh I l c }}

end spec

end EtcdGrove
end Perennial

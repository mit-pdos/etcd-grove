/-
`proto.Marshal` of a message type at its wire content (per-type models, stage A; the
stage A prototype's `pbutil/PerTypeMarshal.lean`, made the trust boundary in CP2): over a message
type meeting `PbCodecOk` (`PbCodecOk.lean`; until #37 S5 a registered pair, `pbModelOf`). Next to today's `proto.MarshalPb.spec` (CP3 rewires the
users). Lean-first.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk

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

/-- **`proto.Marshal(m)` of a frozen `*T` of a `PbCodecOk` type holding the wire content `c`**, which
marshals and whose size is below `2^48` (Go's `maxAlloc`): a fresh slice of its encoding
`pbEncC I c`, and `nil`. What the encoding is comes from the generic `pbEncC_ok` (a theorem from
the instance's encoder axiom), not from this spec.

Against protobuf-go v1.36.12 (`proto/encode.go:105`, `:174`): `Marshal` sizes, allocates and
appends the encoding (`internal/impl/encode.go`); it fails only on a missing required field,
invalid UTF-8 in a proto3 string (both excluded by `marshals`) or a size mismatch: its size pass
recomputes every level and stores size + 1 in each size cache, ignoring what they held
(`proto/encode.go:184-188`, `internal/impl/encode.go:118-129`), then its marshal pass reads them back
as nested length prefixes and checks each (`proto/encode.go:193`, `internal/impl/codec_field.go:163-172`,
`:432`), so it fails only if a nested cache changes between the two passes: a write to the message
(the frozen `roC` excludes it), or a concurrent `UseCachedSize` sizing or marshal of it storing a size
derived from a stale nested cache (a cache stored before the message was last written:
`models/internal/pbcachetest`, `TestCachedZeroReadsChildren`). The `UseCachedSize` calls the trust base
offers or runs never store such a size: `proto.MarshalAppendCachedRecord` is at `walpb.Record` (no
message field), and `proto.MarshalAppendCachedPb`/`proto.MarshalCachedPb` (drafts, branch `pb37-cached`) require their root's
freshness witness, which only `proto.Size` gives (`proto.SizePbFresh`); the argument, with every such
call (specs, translated code, grpc's `codecV2`), is `PbCacheFresh.lean`'s header. Sequentially, stale caches never make it fail
(`TestDefaultMarshalIgnoresStaleCaches`). An allocation above `maxAlloc` panics, which the size
premise excludes. The result is not `nil` for a non-nil `*T` (`l ≠ null`): an empty encoding is
`emptyBytesForMessage(m)` (`proto/encode.go:119-146`), the non-nil `emptyBuf[:]` for a valid message;
a nil `*T` is an invalid message, for which it is `nil`. -/
abbrev proto.MarshalPb.spec : Prop :=
  ∀ (I : PbTypeC GF), PbCodecOk I →
  ∀ (l : Loc) (c : I.data.C), I.data.marshals (I.data.modelOf c) → I.data.size c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ I.data.roC l c }}
    (App (Val (@! google_golang_org.protobuf.proto.Marshal))
      (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #l)))
  {{ (d : GoSlice), RET (PairV #d #(GoInterface.nil));
      d ↦* pbEncC I c ∗ ownSliceCap w8 d (DFrac.own 1) ∗ ⌜l ≠ null → d ≠ slice.nil⌝ }}

end spec

end EtcdGrove
end Perennial

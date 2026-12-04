/-
`proto.MarshalOptions{UseCachedSize: true}.MarshalAppend` of a `walpb.Record` at its wire content
(what the WAL's `encode` calls, `server/storage/wal/encoder.go:78-91`), at `walpb.Record`'s
instance `pbRecordC` (`wal/walpb/PbRecord.lean`; until #37 S5 over its registered pair, `pbModelOf`). Until 2026-12-02 an axiom at the trust boundary;
since #37 stage S3c2 a theorem over the protobuf model's code (`models/protobuf-go/proto`: `MarshalAppend`,
`modelOf`, `modelMarshal`, `growcap`) and `walpb.Record`'s generated `PbModel*` methods
(`Proof/google_golang_org/protobuf/proto/MarshalAppendCachedRecord.lean`), the model's agreement with
protobuf-go being D1's one trusted step. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbRecord
public import Proof.go_etcd_io.raft.v3.Base
public import Code.go_etcd_io.etcd.server.v3.storage.wal.walpb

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

/-- The options `encode` builds: `proto.MarshalOptions{UseCachedSize: true}`. -/
def cachedSizeOpts [GooseExts] : google_golang_org.protobuf.proto.MarshalOptions :=
  ⟨zero_val _, false, false, true⟩

/-- **`o.MarshalAppend(b, m)`, `o` holding `{UseCachedSize: true}`, of a frozen `*walpb.Record` holding
the wire content `c`** (`walpb.Record`'s instance `pbRecordC`), with the result's length below
`2^47`: appends `c`'s encoding to `b` and returns the result and `nil`. As
`proto.MarshalAppendPb.spec` (the zero options), at this one type, with a weaker in-place clause: a
stale cached size can make `marshal` reallocate though the result fits. **Ownership of `b`'s array**:
either the result reuses it (`b'.ptr = b.ptr`, `b'.cap = b.cap`; the points-to of `b'` covers it), or
the result is a fresh array and `b`'s whole array comes back to the caller, its contents arbitrary
(`∃ ys, b ↦* ys ∗ ownSliceCap w8 b 1`: with a stale size, `marshal` may append into `b`'s capacity
before Go's `append` reallocates; `b`'s first `len b` bytes are in fact unchanged, not claimed).
`encode` needs this to keep its 1 MiB `e.buf` across calls (`encoder.go:89`). Against protobuf-go
v1.36.12: `MarshalAppend` (`proto/encode.go:153-161`) returns `marshal(b, …).Buf`; `marshal`
(`:174-210`) passes `b` itself, or a fresh `make` + `copy` of it when `cap(b) < len(b) + size`
(`:189-192`), to the generated fast path (`internal/impl/encode.go:135-146`,
`marshalAppendPointer`), which only appends (Go's `append`, `protowire.Append*`) and returns the
slice; no []byte argument is stored anywhere. Measured: `examples/stdlib/walpb/marshalappend_test.go`
(`TestMarshalAppendOwnership`: 50,000 random records and buffers, the result is in `b`'s array with
`b`'s capacity or shares nothing with it, and in place whenever it fits with an up-to-date cache;
`TestMarshalAppendStaleCache`: a stale size, `b`'s array written past `len b`, then a fresh result).

Against protobuf-go v1.36.12 (`proto/encode.go:153-161`, `:174-210`; `internal/impl/encode.go:47-61`,
`sizePointer`): `UseCachedSize` makes the sizer return the size cached in a message's `sizeCache`
(size + 1, `0` meaning none: `:52-58`) instead of recomputing it; a level whose cache is `0` is
recomputed, still reading its sub-messages' caches, and stores what it computed (`:118-129`). At the
top level `marshal` uses that size only to grow the output buffer before appending
(`proto/encode.go:184-193`: a stale one only changes when Go's `append` reallocates; the bytes are
right). At a nested message the cached size is the length prefix, and it is checked against the bytes
then appended (`internal/impl/codec_field.go:163-172`; a repeated message field `:420-433`): a stale
nested cache makes the call fail with a size mismatch (`proto/encode.go:199-203`) and return a nil
slice, never wrong bytes. **That is why the spec is stated at `walpb.Record` only**: it has no
message field (`record.proto`: two varints and `bytes`), so the call cannot fail and its bytes do not
depend on the cache, whatever value the hidden-field invariant holds there. Not stated for registered
types in general: at a type with message fields a stale nested cache makes it fail (etcd-grove #37,
"S3 design: protobuf-go's size cache"); there, on `roC` alone, it would also break other threads'
freshness witnesses (`proto.MarshalAppendCachedPb`, a draft that takes one: `PbCacheFresh.lean`). Measured: `examples/stdlib/walpb` (`TestRecordEncoder`: after
`proto.Size`, the bytes equal `recEnc`); `models/internal/pbcachetest` (`TestCachedTopLevelStale`,
`TestCachedStaleNestedFails`: protobuf-go's cache behavior at nested types). Stated at `pbRecordC` itself (#37 S5, 2026-12-03; until then over every
`I` registered at `walpb.Record.ty`, `pbModelOf GF I.data.ty = some I` and `I.data.ty = walpb.Record.ty`,
which only the registration's uniqueness made `pbRecordC`: `notes/specs-only/ledger.md`). -/
abbrev proto.MarshalAppendCachedRecord.spec : Prop :=
  ∀ (o : Loc) (dq : DFrac) (l : Loc) (c : (pbRecordC (GF := GF)).data.C) (b : GoSlice) (xs : List w8),
  (pbRecordC (GF := GF)).data.marshals ((pbRecordC (GF := GF)).data.modelOf c) →
  xs.length + (pbRecordC (GF := GF)).data.size c < 2 ^ 47 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗
      o ↦{dq} cachedSizeOpts ∗ (pbRecordC (GF := GF)).data.roC l c ∗
      b ↦* xs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (o @!! go.GoType.PointerType google_golang_org.protobuf.proto.MarshalOptions.ty
      @!! go!"MarshalAppend")) (Val #b))
      (Val #(interface.mkOk (go.GoType.PointerType (pbRecordC (GF := GF)).data.ty) #l)))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      o ↦{dq} cachedSizeOpts ∗
      b' ↦* (xs ++ pbEncC pbRecordC c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗
      (⌜b'.ptr = b.ptr ∧ b'.cap = b.cap⌝ ∨
        ∃ ys : List w8, b ↦* ys ∗ ownSliceCap w8 b (DFrac.own 1)) }}

end spec

end EtcdGrove
end Perennial

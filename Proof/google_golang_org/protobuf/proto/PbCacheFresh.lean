/-
**The size-cache freshness witness of a frozen message** (#37 S3; DRAFT for review, branch
`pb37-cached`, design (B), 2026-12-02, reworked after the axiom review
`/shared/tmp/zeldovich-proving-3/pb37/review-cached/review.md`): the vocabulary of
`proto.SizePbFresh.spec`, `proto.MarshalAppendCachedPb.spec` and `proto.MarshalCachedPb.spec`. (Design (A), an exclusive owner's
token, is the branch's first commit; (B)'s first version, a per-instance field `PbModelC.cacheFreshW`,
its second: unsound, the review's findings 1-2, since an instance could define a witness that `roC`
implies, or one owning the cache cells `roC`'s invariant already holds.)

- `pbCacheFresh I l c` (persistent): every level of the frozen message at `l` holding `c` holds
  `cacheStore` of its size, now and in every later state. **Generic and opaque**: no instance defines
  it and nothing in Lean says what it is, so no proof can make one; **only `proto.SizePbFresh`'s post
  introduces it**, and only `proto.MarshalAppendCachedPb` and `proto.MarshalCachedPb` consume it. Its meaning is the Go argument
  below, trusted with those two axioms.

**Why freshness, once reached, is forever (the global argument).** Fix a frozen message and one of its
levels `L` (any object reachable from it through message fields, possibly shared with other messages).
The argument needs `L`'s wire content fixed for good (see "what `roC` must freeze"), so `L`'s size `n`
is fixed. Every store into `L`'s `sizeCache` is made by protobuf-go's `sizePointerSlow`
(`internal/impl/encode.go:118-129`) at the end of a recomputation of `L`:
1. uncached (`proto.Size`, the size pass of a default `proto.Marshal`/`MarshalAppend`): every level
   below is recomputed from the fields, so it stores `cacheStore n`;
2. under `UseCachedSize`, when `L`'s cache reads 0 (`:52-60`): the children's sizes are read from their
   caches (`sizePointer`, `codec_field.go:159-161`, `:410-417`), so it stores `cacheStore n` iff every
   child cache it read was fresh.
So a stale store (not `cacheStore n`) needs a stale read in a case-2 recomputation, of a child of `L`:
**staleness flows only upward**, from a level to the levels above it. And every level below a frozen
level is frozen (`roC` freezes every level: "What `roC` must freeze"), so the argument ranges over
frozen levels only: a level that is not frozen (an owned message being written, a struct copy of a
frozen one) may legitimately be stale after a write, but it is a level of no frozen root, and a stale
store into it reaches no frozen level. Case 2 happens only
in the calls that run `UseCachedSize`, and each one this repository's trust base offers or runs reads
only levels already refreshed, or no cache at all:
- **specs of `proto` (this directory):**
  - `proto.MarshalAppendCachedPb` and `proto.MarshalCachedPb` (this draft): each requires its root's `pbCacheFresh`, so every level it
    reads was refreshed before the call started;
  - default marshals, whose marshal pass runs with `MarshalUseCachedSize` after an uncached size pass
    of the same root that completed first (`proto/encode.go:184-193`), so every level it reads was
    refreshed by it: `proto.MarshalPb`, `proto.MarshalAppendPb` (zero options), `proto.Marshal`
    (`mvccpb.KeyValue`), `proto.MarshalIRR`, `proto.MarshalUser`, `proto.MarshalRole`,
    `proto.MarshalConfChange`, `proto.MarshalConfChangeV2`, `proto.MarshalBootConfChange`;
  - `proto.MarshalAppendCachedRecord` and the model's `proto.modelMarshalCachedRecord` (`walpb.Record`,
    `UseCachedSize` on `roC` alone): `Record` has no
    message field and is a field of no message (`record.proto`), so its only recomputation reads no
    cache (storing `cacheStore n`), and its cached top-level read only sizes the buffer
    (`proto/encode.go:189-192`), storing nothing;
  - `PbCodecOk`'s cached append (`PbModelAppend(b, true)`, `PbCodecOk.lean`; the interim law
    `pbRegistryOk`, #37 S3c-generic): it needs the `fresh` of a `PbModelSize(false)` of the same root,
    the shape of a default marshal (every level it reads refreshed by that size pass); the generated
    methods are called directly nowhere else (`etc/cachedsize-check.py` lists every use);
  - no spec offers `MarshalOptions{UseCachedSize: true}.Size` or `.Marshal`, or `UseCachedSize` at another
    type, on `roC` alone.
- **translated code calling protobuf-go** (every `Code/` reference to `proto.MarshalOptions`, 2026-12-02):
  the WAL's `encoder.encode` (`MarshalAppendCachedRecord`, above) and rafthttp's
  `msgAppV2Encoder.encode` (zero options: a default marshal); every other call is `proto.Size` or
  `proto.Marshal` (raft, raftpb, pbutil, mvcc, schema, txn, v3rpc, the examples, QuePaxa, Rabia); protobuf-go's own model (`Code/google_golang_org/protobuf/`, `models/protobuf-go`) is the
  library this argument is about (its `marshal` sets `MarshalUseCachedSize` for the marshal pass: the
  default marshals above).
- **trusted models behind other axioms**: grpc's `codecV2.Marshal` (`models/grpc/encoding/proto/
  proto.go:43-80`, grpc-go v1.84) runs `proto.Size(v)` and then, on the same `v`, a `UseCachedSize`
  `Marshal` (below 1 KiB, `mem.IsBelowBufferPoolingThreshold`) or `MarshalAppend`: every level it reads
  was refreshed by that `Size`, the shape of a default marshal. Consistent whether the message sent is
  frozen or owned and written between sends (grpc's `ProtoMsg.send`, `InvGrpcBase.lean`, sends an owned
  message and gets it back): an owned message's own levels are levels of no frozen root, and its frozen
  sub-messages are read only after that `Size` refreshed them. No other model calls `UseCachedSize`.
**Kept complete by a gate**: `etc/cachedsize-check.py` (in `etc/gates.sh`) refuses a `UseCachedSize`
use in translated code (`Code/` of every part, but protobuf-go's own), the models (`models/`, but
protobuf-go's) or the specs (`cachedSizeOpts`) that is not in `etc/cachedsize-allow.txt`: a new one is
reviewed against this argument, then listed there and here.
Take the earliest stale store into any frozen level after that level was refreshed: its recomputation read a
child refreshed before the read (by the cases above), and stale at the read, so a stale store into that
child came earlier, after its refresh: a contradiction. Hence a refreshed level stays fresh, a shared
level included (each sharer's calls read it only after it was refreshed), and `proto.Size`'s walk
refreshes every level of its root before returning, which is `SizePbFresh`'s post.

**What `roC` must freeze**: `roC l c` must fix the wire content of every level of the message (every
object reachable through message fields: nothing can change what `Marshal` reads there), else a level
written after `Size` would make a later cached marshal fail. True of every registered instance
(2026-12-02): `raftpb.Entry` (`entRoC`), `raftpb.HardState` (`hsRoC`) and `walpb.Record` (`recRoC`) have
no message field; `walpb.Snapshot` (`walSnapRoC`: its `ConfState` by `walCsRoC`), `raftpb.Message`
(`msgRoC`: its entries, snapshot, `ConfState` and responses each frozen) and QuePaxa's `ClientBatch`
(`cbRoC`: each `SingleMessage` frozen, `↦□`) freeze every level. A new instance whose `roC` holds a level
writable (the cache mode `any` for a "fractionally shared message that is not frozen", `PbCache.lean`)
would make both axioms false at its type: it must not be registered so.

**What this excludes** is exactly #37's D-A race: a `UseCachedSize` call that reads a cache stored before
freezing (sized, then written) and stores a stale-derived parent after another thread's `Size`
refreshed it (`models/internal/pbcachetest`: `TestConcurrentDefaultMarshalOverStaleChild`,
`TestCachedSizeConcurrentStaleExcluded`; the review's `cx/cx_test.go`: a cached `MarshalAppend` of a
`raftpb.Message` sized, written, then frozen panics with a size mismatch).

**Why opaque, not a field of the instance or ghost state in `roC`**: the review's findings 1-2. Any
witness an instance could define over today's `roC` is either implied by `roC` (then the cached marshal
runs on `roC` alone: the counterexample) or owns the cache cells `roC`'s invariants already hold (then
`SizePbFresh`'s post is `False`). Ghost state in `pbMsg`/`recHidden`/... (a per-level "refreshed"
witness) is S3c's job, when the two axioms become theorems; until then the opaque predicate keeps the
data/encoder split (`InvProto.lean`) as it was.
-/
module

public import Proof.google_golang_org.protobuf.proto.InvProto
public import Proof.google_golang_org.protobuf.proto.PbCache

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The raw witness** (opaque: see the file header; `pbCacheFresh` is its persistent form). Its
binders are explicit, as `pbModelOf`'s, so that it is one constant per heap and type. -/
opaque pbCacheFreshRaw {hlc : HasLC} (GF : BundledGFunctors) [GooseExts] [GooseSemantics]
    [GooseInterp] [GoGlobalContext] [hG : HeapGS hlc GF] [go.Semantics]
    (I : PbTypeC GF) (l : Loc) (c : I.data.C) : IProp GF :=
  iprop(False)

/-- **Every level of the frozen message at `l` holding `c` is fresh, for good** (see the file header):
introduced only by `proto.SizePbFresh`, consumed by `proto.MarshalAppendCachedPb` and
`proto.MarshalCachedPb`. -/
def pbCacheFresh (I : PbTypeC GF) (l : Loc) (c : I.data.C) : IProp GF :=
  iprop(<pers> pbCacheFreshRaw GF I l c)

instance pbCacheFresh_persistent (I : PbTypeC GF) (l : Loc) (c : I.data.C) :
    Persistent (pbCacheFresh I l c) := by
  unfold pbCacheFresh; infer_instance

end defs

end EtcdGrove
end Perennial

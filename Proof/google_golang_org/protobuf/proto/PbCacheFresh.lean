/-
**The size-cache freshness witness of a frozen message** (#37 S3, design (B) of 2026-12-02; a
definition since 2026-12-03, branch `pb37-cacheghost/2026-12-03`: `notes/decisions.md`, "protobuf-go's
size cache: `pbCacheFresh` defined"): the vocabulary of `proto.SizePbFresh.spec`,
`proto.MarshalAppendCachedPb.spec` and `proto.MarshalCachedPb.spec`, all three theorems over the
type's proved contract `PbCodecOk I`, their premise (#37 S5; until then the registry's law `pbRegistryOk`).

- `pbCacheFresh I l c` (persistent): some witness meeting `PbFreshOk I` (`PbCodecOk.lean`: a cached
  `PbModelSize(true)` of the message returns its size, a cached `PbModelAppend(b, true)` its encoding)
  holds of `l` and `c`. **Generic**: no instance defines it; holding it implies the cached contract by
  definition, whoever built it (`PbFreshOk` is the very property a consumer uses). Its sources are the
  witnesses of the proved `PbCodecOk`s (no trusted one since #37 S5; until then `pbRegistryOk`'s at the types
  whose `PbCodecOk` was not proved). (Witnesses that need
  no size pass exist and are harmless: a vacuous one, e.g. `fresh l c := ⌜size c ≥ 2^63⌝`, gives it
  only at contents every consumer's size premise excludes; at a type with a flag, the flag can also be
  set by a cached recompute or by any proof that opens the invariant while the cache already holds
  `cacheStore` of the size, each true of the heap.) `proto.SizePbFresh` makes it (from `PbCodecOk`'s
  `PbModelSize(false)`, which leaves the type's witness);
  `proto.MarshalAppendCachedPb` and `proto.MarshalCachedPb` consume it. (Until 2026-12-03 the `<pers>`
  form of an `opaque pbCacheFreshRaw` that nothing in Lean defined, trusted with the three axioms;
  `PbCodecOk`'s witness was not persistent and had no `PbModelSize(true)` contract.)

At a registered type whose `PbCodecOk` is proved, the witness is the type's own ghost state:
`walpb.Record`'s `recFresh` (`walpb/PbRecord.lean`: the record's level `refreshed`, a monotone flag
in its hidden-field invariant `recHidden`, which ties the cache to the frozen fields' size once a
recomputing `PbModelSize` has set it), and `raftpb.Entry`'s `entFresh` (the same flag in raft's `pbMsg`,
`InvPbCore.lean`, with `Entry`'s carrier, `PbLevelCells.lean`), `raftpb.HardState`'s `hsFresh` (the
same, with `HardState`'s carrier) and `walpb.Snapshot`'s `snapFresh` (`walpb/PbSnapshotEnc.lean`:
the flag of `snapHidden = pbMsg walpb.Snapshot` with its nested carrier, which holds its
`ConfState`'s carrier, and the conf state's `csFresh`). At `raftpb.Message` (since 2026-12-03,
pb37-h-msgcar) it is defined too, `msgFresh` (the flag of
the message's `pbMsg` with its recursive carrier and every nested level's, entries, snapshot, metadata, conf
state and responses, `PbMsgEnc.lean`), and meets `PbFreshOk` there (`pbMessageC_codecOk_of`; `Message`'s
`PbCodecOk` is proved, `pbMessageC_codecOk`, its decoder conjunct too since 2026-12-03, pb37-h-msgdec). At
QuePaxa's `ClientBatch` (since 2026-12-03, pb37-h-cb) it is `cbFresh` (`QuePaxa/Proof/raxos/proto/client/
PbClientBatch.lean`: the flag of `cbHidden = pbMsg ClientBatch` with its nested carrier, which holds its messages',
and each message's), and meets `PbFreshOk` there (`pbClientBatchC_codecOk`). So every registered type's witness is
defined; `pbRegistryOk` still claims them, until S5's retirement (`notes/decisions.md`, "raft's `pbMsg` with a
size-cache flag": the design).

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
  - `proto.MarshalAppendCachedPb` and `proto.MarshalCachedPb`: each requires its root's `pbCacheFresh`, so every level it
    reads was refreshed before the call started;
  - default marshals, whose marshal pass runs with `MarshalUseCachedSize` after an uncached size pass
    of the same root that completed first (`proto/encode.go:184-193`), so every level it reads was
    refreshed by it: `proto.MarshalPb`, `proto.MarshalPbErr`, `proto.MarshalAppendPb` (zero options), `proto.Marshal`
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
  - the owned specs (#37 S4.0, `PbOwned.lean`): `proto.MarshalAppendCachedPbOwned` and
    `proto.MarshalCachedPbOwned` run on an owned message holding `ownCFresh` (`PbOwnedOk`, proved per type,
    never asserted): its owned levels are levels of no frozen root, and each frozen sub-message they
    read is `pbCacheFresh` (refreshed before the call), so every frozen level read is refreshed;
  - the owned default marshal (pbfrac, 2026-12-12): `proto.MarshalPbOwned` (`wp_modelMarshal_owned`, which
    requires `UseCachedSize` unset) on an owned message: its uncached size pass refreshes every level, then its
    cached pass reads only what that pass refreshed (`PbOwnedOk`'s `PbModelSize(false)` leaves `ownCFresh`);
    and the owned methods it runs at `walpb.Snapshot` (`Snapshot`/`raftpb.ConfState`'s `PbModelSize`/
    `PbModelAppend.specOwned`): their cached path requires both levels' caches `cacheStore` of their sizes
    (`snapCachesFresh`, `csOwnP`'s cache), and both levels are owned (the conf state with its cache, held by
    the snapshot's owner): levels of no frozen root;
  - the same over `PbOwnedMarshalOk` (pinsnap, 2026-12-12): `proto.MarshalPbOwnedM` (`MarshalOptions.modelMarshal.wp_proofOwnedM`),
    over the five conjuncts of `PbOwnedOk` the default marshal uses (the uncached size pass leaving `ownCFresh`,
    the cached append on it), and `walpb.Snapshot`'s `PbModelSize`/`PbModelAppend.specOwnedAt` (`specOwned` with
    the conf state pointer pinned): the same owned levels, the same argument;
  - the failing specs (#37, `PbMarshalFailOk`, 2026-12-04): `proto.MarshalCachedPbFail` and
    `proto.MarshalAppendCachedPbFail` require their root's `pbFailFresh` (`PbFailFresh.lean`), a witness
    produced only by `PbMarshalFailOk`'s `PbModelSize(false)` (through `proto.SizePbFail`, an uncached
    `proto.Size`), the shape of a default marshal; the owned `proto.MarshalCachedPbOwnedFail` and
    `proto.MarshalAppendCachedPbOwnedFail` run on `ownCFresh`, as the owned specs above;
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
  (#81 K-a1, 2026-12-04) The same `codecV2.Marshal` is also translated with its body
  (`Code/google_golang_org/grpc/encoding/proto.lean`) and proved over the cached specs
  (`grpc.encoding.proto.codecV2__Marshal.wp_proof`: `SizePbOwned`/`SizePbFresh`, then the cached marshal
  on the `ownCFresh`/`pbCacheFresh` they leave).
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
(`cbRoC`: each `SingleMessage` frozen, `↦□`, its unknown fields too since 2026-12-03) freeze every level. A new instance whose `roC` holds a level
writable (the cache mode `any` for a "fractionally shared message that is not frozen", `PbCache.lean`)
would make both axioms false at its type: it must not be registered so.

**What this excludes** is exactly #37's D-A race: a `UseCachedSize` call that reads a cache stored before
freezing (sized, then written) and stores a stale-derived parent after another thread's `Size`
refreshed it (`models/internal/pbcachetest`: `TestConcurrentDefaultMarshalOverStaleChild`,
`TestCachedSizeConcurrentStaleExcluded`; the review's `cx/cx_test.go`: a cached `MarshalAppend` of a
`raftpb.Message` sized, written, then frozen panics with a size mismatch).

**Why an existential over `PbFreshOk`, not an instance's field** (the first review's findings 1-2,
`/shared/tmp/zeldovich-proving-3/pb37/review-cached/review.md`): a witness an instance could define
freely could be implied by `roC` (the cached marshal then runs on `roC` alone: the counterexample at
`raftpb.Message`). Here the witness carries its contract: a predicate is a witness only if the cached
size and append hold under it, so `roC` alone yields one only at a type where they hold on `roC` alone.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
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

/-- **Some witness meeting `PbFreshOk I` holds of the message at `l` holding `c`** (see the file
header): introduced by `proto.SizePbFresh`, consumed by `proto.MarshalAppendCachedPb` and
`proto.MarshalCachedPb`. -/
def pbCacheFresh (I : PbTypeC GF) (l : Loc) (c : I.data.C) : IProp GF :=
  iprop(<pers> ∃ fresh : Loc → I.data.C → IProp GF, ⌜PbFreshOk I fresh⌝ ∗ fresh l c)

instance pbCacheFresh_persistent (I : PbTypeC GF) (l : Loc) (c : I.data.C) :
    Persistent (pbCacheFresh I l c) := by
  unfold pbCacheFresh; infer_instance

/-- A witness meeting `PbFreshOk` makes `pbCacheFresh`. -/
theorem pbCacheFresh_intro (I : PbTypeC GF) (fresh : Loc → I.data.C → IProp GF)
    (hf : PbFreshOk I fresh) (l : Loc) (c : I.data.C) :
    fresh l c ⊢ pbCacheFresh I l c := by
  haveI := hf.1 l c
  iintro #H
  unfold pbCacheFresh
  imodintro
  iexists fresh
  iframe H
  ipureintro; exact hf

end defs

end EtcdGrove
end Perennial

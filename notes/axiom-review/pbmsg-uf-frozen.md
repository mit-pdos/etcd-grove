# Axiom review: a handed-out raftpb message's unknown fields are never written (`pbMsg`'s frozen unknown fields)

2026-12-03, helper pb37-h-pbmsg of the pb37 lead (#37 S3d; the condition coordinator-E set on the change of
raft's `pbMsg`, #37 7365093280 item 3, on the request #37 7361501115).

## The claim

`pbMsg T l uf` (`Proof/go_etcd_io/raft/v3/InvPbCore.lean`) changes from an invariant owning all three hidden
fields at fraction 1,

    inv pbN (∃ st sc us, state ↦ st ∗ sizeCache ↦ sc ∗ unknownFields ↦ us ∗ us ↦* uf) ∗ ⌜ufWire … uf⌝

to the invariant keeping `state` and `sizeCache` (which protobuf-go's runtime writes: the message-info cache,
atomically, and the size cache, by `Size`/`Marshal`) and the unknown fields frozen beside it,

    inv pbN (∃ st sc, state ↦ st ∗ sizeCache ↦ sc) ∗ (∃ us, unknownFields ↦□ us ∗ us ↦*□ uf) ∗ ⌜ufWire … uf⌝

as walpb's `recHidden` (S3 inc. 1). For a verified proof this is no change of strength (no proof could write
the field through the old invariant either: a store of a slice is not atomic). What changes is what the
trust-boundary axioms that **return** a `pbMsg` claim of their fresh object: that from then on nobody writes
its `unknownFields` field or the bytes it points to. That is false only if some code writes a message's
unknown fields after it has been handed out (decoded, cloned or allocated and frozen), by Go code we
translate or by protobuf-go behind an axiom.

## Method

1. The Go sources at the pinned revisions (`etc/goose.py`), extracted with `git archive`: raft `f3888e784`
   (project `raft`, and `raft-tla`, same revision), raft-witness `13190826c`, raft-noax `099a772b7`, etcd's
   fork `d60ae0595` (server, WAL, rafthttp, pbutil, apply), and this repository's `examples/` (kvfile,
   antithesis, kvreconf, kvraft, kvwitness, tracecheck, the WAL tester's `walref`, specreq). Non-test files.
2. Searched for every way a protobuf message's unknown fields are written: `proto.Unmarshal`/
   `UnmarshalOptions`, `proto.Merge`, `proto.Reset`, the generated `Reset()` (`*x = T{}`), `pbutil.
   MustUnmarshalMessage`, raft-noax's `UnmarshalConfChangeV1/V2`, a whole-struct store `*p = …` or `*p = *q`,
   a direct `x.unknownFields =` outside the generated code, and the protobuf model's receiver-writing
   methods (`PbModelUnmarshal`, `PbModelReset`, `PbModelMergeFrom`, `PbModelDecodeField`, `PbModelMerge`),
   which only `proto.*`'s trusted dispatch calls, on the destination of the call above them.
3. For each site at a raftpb type: is the destination fresh (allocated in that function, nobody else holds
   it) or does it hold a message something may already hold as frozen?
4. The Lean side: every trust-boundary axiom whose spec mentions `pbMsg` or a predicate built on it
   (`entRoC`, `entPtsCC`, `msgRoC`, `hsRoC`/`hsCells`, `ownConfChange`, `csRoC`, `snapRoC`, `ownSnapCC`, ...),
   and every `TrustedCode` model at raftpb: does any take a `pbMsg` (frozen) object and write it?

## Sites

| Site | Destination | Verdict |
|---|---|---|
| raft `raft.go:1362-1370` (`stepLeader`'s pending-conf check), `util.go:224-235` (`DescribeEntry`) | `&pb.ConfChange{}` / `&pb.ConfChangeV2{}` allocated just before | fresh |
| raft `log_unstable.go:114,196`, `storage.go:213,234,262,265`, `log.go:295`, `raft.go:854`, `raftpb/confstate.go:31-32` | `proto.Clone` results | Clone writes only its new destination; the source is read |
| raft `storage.go:255-263` (`CreateSnapshot`: `EnsureSnapshot(ms.snapshot)`, `Metadata.Index/Term/ConfState`, `Data`) | the storage's own snapshot | writes regular fields only, never `unknownFields` (out of this claim's scope) |
| raft `raftpb/raft.pb.go` `Reset()` of every type | — | no caller in raft (any tree) |
| raft-witness: the same sites (`raft.go:1454-1462`, `util.go:250-258`) | fresh | fresh |
| raft-noax `raftpb/noax.go` (`CloneEntry`/`CloneConfState`/`cloneSnapshotMetadata`/`CloneSnapshot`: `c.unknownFields = cloneUnknown(…)`; `UnmarshalConfChangeV1/V2`: `*c = ConfChange{}`, `consumeUnknown`) | `c := &T{}` of the clone; the unmarshal callers' `&pb.ConfChange{}` (`raft.go:1354-1361`, `util.go:222-230`) | fresh (and the part's own `pbMsg` is already wholly frozen, `RaftNoAx/Proof/.../InvPbCore.lean`) |
| WAL `wal.go:568-785` (`readAll`: `state = MustUnmarshalState(…)`, `state.Reset()` on the error arms) | `state`: `&raftpb.HardState{}` or `MustUnmarshalState`'s fresh `&s` | owned, not frozen, until success: the proof holds it as `WalHsOwn`'s `HsO` (`hsOwnC`, every field at 1) and freezes it into `pbMsg` only after the last write (`walRaftHsO_freeze`); `Reset` is `HardState.Reset.impl` on the owned object (`notes/axiom-review/hsown-reset.md`) |
| WAL `wal.go:1060-1092` (`validSnapshotEntries`: `state = MustUnmarshalState(…)`) | fresh each time | fresh |
| WAL `wal.go:1164-1220` (`verifyRange`: `pbutil.MustUnmarshalMessage(state, rec.Data)` in a loop) | one `&raftpb.HardState{}` decoded into repeatedly | a reused destination, but never handed out before the loop ends (only returned); and `verifyRange` has no spec or proof. A proof of it would hold `state` owned (as `readAll`'s), not through `UnmarshalPb`'s `decC` (whose next decode needs `blank`); no axiom is involved |
| WAL `decoder.go:215-227` (`MustUnmarshalEntry`/`MustUnmarshalState`) | `var e/s` local | fresh |
| WAL `decoder.go:82,128,143` (`rec.Reset()`, `proto.Unmarshal(…, rec)`) | `walpb.Record` | not raftpb (walpb's `recHidden`, already frozen beside its invariant) |
| WAL `wal.go:951,1004`, `wal.go:727,1088,1204`, `unsaved.go:72` | `walpb.Snapshot`, fresh | not raftpb |
| rafthttp `http.go:134-135`, `msg_codec.go:69`, `msgappv2_codec.go:226-227,243` | `var m raftpb.Message` / `&raftpb.Entry{}` local to the decode | fresh (`msgAppV2Decoder.decode`'s `m` is a local of each call) |
| etcd `storage/util.go:117`, `etcdserver/server.go:1963`, `apply/apply.go:29` | `var cc` / `var raftReq` local | fresh (`InternalRaftRequest` is etcdserverpb) |
| etcd `snapshot_merge.go:78` (`m.Snapshot = snapshot`) | raft's outgoing message | a regular field, not `unknownFields` (out of this claim's scope) |
| etcd `client/v3/kv.go:105` (`proto.Merge`) | `RangeResponse` | not raftpb (the only `proto.Merge` in etcd's non-test code) |
| examples: `kvfile/storage.go:107-121`, `antithesis/node.go:598`, `antithesis/harness.go:148,154`, `kvreconf/kv.go:538-546`, `kvraft/replica.go:369-377`, `kvwitness/kv.go:156`, `tracecheck/sim.go:343-351`, `tracecheck/concurrent.go:314-322`, `walref/read.go:193-204`, specreq's `raftpb/messages.go:96`, `raftpb/confchange.go:25,43`, `raftnode/confchange.go:56`, `pkgleaves/leaves.go:32,44` | `&pb.X{}` or `var x pb.X` declared just before (inside the loop body where in a loop) | fresh |
| `go vet`'s copylocks | — | a raftpb message embeds `protoimpl.MessageState` (`pragma.DoNotCopy`): a struct copy `*p = *q` is flagged; none in the searched code |

protobuf-go itself writes a message's `unknownFields` only in the destination of an unmarshal or a merge
(`impl.unmarshalPointer`/`mergeUnknown`, `Reset`) and through `ProtoReflect().SetUnknown`, which no translated
code calls; `Marshal`/`Size`/`Equal`/`Clone` read the source's (`Clone` = `New` + merge into the new one).

## The Lean side

- No axiom decodes or merges into a frozen object: the destinations are owned (`blank l` in
  `proto.UnmarshalPb`, `pbutil.MustUnmarshalMessage(Pb)`; `p ↦ x` in `proto.UnmarshalConfChange(V2)`,
  `proto.Unmarshal` at mvccpb). No axiom of `proto.Merge`/`proto.Reset` at a raftpb type exists.
- The only `TrustedCode` model writing a raftpb message is `HardState.Reset.impl`, used only through
  `walRaftHsO_reset` on the owned `hsOwnC` (above).
- The axioms that take a frozen raftpb message only read it: `proto.MarshalPb`, `MarshalAppendPb`,
  `MarshalAppendCachedPb`, `MarshalCachedPb`, `SizePb`, `SizePbFresh`, `SizeMessage`, `MarshalConfChange(V2)`,
  `MarshalBootConfChange`, `DescribeConfChange`, RaftWitness's `proto.SizeEntry` (`sizeCache` is written,
  and stays in the invariant).

## Verdict: no writer; the change is sound

No translated code path, in any tree holding raftpb, writes the unknown fields of a raftpb message after it
is handed out. The returning axioms whose claim gets stronger, and which this supports: `proto.UnmarshalPb`
and `proto.ClonePb` (at the registered `Entry` and `Message`, through `decC`: `entPtsCC`, `msgPtsCC`; at
`HardState` its `decC` is `hsDecC`, owned whole, with no `pbMsg`, so unchanged), `pbutil.MustUnmarshalMessage`
(`decC`, the same),
`proto.UnmarshalConfChange(V2)` (`ownConfChange(V)`), `proto.CloneConfState`, `proto.CloneSnapshot`
(`csPtsCC`, `ownSnapCC`), and RaftWitness's `proto.CloneEntry` and its own copies of these. Each returns a
fresh object no one else holds, whose unknown fields only protobuf-go's decoder or merge into it wrote,
before the return.

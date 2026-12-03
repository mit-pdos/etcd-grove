# Axiom review: a handed-out `walpb.Snapshot`'s unknown fields are never written (`snapHidden`'s frozen unknown fields)

2026-12-03, helper pb37-h-snaphid of the pb37 lead (#37 S3d; the condition coordinator-E set on the
change of raft's `pbMsg`, #37 7365093280 item 3, applied to walpb's `snapHidden`, as
`notes/axiom-review/pbmsg-uf-frozen.md` did for raftpb).

## The claim

`snapHidden l uf` (`Proof/go_etcd_io/etcd/server/v3/storage/wal/walpb/PbSnapshot.lean`) changes from an
invariant owning all three hidden fields at fraction 1,

    inv pbN (∃ st sc us, state ↦ st ∗ sizeCache ↦ sc ∗ unknownFields ↦ us ∗ us ↦* uf) ∗ ⌜ufWire walSnapSchema uf⌝

to raft's `pbMsg walpb.Snapshot l uf`: the invariant keeping `state` and `sizeCache` (with the size
cache's flag, whose carrier at `walpb.Snapshot` is `False` for now: the flag is never set) and the
unknown fields frozen beside it,

    (∃ γ, inv pbN (∃ st sc o, state ↦ st ∗ sizeCache ↦ sc ∗ pbCacheSt … γ sc o)) ∗
      (∃ us, unknownFields ↦□ us ∗ us ↦*□ uf) ∗ ⌜ufWire walSnapSchema uf⌝

For a verified proof this is no change of strength (no proof could write the field through the old
invariant: a store of a slice is not atomic). What changes is what a trust-boundary axiom that returns
or takes a frozen `walpb.Snapshot` (`walSnapRoC`, `walSnapAt`, `walSnapIdTerm`, the registered
instance `pbSnapC`'s `roC`) claims: that from then on nobody writes its `unknownFields` field or the
bytes it points to. That is false only if some code writes a `walpb.Snapshot`'s unknown fields after it
has been handed out (decoded, cloned, or allocated and frozen), by Go code we translate or by
protobuf-go behind an axiom. (Its nested `ConfState` is already `pbMsg raftpb.ConfState`,
`walCsHidden`, covered by the raftpb review.)

## Method

1. The Go sources at the pinned revisions (`etc/goose.py`): etcd's fork `d60ae0595` (WAL, walpb,
   pbutil, storage, etcdserver; fetched into the scratch directory, `git archive`), and this
   repository's `examples/` (the WAL tester `examples/etcd/wal`, its `crashtest/walref`, specreq's
   `etcdserverboot`). Non-test files. raft, raft-witness and raft-noax have no `walpb`.
2. Searched for every `walpb.Snapshot` (`grep -rn 'walpb\.Snapshot'`) and every way a protobuf
   message's unknown fields are written: `proto.Unmarshal`, `pbutil.MustUnmarshalMessage`,
   `proto.Merge`, `proto.Reset`, the generated `Reset()` (`*x = Snapshot{}`), `SetUnknown`, a
   whole-struct store, a direct `.unknownFields =` outside the generated code, and the protobuf model's
   receiver-writing methods (`PbModelUnmarshal`, `PbModelDecode`, `PbModelDecodeField`,
   `PbModelReset`, `PbModelMergeFrom`, `PbModelMerge`), which only `proto.*`'s dispatch
   (`models/protobuf-go/proto`: `Unmarshal`, `Reset`, `Merge`, `Clone`) and each other call, on the
   destination of the call above them.
3. For each site: is the destination fresh (allocated in that function, or in that loop iteration,
   nobody else holds it) or one something may already hold frozen?
4. The Lean side: every trust-boundary axiom and `TrustedCode` model at `walpb.Snapshot`.

## Sites

| Site | Destination | Verdict |
|---|---|---|
| WAL `wal.go:726-727` (`readAll`, `case SnapshotType`: `var snap walpb.Snapshot; pbutil.MustUnmarshalMessage(&snap, …)`) | a local of the `case` body, each record | fresh |
| WAL `wal.go:950-951` (`segmentContainsSnapshot`, `wal.go:931`: `var snap`; `proto.Unmarshal(rec.Data, &snap)`) | local of the `case` body | fresh |
| WAL `wal.go:1087-1088` (`validSnapshotEntries`: `loadedSnap := &walpb.Snapshot{}`; `MustUnmarshalMessage(loadedSnap, …)`, then appended to `snaps`) | allocated just before; handed out (appended) only after the decode | fresh |
| WAL `wal.go:1203-1204` (`verifyRange`: `var loadedSnap`) | local of the `case` body | fresh |
| WAL `unsaved.go:71-72` (`Unsaved`: `var snap`; `MustUnmarshalMessage`) | local | fresh |
| WAL `wal.go:209` (`Create`: `SaveSnapshot(&walpb.Snapshot{Index, Term})`), `wal.go:397` (`Open(…, &walpb.Snapshot{})`), `wal.go:836` (`w.start = &walpb.Snapshot{}`), `wal.go:1013` (`LatestSnapshotEntry`'s `&walpb.Snapshot{}`) | composite literals | never written after |
| WAL `wal.go:436` (`openAtIndex`: `snap := startSnap.Clone()`; `record.go:33-38`: `proto.Clone(s)`) | `Clone`'s new message | Clone writes only its fresh destination (`PbModelClone`: `PbModelMergeFrom` into `&Snapshot{}`); the source is read |
| WAL `wal.go:1552` (`SaveSnapshot(e)`) | the caller's snapshot | read only (`MustMarshalMessage(e)`, `e.GetIndex()`, ...) |
| WAL `wal.go:1646` (`dropStart`), `LatestSnapshotEntry` | read only | — |
| `storage/storage.go:62-66` (`SaveSnap`: `walsnap := walpb.Snapshot{Index, Term, ConfState: snap.Metadata.GetConfState()}`) | a local literal; its `ConfState` is raft's, shared | the walpb level is never written after; the shared `ConfState` is only read (`SaveSnapshot` marshals it) |
| etcdserver `bootstrap.go:803` (`SaveSnapshot(&walpb.Snapshot{…, ConfState: &cs})`) | literal | never written after |
| etcdserver `bootstrap.go:825-827` (`openWALFromSnapshot`: `var walsnap`; `walsnap.Index, walsnap.Term = …`) | local, before it is passed to `wal.Open` | regular fields only, never `unknownFields`, and before sharing |
| etcdserver `bootstrap.go:492` (`newestSnapshotEntry`) | read only | — |
| `walpb/record.pb.go:97` (`(*Snapshot).Reset`) | — | no caller in the searched code (the only `Reset` calls in the WAL are `rec.Reset()` on a `walpb.Record` and `state.Reset()` on an owned `raftpb.HardState`) |
| etcd's only `proto.Merge` (`client/v3/kv.go:105`) | `RangeResponse` | not walpb |
| examples: `examples/etcd/wal/wal.go:185,390`, `crashtest/walref/read.go:77,85` (literals), `read.go:203-204` (`var s walpb.Snapshot`; `proto.Unmarshal(…, &s)`), specreq `etcdserverboot/storage.go:59` (literal) | literal / local | fresh, never written after |
| `etcdutl`, `tools/etcd-dump-logs`, `server/verify` | — | not translated; and only fresh locals (`v3_snapshot.go:576`, `raw.go:134`) or reads |
| the generated `pbmodel_gen.go` methods | `PbModelUnmarshal`/`Decode`/`DecodeField`/`Reset`/`Merge`/`MergeFrom` write the receiver | reached only from `proto.Unmarshal` (the destinations above, all fresh), `proto.Clone` (its new message), `proto.Merge`/`proto.Reset` (no call at walpb.Snapshot); `PbModelMergeFrom`'s nested `m.ConfState.PbModelMergeFrom` writes the receiver's own conf state, which in `Clone` is the freshly allocated one |

protobuf-go itself writes a message's `unknownFields` only in the destination of an unmarshal or a merge
(`impl.unmarshalPointer`/`mergeUnknown`, `Reset`) and through `ProtoReflect().SetUnknown`, which no
translated code calls; `Marshal`/`Size`/`Equal`/`Clone` read the source's.

## The Lean side

- `TrustedCode/.../walpb.lean` models only `Record.Reset` and the package `init`; nothing at
  `walpb.Snapshot`.
- The axioms at the type are `snapEncC_ok` (pure), `pbSnapC_reg` (the registration's shape), and the
  generic ones that reach it through the registration: `pbRegistryOk` (`PbCodecOk pbSnapC`: its method
  conjuncts take the frozen object `roC` = `walSnapRoC` and only read it, `PbModelUnmarshal`'s takes
  `blank l`, owned) and `pbutil.MustUnmarshalMessage` (destination `blank l`, owned; returns `decC` =
  `snapOwnC`, owned whole). No axiom decodes or merges into a frozen `walpb.Snapshot`.
- Every frozen `walSnapRoC` is made by a proof (`snapOwnC_freeze`, `CreateSnap`'s `walSnapAt_lit`,
  `StorageRep`, `OpenWalDefs`, the WAL tester's `SnapAu`/`RestartAu`) from an object it owns whole, after
  the last write.

## Verdict: no writer; the change is sound

No translated code path writes the unknown fields of a `walpb.Snapshot` after it is handed out: every
decode or merge destination is a fresh local or a fresh allocation, written before it is shared. The
claims that get stronger (that a frozen `walpb.Snapshot`'s `unknownFields` stays put) are those of
`pbRegistryOk` at `pbSnapC` (its text unchanged; its method conjuncts now take a frozen object whose
unknown fields are readable) and of `pbutil.MustUnmarshalMessage` (unchanged: it returns an owned
object).

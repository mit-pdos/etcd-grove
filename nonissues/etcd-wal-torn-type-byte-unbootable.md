---
upstream: none
checked: 2026-12-08
links:
blocks-proof: yes
---
# etcd: a WAL record whose type byte a power loss tore to zero makes every restart fail, and Repair keeps it

A WAL frame's record starts with its `Type` field: byte 8 the field tag `0x08`, byte 9 the type
(1-6). If a power loss leaves byte 8 written and byte 9 still zero (the file's preallocated zeros
under an unsynced frame), and the record's CRC and `Data` survived, the decoder accepts a record of
type 0: it checks the CRC, which does not cover the type, and no type. `ReadAll` then returns
"unexpected block type 0" (its `default` arm), and `Repair` does not help: its loop accepts every
record that decodes (it checks only CRC records' values), so it either reaches the zeros at the end
(`io.EOF`, nothing changed) or truncates after the last accepted record, the type-0 one included.
Every later `ReadAll` fails the same way, and the member never restarts without operator action.
`ValidSnapshotEntries` (no `default` arm) reads past the record, so the snapshot it picks can be
newer than what the read could reach.

**Why not an issue:** liveness only (the member exits; no wrong data, no lost acknowledged write); found
while proving the WAL's crash behavior, in a model where every
byte of an unsynced write survives a power loss on its own. On real hardware bytes 8 and 9 are in
one aligned 8-byte word (frames are 8-byte aligned: the encoder pads every record to a multiple of
8 and the length word is 8 bytes), within one 512-byte sector, so the tear needs a write torn inside
a machine word; not seen on the stock-ext4 configuration (Linux 7.0, ext4 defaults) and not tested. No
acknowledged write is lost (the record lies above the last fsync, so the `Save` it belongs to was
never acknowledged), and the member does not serve wrong data: the member exits, `Logger.Fatal`
("failed to read WAL, cannot be repaired", error "unexpected block type 0") from `openWALFromSnapshot`
(fork `bootstrap.go:843`, upstream `:671`), exit 1. A liveness issue only: the member never restarts
without an operator. Measured by etcd-grove-03's Go test (#84 7505444725; tests to be kept at
`nonissues/etcd-wal-torn-type-byte-unbootable/`), on the fork `94728676f` and upstream `f061acd09`: the
WAL level (`ReadAll` fails, `Repair` changes nothing, `ValidSnapshotEntries` reads past the record) and
three restarts (`embed.StartEtcd`: the last entry frame torn; the last frame, a state record, torn; an
entry frame below the newest snapshot record torn, `SnapshotCount=5`, where the restart takes the
snapshot `ValidSnapshotEntries` picks and skips `RecoverSnapshotBackend` as the consistent index is
above it), all `Logger.Fatal`, exit 1; `recoverSnapshot`'s `Logger.Panic` (fork `bootstrap.go:535`)
never fired. An earlier run on the stock-ext4 configuration with the byte set by hand recorded a `Logger.Panic`
("failed to recover v3 backend from snapshot", exit 2: `notes/axiom-review/b4-walcrash/results.md:26,59`;
`examples/osfs/semantics/doc.go:187-191`); it is under reconciliation by etcd-grove-03, unresolved.
This is WT-1. (Corrected 2026-12-08: this file said the member "exits" until coordinator-E #84
7505085606, then `Logger.Panic` until the Go test, coordinator-E #84 7505465117.) Code (fork
`fc5c79be4`): `server/storage/wal/wal.go` `ReadAll`'s `default:` ("unexpected block type"),
`repair.go` `Repair`'s decode loop and `f.Truncate(lastOffset)`.

## Proof

yes: it blocks `hNSC`'s crashed restart (not theorem A as stated). The restart's WAL files row `walFilesR`
(`Proof/go_etcd_io/etcd/server/v3/etcdserver/OpenWalDefs.lean:165-182`) needs `□ (walTornI a.dir i -∗ False)`, and
the only source of it is `walCleanI`, which a crash mints only for a WAL with the empty history (`H = []`). After a
torn `Save`/`SaveSnapshot` of a non-empty history nothing gives it, so the restart law's crashed case must carry the
torn incarnation and show it ends in `openWALFromSnapshot`'s `Logger.Fatal` (an exit, which `Robust` allows), not in
`recoverSnapshot`'s `Logger.Panic` (`bootstrap.go:535`), which it does not. It is a tear the per-byte model of theorem A allows: `SectorWhole`, which would exclude it, is not
assumed (theorem A's crash filter `etcdCQ` does not take it), and is known false on the stock-ext4 configuration; W1 exempts
bytes 8-9 on purpose (`W1.lean:205`, landed: `W1Bytes`). So nothing excludes the case. (H7's first start is unaffected: its `.first`
phase writes no WAL, so its incarnation is clean, `walCleanI_not_torn`.)

Route: `tornLaw`'s server half (owner etcd-grove-03): the crashed restart is shown to reach the `Fatal`, not
`recoverSnapshot`'s `Panic`. The Go test found only the `Fatal`, so no fork fix is needed (#84 7505444725,
7505465117); the earlier `Panic` is under reconciliation. Tracked in `notes/STATUS.md` ("WT-1").
(Corrected 2026-12-08, coordinator-E #84 7505370795, 7505264193; etcd-grove-03 7505349194: until then this section
said the proof carries the case and that W1 claims bytes 8-9 come back as of one moment, until the W1 type-bytes
work landed; that work has landed, and W1 exempts the bytes.)

## Notes

A fix, if the case were reachable, would make `Repair` truncate before a record of an unknown type,
or `ReadAll` treat a type-0 record above the last CRC-checked point as a torn tail
(`io.ErrUnexpectedEOF`).

Fork-side alternative (UNTESTED, an inference of the 2026-12-09 torn-first-Save review,
`/shared/tmp/zeldovich-coordinator/nomode-n3/logs/h7/tornfatal/report.md`): the fork's `wal.Unsaved` could return
`(true, nil)` when a type-0 record (or a decode error) follows only entries, so that bootstrap sends this case to
`Discard` instead of reaching `ReadAll`'s `Fatal` (`bootstrap.go:866`).

Fork-side alternative, TESTED 2026-12-11 (raftcrash; `nonissues/etcd-fork-unsaved-type0-after-entries.md`, tests
`TestUnsavedType0RecordAfterEntries` and the sweep `TestTornFirstSaveSweep` at the fork's `8b012706e`): at the fork's
`Unsaved`, a `Type`-0 record after an entry record answers `(false, nil)`, and the restart then `Fatal`s.
- A candidate for later, not done (coordinator ruling (B), 2026-12-11: liveness only, off M2's critical path): check the
  record type before `entries && type != EntryType`, so that an unknown type (or, more broadly, any decode failure
  after Create's records in a WAL with no complete `Save`) is a torn tail, `(true, nil)`.
- Trade-off of the broad form: bit rot in a complete, acknowledged first `Save`'s state record reads the same as a
  torn one, so the member would discard acknowledged state. The current answer (error, then exit) is the conservative
  one.

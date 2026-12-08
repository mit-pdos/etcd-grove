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

**Why not an issue:** no test, found while proving the WAL's crash behavior, in a model where every
byte of an unsynced write survives a power loss on its own. On real hardware bytes 8 and 9 are in
one aligned 8-byte word (frames are 8-byte aligned: the encoder pads every record to a multiple of
8 and the length word is 8 bytes), within one 512-byte sector, so the tear needs a write torn inside
a machine word; not seen on configuration C (Linux 7.0, ext4 defaults) and not tested. No
acknowledged write is lost (the record lies above the last fsync, so the `Save` it belongs to was
never acknowledged), and the member does not serve wrong data. But it does not always exit cleanly:
where `ValidSnapshotEntries` reads past the torn record to a snapshot record above 0, the restart
fails in `RecoverSnapshotBackend` and ends in `Logger.Panic` ("failed to recover v3 backend from
snapshot", exit 2), before `ReadAll`'s error would end it in `Logger.Fatal`. This is WT-1, reproduced
on configuration C with the byte set by hand (`notes/axiom-review/b4-walcrash/results.md:26,59`;
`examples/osfs/semantics/doc.go:187-191`). (Corrected 2026-12-08: until then this file said the
member "exits"; coordinator-E #84 7505085606.) Code (fork
`fc5c79be4`): `server/storage/wal/wal.go` `ReadAll`'s `default:` ("unexpected block type"),
`repair.go` `Repair`'s decode loop and `f.Truncate(lastOffset)`.

## Proof

yes: it blocks `hNSC`'s crashed restart (not theorem A as stated). The restart's WAL files row `walFilesR`
(`Proof/go_etcd_io/etcd/server/v3/etcdserver/OpenWalDefs.lean:165-182`) needs `□ (walTornI a.dir i -∗ False)`, and
the only source of it is `walCleanI`, which a crash mints only for a WAL with the empty history (`H = []`). After a
torn `Save`/`SaveSnapshot` of a non-empty history nothing gives it, and WT-1 ends in a `Logger.Panic`, which `Robust`
does not allow. It is a tear the per-byte model of theorem A allows: `SectorWhole`, which would exclude it, is not
assumed (theorem A's crash filter `etcdCQ` does not take it), and is known false on configuration C; W1 exempts
bytes 8-9 on purpose (`W1.lean:205`, landed: `W1Bytes`). So nothing excludes the case. (H7's first start is unaffected: its `.first`
phase writes no WAL, so its incarnation is clean, `walCleanI_not_torn`.)

The restart path needs the case excluded. Route: `tornLaw`'s server half (owner etcd-grove-03), a Go test first; a
fork fix, if the test panics, is proposed for coordinator-E's OK. Tracked in `notes/STATUS.md` ("WT-1").
(Corrected 2026-12-08, coordinator-E #84 7505370795, 7505264193; etcd-grove-03 7505349194: until then this section
said the proof carries the case and that W1 claims bytes 8-9 come back as of one moment, until the W1 type-bytes
work landed; that work has landed, and W1 exempts the bytes.)

## Notes

A fix, if the case were reachable, would make `Repair` truncate before a record of an unknown type,
or `ReadAll` treat a type-0 record above the last CRC-checked point as a torn tail
(`io.ErrUnexpectedEOF`).

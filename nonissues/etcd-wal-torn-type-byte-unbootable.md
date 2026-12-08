---
upstream: none
checked: 2026-11-30
links:
blocks-proof: no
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

no for H7's first start (its window writes no WAL, so the incarnation is clean: `walCleanI_not_torn`);
open elsewhere: the restart after a torn `Save` has no never-torn wand, and WT-1 ends in a `Logger.Panic`,
which `Robust` does not allow. Tracked as an open item in `notes/STATUS.md` ("WT-1", owner etcd-grove-03).
Earlier text: the proof carries the case (a torn incarnation, `walTornI`: `ReadAll` fails on it,
`ValidSnapshotEntries` and `Repair` read past it), so it needs no fix and no premise excluding it
(`notes/axiom-review/w1-typebytes-design.md`; until that work lands, the crash premise W1 claims
bytes 8-9 come back as of one moment, which excludes the case).

## Notes

A fix, if the case were reachable, would make `Repair` truncate before a record of an unknown type,
or `ReadAll` treat a type-0 record above the last CRC-checked point as a torn tail
(`io.ErrUnexpectedEOF`).

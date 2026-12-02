---
upstream: none
checked: 2026-11-29
links: []
blocks-proof: no
---

# wal: Open accepts short-hex segment names and a sequence gap after segment 0

`wal.Open`/`ReadAll` read the WAL directory's segments by name, and two checks on those names are
looser than the names `wal` writes (`walName`, `%016x-%016x.wal`):

- `parseWALName` (`server/storage/wal/util.go`) parses with `fmt.Sscanf(str, "%016x-%016x.wal", …)`,
  where `%016x` is a maximum width, not an exact one. A short name such as `1-3.wal` parses as
  sequence 1, index 3 and is read as a segment.
- `isValidSeq` (same file) checks `lastSeq != 0 && lastSeq != curSeq-1`, so after a segment of
  sequence 0 any sequence passes. The names `0, 2` (no segment 1) are accepted.

`TestShortHex` and `TestGap` in [etcd-wal-lenient-segment-names/](etcd-wal-lenient-segment-names/)
log this. Each creates a 2-entry WAL with `wal.Create` and `Save`, adds an empty file named `1-3.wal`
or `0000000000000002-0000000000000003.wal`, then `Open`s and `ReadAll`s. Both read the 2 entries with
a nil error.

The same file has two controls, run at the fork's pin `be2e254` (go1.27.3; drop the file into
`server/storage/wal`):
- `TestIgnored`: `.tmp`, `.wal.broken` and `foo.wal` files are ignored.
- `TestDirEntry`: a directory under a parsing `.wal` name makes `Open` fail.

**Why not an issue:** etcd never writes such names. `Create`, `cut` and `Repair` name segments
`walName(seq, index)` with consecutive sequence numbers, starting at 0. A short or gapped name exists
only if another program writes into the WAL directory, which etcd does not support.

The leniency also makes nothing worse than what such a program could already do: it could write a
well-formed segment of its own. A stricter check (an exact width, `isValidSeq` starting from the
first segment's sequence) would turn this into an `Open` error.

## Proof

no: the proof's WAL contract admits no such state. `walFilesC` asserts the directory's layout
(`walDiskAtI`), whose `WalAbsD.names`, `nameBound` and `seqName` (`Proof/.../storage/wal/Abs.lean`)
make the directory's `.wal`-suffixed regular files exactly the segments `walFileName (first+k) ix`.
That means 16-digit hex with consecutive sequence numbers, and the WAL's directory claim
(`WalDirClaim`) excludes other writers.

`Open`, `readWALNames`, `checkWALNames`, `isValidSeq`, `searchIndex`, `openWALFiles` and `ReadAll`
are proved over this relation. The only trust they add on names is `fmt.SscanfWalName.wp_proof`.

Found by the review of the restart contract's skipped fallbacks (2026-11-29, #50; restart branch
`etcd-safe-bootrestart/2026-11-29`).

## Notes

Upstream not searched. Two fixes would make the checks match `walName`: parse with an exact width
(check the name's length, or `len(str) == 37`), and start `isValidSeq` from the first name's sequence
(`lastSeq` set on the first iteration, not only when non-zero).

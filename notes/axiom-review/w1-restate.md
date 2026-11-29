# W1 restated (option B) and `OsFile.rzs` removed: design (2026-11-29, W1-B)

Approvals: GitHub #50, coordinator-E 2026-11-29T01:15:05Z (option B: W1 over the CRC-covered bytes, the
header bytes proved from the fork's zero invariant, (c) dropped if it falls out, a fresh review) and
05:59:41Z (Upamanyu: remove `OsFile.rzs`; "if W1 still needs the distinction somewhere, don't keep it in
the semantics' state: state it at the trace level, and post the proposed text first").

**Status: stopped at step 1.** W1 still needs to tell a resize's zeros from a write's bytes in one place,
`cut`'s truncate window (below). Per the approval, nothing is changed in Lean; this note carries the
proposed texts for the coordinator to post. No trusted text was edited.

## 1. What W1 must exclude, and why a value-only "as of one moment" does not

W1's job is (a), "no accidental CRC-32C collision on a torn frame". The semantics keeps, per byte, the
synced value (stamp 0) and each value announced since (stamped with the change's number), and no record
of what the program *meant* to write. So W1 states (a) as "an accepted frame is as of one moment",
and the moments must be ones at which no torn frame is in the file. Two kinds of moment hold a torn
frame:

1. **Between the two `pwrite`s of a frame the page writer split** (any frame across a page boundary):
   the file holds the frame's first part and, under its rest, whatever was there (zeros, by the zero
   invariant). Excluded today by "every byte's candidate as of `n` is stamped `> 0`" (written since the
   sync): the rest's candidates are the synced zeros, stamp 0. This needs no resize/write distinction.
2. **`cut`'s truncate window** (`wal.go` `cut`, fork `fff4e9f06`, lines 1099-1110): `Seek(0, Current)`
   gives the flushed offset `off`, inside the frame whose rest the encoder still buffers;
   `Truncate(off)` announces zeros over `[off, pageEnd size)` stamped `r > 0`; then `w.sync()` flushes
   the rest (`pwrite`, stamp `s2 > r`) and fdatasyncs. As of `r`, the frame is its first part plus the
   truncate's zeros, every byte stamped `> 0`. A crash in the window (or after the flush, keeping the
   `r` zeros) gives that image, which the reader accepts only on a collision (or when the rest really
   is zeros). Today `AsOfW.not_rz_window` excludes it because `r ∈ f.rzs`. Without `rzs`, "as of one
   change since the sync" admits it, and the WAL proof would have to show a CRC mismatch on
   `first part ++ zeros`, which is false in general (a collision is a pure-math possibility).

The zero invariant does not help here: the bytes under the rest are zeros either way (the synced
fallocate zeros or the truncate's), and the value is what the reader sees. The CRC-covered restriction
does not help either: the torn bytes are `Data`. Every other resize on a `.wal` file is synced before a
frame lands on it (`filePipeline.alloc`'s `O_TRUNC`/fallocate: `cut` fdatasyncs `N.tmp` before naming it
`.wal`; `Repair`'s truncate: fsynced; `ReadAll`'s `ZeroToEnd`: fdatasynced since F-Z), so the window is
the only place.

**Answer to Upamanyu's "confirm that W1 needs no resize/write distinction": not confirmed.** It is
needed exactly for `cut`'s truncate window. Three ways out:

## 2. The options

**P1 (as the approval asks): the distinction at the trace level.** Proposed text:

> **W1** (at a crash, over the file-system steps `τ` of the execution since the last boot): every frame a
> fresh reader accepts in a crashed `.wal` file has its bytes other than its `Type` field (its length
> word, CRC field and `Data`) as of the last sync, or each as last written by a `pwrite` in `τ` (not by
> an `ftruncate`, a `fallocate` or an `open(O_TRUNC)` in `τ`), as of one step of `τ`.

Cost: the crash premise today sees only the states before and after the crash
(`fsSemWithS SQ Q`, `Q : OsState → OsState → Prop`, `GooseLang/Ext/Fs/Premises.lean:41`; Perennial's
`ExtSemantics.crash st st'`). A premise over `τ` needs either Perennial's crash relation (or an adequacy
theorem along executions) to pass the generation's steps, a change to a shared dependency shaped by this
premise, or a step log in `OsState`, which is semantics state again. Both restate `tQ` (the WAL tester)
and the planned `etcdCQ := W1 ∧ BoltCrashDb` (W1's signature changes). Large; not recommended.

**P2 (recommended): flush before truncating in `cut`** (fork change, three lines moved): call
`w.encoder.flush()` before `Seek(0, Current)`/`Truncate(off)` (the `w.sync()` after the truncate stays, so
the truncate is still made durable before the next file is named), so `off` is the end of the
last frame and the truncate zeroes only bytes past every frame. The final file is byte-for-byte the same
(today: truncate to `off`, then the flush writes the rest from `off`; after: the rest is written, then the
truncate is at its end); the format is etcd's. Then the window's torn frame never exists, and W1 needs
only what the semantics' stamps already say (synced, or announced since the sync):

> **W1**: after a power loss, every frame a fresh WAL reader accepts has its length word, CRC field and
> `Data` as of one moment: the last sync, or one change since it by which each of those bytes had been
> changed.

Lean: `AsOfW` loses its `rz` argument and `p.2 ∉ rz` (one conjunct less), `AsOfOne` reads
`f.cand`/`f'.cache` only, `rzs` goes from `OsFile`, `announce` and the ghost state (`Ghost.lean`
`OsMeta.rz`, `CrashTakeFiles`, `Truncate`, `Write`), `examples/osfs/semantics/data_resize_stamps.go` goes
(the brief's `model_resize_stamps.go` is this file; `doc.go:63`). The WAL proof replaces "the truncate's
stamp is a resize" (`RzW1`, `WinCrash`, `TailCrashW.pos`, `CrashTakeSeg`, `CrashPure`, `Abs.rzOf`) by "no
candidate announced since the sync under a frame byte is a resize's", which `cut`'s new order gives.
A re-translation of `wal.go` and `cut`'s proof redone. Medium.

**P3: keep `rzs`** (status quo). Rejected by Upamanyu's decision; listed for completeness.

## 3. The rest of the design (any of P1/P2)

**The covered bytes.** The frame's core except its `Type` field: the length word (the reader trusts it
to find the frame; a torn length word is a torn frame, so (a) covers it), the record's CRC field and
`Data` (with their protobuf tags and `Data`'s length varint: they fix where `Data` is, so a tear there is a
tear of what the CRC is checked over). Out of W1: frame bytes 8-9 (the `Type` field's tag `0x08` and its
one-byte varint: types 1-5), and the padding (as today).

**The header bytes, proved, not assumed.** A crashed byte is always one of its candidates. Under a fresh
frame every candidate other than the frame's own value is 0: the synced bytes past the written end are
zeros (`PastZ`, `Handle.lean:255`; `TailZE`, `TailMetaPw.lean:44`; the window's `WinZero`, `Abs.lean:389`;
a new tail's `ZeroPg`, `CutHdr.lean:40`), and a resize announces zeros. So bytes 8-9 are each the
intended value or 0. Wire lemma (new, pure, in `WalPbWire`'s neighbourhood): a record whose bytes other
than 8-9 are the intended ones and whose bytes 8-9 are each intended or 0 decodes to the intended record,
to one with `Type` 0, or fails to decode (tag 0: field number 0, an unmarshal error). The `Type`-0 record
reaches `ReadAll`'s default arm ("unexpected block type", `WAL__ReadAll.lean:2236`, proved), which every
read spec allows. Where the obligation lands: the W1 consumers that turn an accepted frame into "the
intended record" (`TailCrash*`, `WinCrash`, `CutCrash`, `PurgeW1`, `RzW1`), each getting the zero facts
it already holds for the bytes past the written end.

**(c) does not fall out.** (c) is the crash that leaves the intended frame while the zero end of its core
is still in the encoder's buffer (bytes under it synced zeros). Its image equals, in value, the state
between the frame's two `pwrite`s (kind 1 above), which W1 must exclude for (a); the semantics cannot tell
the two apart without the encoder's buffer. Any state-based W1 that admits (c) admits kind 1, a
collision. It stays a harmless exclusion (the image is correct, and rare: a record whose data ends in
zeros across a page boundary).

## 4. Before/after of the trusted text

Nothing changed yet. When a P is chosen: `W1`/`AsOfW`/`AsOfOne` (W1.lean), `OsFile.rzs` and
`OsFile.announce` (Impl.lean:263-270, 526-531), the header paragraph Impl.lean:167-168, and
`data_resize_stamps.go`, each with its before/after here.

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

## 5. W1-D (2026-11-29): P2 under way; START HERE for the next agent

Approved: P2 (coordinator-E, #50 13:55Z), the text "After a power loss, every frame a fresh WAL reader
accepts has its length word, CRC field and `Data` as of one moment: the last sync, or one change since it
by which each of those bytes had been changed." Landing waits for Upamanyu's English OK.

**Done (branch `w1-restate/2026-11-29`):**
- `be2f9b6043`: merge of row 3's line (`row3-dangling-i3/2026-11-29` @ `7799238623`). One conflict,
  `Spec/go_etcd_io/bbolt/CrashPremise.lean` (renamed 2026-12-05: `Spec/go_etcd_io/bbolt/CrashAssumption.lean`): row 3's text with crashSizes' premise
  (`∀ s, f.crashSizes s → s = f.size`). The merge also moves the Perennial pin to `284d1037f`.
- `a7321636b7`: etcd pin `fff4e9f06` -> `7de60dd3c` (`goose-lean-cut-flush/2026-11-29`); retranslated with
  `etc/goose.py --project etcd --src etcd=/shared/tmp/w1-c/etcd --perennial <284d1037f clone>` (no GitHub from
  the shared machine: the local checkout is at the pin, which `--check` verifies). Only `WAL.cut.impl`
  changed (the flush and its error return before `Seek`/`Truncate`), plus `go:` line numbers. `--check`
  passes over every project. `examples/**/go.{mod,sum}` moved to the pseudo-version
  `v3.0.0-20261129140128-7de60dd3c109` (hashes from proxy.golang.org, `GONOSUMDB` for the fork: the sum
  database did not have it yet; only the 7 fork modules' lines change).

**Host setup (fk-lean2, `~/eg/wt/w1-restate/2026-11-29`):** synced by `git bundle` (bundle
`1d7d144ff9..w1-restate/2026-11-29`, `git fetch <bundle> w1-restate/2026-11-29:refs/w1d/head`, `git merge
--ff-only refs/w1d/head`); the next agent does the same for its commits. Perennial `284d1037f` copied built
from fk-lean1 to `~/eg/perennial-284d1037f` (its `.git` names fk-lean1's worktree; Lean does not care);
`.lake/package-overrides.json` points at it (the old one: `~/eg/tmp/w1d-overrides-e2e.json`).
Build log: `~/eg/logs/w1d-1.log` (target `Proof.go_etcd_io.etcd.server.v3.storage.wal.Link`).
Result (at `a7321636b7`): 4165 of 4166 jobs; the one failure is `WAL__cut.lean:163` (the first `wp_apply`
after the new flush: the retranslated `cut`), as expected; every other module of the WAL cone builds on the
merged base with Perennial `284d1037f`.

**Next, in order:**
1. **`WAL__cut.lean`** (broken by the retranslation): a step 0 before `Seek`: `encoder.flush` over the tail
   writer, as `WAL.sync.wp_core` does (`WAL__sync.lean:242`, `wp_flush … (wal.fileWi f)`), which takes the
   handle to the flushed one (`o0 + out.length`, `out = []`); then steps 1-8 unchanged over that handle
   (`Truncate.wp_specWalTail` with nothing buffered, `specCut` with nothing pending). A new callee
   (`encoder.flush.specP`) goes through `etc/gen-link.py --walfs`. **Open point:** `cut`'s spec's error
   post is pure and carries a witness that the file system can fail (refuted under `walCov Sio`), but
   `flush.specP`'s error case gives only `errOkOrNil err ∗ B out pend`. Either a flush over the tail writer
   that yields such a witness (as `Truncate.wp_specWalTail`'s `¬ FsNoErrIno`; `specPNE`/`io.writerStreamPNE`
   is the no-error writer variant `WAL__syncIdleF.lean` uses), or `WAL.cut.spec`'s error post weakened
   for this case (an internal spec change; check its callers, `WAL.Save`'s cut arm).
2. The trusted texts, all in one commit with their users repaired:
   - `GooseLang/Ext/Fs/Impl.lean`: the patch `/shared/tmp/w1-d/impl-rzs-removal.patch` (drafted, not applied):
     drops the header's `rzs` sentences, the field `OsFile.rzs`, `OsChangeKind.isResize` (used only by
     `rzs` and the ghost `tok_rz`) and `announce`'s `rzs` update (below).
   - `W1.lean`: `AsOfW cs v B` without `rz`, over the covered bytes `B` (below); `AsOfOne f f'` reads
     `f.cand`/`f'.cache` only; `not_rz_window` goes (or becomes "excluded: between a split frame's two
     `pwrite`s", the stamp-0 case); the header rewritten to the approved text.
   - `examples/osfs/semantics/data_resize_stamps.go` removed, its `doc.go:63` line dropped.
3. The users of `rz`/`rzs`/`isResize`: Fs `Ghost` (`OsMeta.rz`, `touch_rz`, `announce_rz`, the countable
   instance's tuple, `MetaOk.rz`, `OsCoh.tok_rz`), `Truncate` (`rsPostK`/`rsUnMeta`'s `rz`, 137-150,
   325-337, 778-784, 1126-1148, 1321), `Write` (87-94, 541, 619, 909, 960, 1451), `CrashTakeFiles` (49, 118),
   and, beyond the brief's list, `Facts` (147, 237, 320), `ClearCut` (50), `Specs` (38, 62, 531, 898),
   `World` (719), `TreeStepLemmas` (591); WAL: `RzW1`, `WinCrash`, `TailCrashW`, `CrashTakeSeg` (335),
   `CrashPure`, `Abs.rzOf`, and also `RzStepPure`, `TailCrash`, `TailCrashPure`, `TailCrashRep`,
   `CutCrash`, `PurgeW1` (all mention `AsOfW`/`rz`).
4. The wire lemma (bytes 8-9 intended or 0 ⇒ the intended record, `Type` 0, or a decode failure) and its
   use where an accepted frame becomes the intended record (§3).

**Proposed W1 (Lean), the after text:**
```lean
/-- The bytes W1 is about in the frame core `[o, o + len)`: all but bytes 8-9 (in every frame etcd
writes, types 1-5, the record's `Type` field: its tag and one-byte varint). -/
def W1Bytes (o len b : Nat) : Prop := o ≤ b ∧ b < o + len ∧ b ≠ o + 8 ∧ b ≠ o + 9

/-- The values `v` of the bytes `B` are those of the candidates `cs` **as of one moment**: the last
sync (each its candidate stamped 0), or one change `n > 0` since it by which each had been changed
(the candidate `valAt (cs b) n` reads is stamped in `(0, n]`). -/
def AsOfW (cs : Nat → Cands) (v : Nat → w8) (B : Nat → Prop) : Prop :=
  (∀ b, B b → v b = valAt (cs b) 0) ∨
  ∃ n, 0 < n ∧ ∀ b, B b → ∃ p, latestAt (cs b) n = some p ∧ v b = p.1 ∧ 0 < p.2

def AsOfOne (f f' : OsFile) (o len : Nat) : Prop := AsOfW f.cand f'.cache (W1Bytes o len)
```
`W1` itself unchanged (it applies `AsOfOne` to each accepted frame's core).
**Before:** `AsOfW cs rz v o len` with the conjunct `p.2 ∉ rz` (`rz = f.rzs`) over all of `[o, o + len)`
(saved: `/shared/tmp/w1-d/before/W1.lean`, `/shared/tmp/w1-d/before/Impl.lean`).

**`OsFile.announce`, before:** `{ f with cand := …, rzs := if c.kind.isResize then n :: f.rzs else f.rzs }`;
**after:** `{ f with cand := … }`. **The pin, before:** `fff4e9f06`; **after:** `7de60dd3c` (diff: `cut` calls
`w.encoder.flush()` before `Seek(0, Current)`; `cut_flush_test.go` added).

**W1 step 1 (W1-M, 2026-11-29): W1 without the resize stamps.** `W1.lean`'s trusted text, before/after
(the header rewritten to the approved English, with a note that until step 2 the core still includes the
`Type` field, bytes 8-9; `AsOfW.not_rz_window` deleted; `of_last`/`split_zero` without their `∉ rz` premises).
Before (saved: `/shared/tmp/w1-m/before/W1.lean`):
```lean
def AsOfW (cs : Nat → Cands) (rz : List Nat) (v : Nat → w8) (o len : Nat) : Prop :=
  (∀ b, o ≤ b → b < o + len → v b = valAt (cs b) 0) ∨
  ∃ n, 0 < n ∧ ∀ b, o ≤ b → b < o + len →
    ∃ p, latestAt (cs b) n = some p ∧ v b = p.1 ∧ 0 < p.2 ∧ p.2 ∉ rz

def AsOfOne (f f' : OsFile) (o len : Nat) : Prop := AsOfW f.cand f.rzs f'.cache o len
```
After:
```lean
def AsOfW (cs : Nat → Cands) (v : Nat → w8) (o len : Nat) : Prop :=
  (∀ b, o ≤ b → b < o + len → v b = valAt (cs b) 0) ∨
  ∃ n, 0 < n ∧ ∀ b, o ≤ b → b < o + len →
    ∃ p, latestAt (cs b) n = some p ∧ v b = p.1 ∧ 0 < p.2

def AsOfOne (f f' : OsFile) (o len : Nat) : Prop := AsOfW f.cand f'.cache o len
```
`W1` itself is unchanged in text (`∀ … p ∈ acceptsFiles C fs 0#32, … AsOfOne f f' p.2 (frameCore …)`); it
no longer reads `OsFile.rzs`. W1 is weaker (it allows more crashes: a frame as of a resize). The one top-level
statement whose closure holds W1 is the WAL tester's (`WalTester/Spec/.../etcd/wal/TopLevelRobustness.lean`,
through `tQ := W1 walCodec`, `TopLevelDefs.lean:44`); its text is unchanged and it now reads with the weaker W1
(so it says more). etcd's server statements do not take W1 yet (`CrashInterim.lean:126`).
Users repaired: `AsOfOneG`/`W1G` lose `rz`/`rzOf`; `segRzOf` (+ `_mem`, `_prefix`, `_of_mem`), `W1G.mono_rz`,
`W1G.weak_rz` deleted; `w1G_of_W1` loses `rzOf` and its `f.rzs` premise; `TailShape` loses its (unused) `rz`;
`crashOkA_same` loses `hrz`. The one use of the excluded resize stamp, `TailCrashRep` (`Repair`'s truncate at
`wr`): a frame at `wr` as of a change has every core byte a resize's zero (`WinShape`, nothing written past
the stream), so its length word is zero and `decStep_zeroWord` rejects it. `crashGood_exists`' `hfiles` still
carries `∀ s ∈ g.om.rz, s ∈ f.rzs`, now unused: it goes with `OsFile.rzs` (step 3).
`examples/osfs/semantics/data_resize_stamps.go`'s comment ("the client premise that reads it: W1") is stale until
that step removes the example.

**W1 step 3 (W1-R, 2026-11-29): `OsFile.rzs` and `OsChangeKind.isResize` out of the semantics** (Upamanyu's
decision, #50 05:59Z). Trusted text, `GooseLang/Ext/Fs/Impl.lean` (W1-D's patch, applied as drafted):
- `OsFile`, **before:** `… crashSizes : Nat → Prop` then `rzs : List Nat := []` with its docstring
  ("**Bookkeeping only** … No step reads it …"); **after:** the field and docstring gone (`crashSizes` last).
- `OsChangeKind.isResize` (`write ↦ false`, `truncate`/`falloc ↦ true`): **deleted** (its users were `announce`'s
  update and the ghost `OsCoh.tok_rz`).
- `OsFile.announce`, **before:** `{ f with cand := fun b => if inRange c.lo c.hi b then f.cand b ++ [(c.val b, n)]
  else f.cand b, rzs := if c.kind.isResize then n :: f.rzs else f.rzs }`, docstring ending "a resize's stamp is
  recorded (`OsFile.rzs`, bookkeeping only)"; **after:** `{ f with cand := … }` (same `cand`), docstring ending
  "stamped `n`.".
- The header paragraph: the two sentences "A file also records the stamps of its resizes (`OsFile.rzs`), which no
  step reads: … (**pending the user's review**)." deleted.
- `examples/osfs/semantics/data_resize_stamps.go` deleted, its `doc.go` index line dropped (`go vet` clean).
No step, crash rule or stuck case read the field, so no behaviour changes. **Form decided (W1-R):** the trusted
field went by cutting the two ghost facts tied to it, `MetaOk.rz` (`∀ s ∈ m.rz, s ∈ f.rzs`) and `OsCoh.tok_rz`
(a resize in flight's stamp is in `f.rzs`), and every proof of them (Fs `Ghost`, `Write` (`metaOk_announce` loses
`hrz`), `Truncate` (`metaOk_rsUnMeta` loses `hn`), `Facts`, `Specs`, `ClearCut`, `World`, `TreeStepLemmas`,
`CrashTakeFiles` (`FileCrashAt`'s conjunct); WAL `CrashTakeSeg` (`SegCrashAt`'s conjunct,
`crashRestAt_take_tok`'s `isResize` fact), `CrashPure` (`crashGood_exists`/its caller's unused `hfiles`
conjunct), `Inv` (a docstring)). No fact was ever derived from `s ∈ f.rzs` (nothing read the field), so nothing
else changed. The ghost `OsMeta.rz` **stays**, now tied to no field of the file: the client's own record of the
stamps whose candidates a resize's post told it (`rsPostK true`), used by the WAL's `NoRzW`/`TcFrom`/`withTc`/
`WinShape`. Removing it too (§6's steps (1)-(3), §9's restatement of `NoRzW` over the invariant's `wr`) is an
internal cleanup, no longer needed for the trusted text: not done here.

## 6. W1-E (2026-11-29): `cut`'s proof done; START HERE for the next agent

**Done:** `5c6bd62003`: `WAL.cut.wp_proof` for the fork's flush-before-truncate. Step 0 is
`encoder.flush.specPNE` over the new `wal.tailWriterWE` (`TailWriterWNE.lean`): the tail writer whose
failed write leaves `tailWBE o0 … := tailWB … ∗ ⌜¬ FsNoErrIno ∨ maxBytes < o0 + |out ++ xs|⌝`
(proved by cases: under `FsNoErrIno` and the bound, `wal.tailWriterWNE` at that `IoSet`, whose `B` is
`False`; otherwise `wal.tailWriterW` plus the pure fact). So the flush's error arm is refuted under
`walCov Sio` exactly like the truncate's (`hrefIno`, and the spec's `h.o0 + |out| + |pend| ≤ maxBytes`):
**`cut.spec` is unchanged, no ledger entry, no caller touched** (etcd-grove-03's first option worked).
Steps 1-2 run over the flushed handle `{ h with out := h.out ++ h.pend, pend := [], sz := h.o0 + |out ++ pend| }`
(`hsplit'`: its `Split`). Link regenerated on fk-lean2 (`etc/gen-link.py --walfs`, run there: the local
worktree has no `.lake`; one line, `wp_flushPNE`). Build: `…storage.wal.Link` green, 4166 jobs,
`~/eg/logs/w1e-1.log`. No axiom or `sorry` added.

**Next: the trusted texts and the `rz` users.** The users are many more than §5 lists (the Truncate supply's
ghost knowledge `TcFrom`/`withTc`/`rsPostK` carries the resize stamps too). Every file mentioning
`rz`/`rzs`/`isResize`/`tok_rz`/`rzOf`/`TcFrom`/`withTc` (some hits are local names, e.g. `RblMat`):
- Fs: `Impl` (the patch), `Ghost` (`OsMeta.rz`, `touch_rz`, `announce_rz`, the countable tuple, `MetaOk.rz`,
  `OsCoh.tok_rz`), `Truncate` (`rsPostK`'s `n :: m.rz`, 778, 1126, 1321), `Write`, `Facts`, `Specs`, `ClearCut`,
  `CrashTakeFiles`, `World`, `TreeStepLemmas` (mostly the `MetaOk` anonymous tuples' `h.rz` and the `tok_rz` cases).
- os/fileutil/syscall: `Spec/os/File__TruncateAu.lean` (`∃ tc rz, … TcFrom … ∗ (….withTc tc rz)`: an internal,
  proved spec), `Proof/os/{File__TruncateAu,ResizeAu,TcKnows,PcKeep,Base}`, `Proof/syscall/FallocateAu`,
  `fileutil/{DefsAu,ZeroToEndAu,preallocExtendTruncAu}`. `TcFrom`'s `q.1 = 0 ∧ (q.2 = 0 ∨ q.2 ∈ rz)` becomes `q.1 = 0`.
- WAL: `W1`, `Abs` (`rzOf`, 46 hits), `CrashTakeSeg`, `CrashPure`, `CutCrash`, `GrowSup`, `TruncSup`, `Handle`, `Inv`,
  `PurgeW1`, `RepairTruncate`, `RzGrow`, `RzRep`, `RzStepPure`, `RzW1`, `SaveAbs`, `TailCrash{,Pure,Rep,W}`,
  `TailFinW`, `TailStepW`, `TailWriter{,W,WNE}`, `TruncWalTail`, `WinCrash{,W}`.

**Recommended order, each commit building** (removing `OsFile.rzs` first breaks everything at once; removing
top-down keeps each step checkable): (1) `W1.lean`: drop `rz` from `AsOfW` (still over `[o, o + len)`), its
header to the approved text, `not_rz_window` deleted; repair the WAL consumers (they prove less: the `∉ rz`
conjuncts and the `rzOf`/`∀ s ∈ g.om.rz, s ∈ f.rzs` facts go). (2) os/fileutil: `TcFrom`/`withTc` without `rz`.
(3) Fs `Ghost`/`Truncate`/… without `OsMeta.rz`, `MetaOk.rz`, `tok_rz`. (4) the `Impl.lean` patch,
`data_resize_stamps.go` and its `doc.go:63` line. (5) `W1Bytes` (bytes 8-9 out) with the wire lemma, §3.
**Watch (hard stop if it bites):** with `rz` gone, W1 allows a frame as of its first `pwrite` whose rest reads
a *positive-stamped zero* (a resize's or `fallocate`'s, not yet synced). §3 argues such bytes are always synced
(stamp 0) under fresh frames now that `cut` truncates only at a frame's end; the consumers in (1) are where
this is checked (`TailCrash*`/`WinCrash`/`RzW1`/`RepairTruncate`). If one needs to tell a resize's zero from a
write's, stop.

Host: fk-lean2's worktree is at `5c6bd62003` (bundle-synced).

## 7. W1-F (2026-11-29): the risk check stops at step 1; START HERE for the next agent

**Nothing changed in Lean** (hard stop before any workaround). Reading the `rz` consumers before editing
`W1.lean` found that two of them cannot be repaired by putting "synced" in place of `rz` **under the
current invariants**, although the fork's Go code never produces the state they would have to exclude.

**The two proofs that use `p.2 ∉ rz` to exclude something:**
- `TailShape.pos` (`TailCrashW.lean:46`, used by `TailShape.asOf`): every positive-stamped candidate from
  `so` on that is not a resize's equals the intended byte `X b`. Without `rz`, a positive resize zero must
  equal `X b`, which holds only past the stream (`X b = 0`).
- `AsOfW.drop_rz` (`RzW1.lean:83`, used by `WinCrash`/`WinCrashW` through `W1G.drop_rz`): W1 over the
  window's candidates (a resize's zero `(0, n)` appended) gives W1 over the exact tail's. Without `rz`, a
  frame as of a moment `k ≥ n` reads that zero, and over the old candidates the same bytes are as of no
  moment (the old candidate is stamped 0, or differs). False as a pure lemma.

**What the invariants admit (the exact ghost case).** `WinShape` (`Abs.lean:273`) lets a byte from `wr` on
hold a known resize's zero `(0, s)`, `s ∈ rz`, at any `b`, and `WinShape.snoc` keeps it when the stream
grows over `b`; `PastZ` (`Handle.lean:255`) lets the candidates past `hi` be resize zeros, and the writer
past the size grows the stream over them (`TailStepW.lean:335`, `hPZ.winShape`). So the invariant allows a
tail whose stream byte `S[b] ≠ 0` lies over an unsynced resize zero; a crash image as of a moment between
the resize and the write reads `0` at `b` and the intended bytes before it, a torn frame that
W1-without-`rz` admits (only the CRC rejects it) and that the old W1 excluded through `rz`.

**No Go history in the fork** (`7de60dd3c`): every resize is followed by a sync of that file before any
write to it: `cut` flushes, truncates at the stream's end, then `w.sync()` (its flush writes nothing, the
buffer is empty); `ZeroToEnd` (truncate at the found frames' end, `fallocate` back) then F-Z's
`Fdatasync`; `Repair` truncates at `wr` then fsyncs; the pipeline's `N.tmp` is written over unsynced
`fallocate` zeros but synced before it is renamed `.wal` (W1 reads only `.wal` names). In the upstream
code the case was real: `cut`'s flush after its truncate wrote a frame's rest over the truncate's zeros
(the window `TailStepW`'s "writes in a resize window" still models).

**So §3's claim holds for the code, but the proof must be taught it** (an invariant change, not the
resize/write distinction): (i) the tail the writer writes to carries "past `hi`, only `(0, 0)`" (a
`PastZ` without the resize disjunct), established by the sync after each resize; (ii) `WinShape`'s resize
case only past the stream (`S.length ≤ b`), with `snoc` getting the new bytes' shape from (i); (iii)
`WinCrash`/`WinCrashW` decode the window directly (`crashTo_tailW` with `tailShape_win`, `pos` from (ii)
and `X b = 0` past the stream: to check) instead of `drop_rz` to the exact layout; (iv) the window-write
lemmas for `cut`'s old flush-after-truncate go. Then step 1 proper (W1 without `rz`) as §6 says.

## 8. W1-G (2026-11-29): the repair's crux is `snoc`; START HERE for the next agent

**Nothing changed in Lean** (context budget: the repair spans the handle, the invariant and the commit;
this session mapped it and stops before an edit that would leave the branch unbuildable). Head unchanged
in Lean: `b3148cbcc7`. Host (fk-lean2) not touched.

**Checked, holds:**
- (iii)'s `X b = 0` past the stream: `tailShape_win` builds `TailShape` with `X = fun b => S.getD b 0`
  (`TailCrashW.lean:135`), `0` for `b ≥ S.length` by `getD`. So with (ii), a resize case gives
  `q.1 = 0 = X b` and `TailShape.pos` loses its `q.2 ∉ rz` premise.
- (i) suffices for the writer past the size (`TailStepW.lean:335`, `hPZ.winShape`): with `PastZ`
  strict (`∀ q ∈ c, q = (0, 0)` past `hi`) every candidate it grows over is `(old.getD b 0, 0)`
  (`old.length ≤ hi`), WinShape's first case; no resize case.
- No Go history contradicts (i)/(ii) (W1-F's reading of `7de60dd3c`, not re-read here; in the proof, `cut` holds the
  handle from its truncate to its `w.sync()`, and only the handle's owner commits).

**The crux (not in §7): (ii)'s `WinShape.snoc` cannot get its premise from (i).** `cut` truncates a
preallocated segment at `wr` far below its size, so the truncate's zeros (stamped `n ∈ rz`) lie in
`[wr, pageEnd wr)`, *below* the window's `hi` (= the old size, `rsPost true m tg tg`): (i), which speaks
of `b ≥ hi`, says nothing of them. With (ii), `WinCands.snoc` (`Abs.lean:304`, used by `walAbsD_snoc`,
`SaveAbs.lean:202`, the commit) must show no resize-zero candidate in `[S.length, S.length + |X|)`, i.e.
that no truncate window is open at a commit. True in the Go (only the handle's owner commits, and `cut`
syncs before it returns), but the commit (`walInvBody_append`, `Append.lean:114`, its one caller
`walTail_append`, `Append.lean:186`) sees only the invariant, the tail key and `tailVar` (`TailG = (H, md,
cuts, wr, ino, Option SegFl)`: no layout `om`), and the invariant has no toggle for "a truncate window is
open" (`walCutFrag` turns `some` only at the rename, step 6 of `cut`, after the sync; `ZerosOk`/`TailZ0`
are lifetime facts).

**Two carriers; pick one (an internal change either way, no trusted text):**
- **A (recommended): the commit takes the handle's knowledge.** `TailMetaW m bs` gains `NoRzW m bs`:
  no candidate of `bs` or of `m.pc` past `|bs|` is a positive-stamped zero beyond the stream... stated
  without `rz` so that step 3 does not touch it again: "every positive-stamped candidate lies below
  `m.size`, and below `m.size` comes from a write" is the stamp-agnostic form; with `rz` still present the
  quick form is `∀ q, q.2 ∉ m.rz` over all of `m`'s candidates (`0 ∉ rz` and fresh write stamps: check that
  `MetaOk.rz`/the write's post give these). `walTail_append`/`walInvBody_append` take the handle's
  `osMeta i m` (and bytes) fragment, agree it with the layout's last segment (`g.om = m`, `g.bs = bs`:
  find the agreement lemma the write supplies use), and pass `walAbsD_snoc` the pure premise.
  The truncate's post (`TruncWalTail.lean:126-150`) moves to a new `TailMetaT` (today's `TailMetaW`
  with the old `PastZ` and no `NoRzW`), which only `WAL.sync.specCut`'s pre takes (its fdatasync gives
  `TailMeta`, via `.synced`). Callers of the commit: `encoder`/`saveEntry`/`saveState` paths that call
  `walTail_append` (grep).
- **B: a ghost flag.** A "resize window open" bit in the invariant's per-tail state, set by the truncate's
  supply (`walTail_truncSup`), cleared by the window's fdatasync, required off by the commit; WinShape's
  resize case only when set. Cleaner statement, but `TailG` is a tuple used everywhere.

**Also to check in (ii):** at `cut`'s truncate, `wr = S.length` (the truncate's zeros must be past the
stream): after the flush `pend = []`, so it needs the handle's "stream = written ++ out ++ pend" at
`o0 + |out|`. `ZeroToEnd`'s and `Repair`'s truncates are at the found frames' end (`z0 ≤ S.length`?
the reopened tail's stream starts as `old.take z0`): check before relying on (ii) there, or keep their
windows' zeros under the old disjunct (their windows are synced before any commit too).

**Order (each commit building):** (1) `TailMetaT` + `NoRzW` and their producers/consumers (handle
side: `TruncWalTail`, `TailFdatasync*`, `WAL__sync` (`specCut`), `TailMetaPw` (writes keep `NoRzW`),
`CreateHandle`/`CloseHandle`/`CutFin`/`FdatasyncPend` (synced)); (2) `PastZ` strict in `TailMeta`/
`TailMetaW` (`PastZ.of_tcFrom` only for `TailMetaT`); (3) the commit premise (`walAbsD_snoc`,
`walInvBody_append`, `walTail_append` and callers); (4) `WinShape` (ii), its producers
(`ByteOk.winShape`, `PastZ.winShape`, the truncate's `TailWin` establishment) and `snoc` from (3);
(5) `TailShape.pos` without `∉ rz`, `WinCrash`/`WinCrashW` via `crashTo_tailW` + `tailShape_win`,
`drop_rz` and `RzW1`'s window lemmas deleted; (6) `TailStepW`'s resize-window write lemmas deleted
(what `walAbsD_announceW` needs of a truncate window goes). Then W1 step 1 (§6).

## 9. W1-H (2026-11-29): `NoRzW`'s form needs a decision; START HERE for the next agent

**Nothing changed in Lean** (a draft of step (1)'s definitions, not built: `/shared/tmp/w1-h/handle-norzw-draft.patch`,
`Handle.lean` only). Host (fk-lean2) bundle-synced to `25d79bd0e0`, nothing built.

**Finding: the decided stamp-agnostic `NoRzW` is not expressible over `(m, bs)`.** `walTailW`'s meta predicate
`tm : OsMeta → List ByteG → Prop` sees neither the write position nor the stream. What the commit needs of the
tail is "no candidate in `[|S|, |S| + |X|)` is a positive-stamped zero other than the stream's byte"; over
`(m, bs)` alone, an inductive rz-free form would be "positive-stamped candidates lie below the written end",
and writes keep it only knowing the written range carried no positive candidate: the written end again.
The forms that are expressible fail: "every positive candidate below `m.size`" (preallocation: the size is
64 MB, a resize zero below it is not excluded); "a positive candidate equals its byte's value" (an unwritten
preallocated byte with a positive zero passes, and the next write breaks it).

**What does work, with `rz` (recommended): `NoRzW m := m.rz = []`.** `OsMeta.synced` sets `rz := []`
(`Fs/Specs.lean:531`), a write keeps `rz` (`announce_rz`, `pwPostK` is `pwPost` with another `tc`), only a
resize landing with its candidates known adds a stamp (`withTc tc rz`, the truncate's post). So it is
inductive with one-line proofs, it voids `WinShape`'s resize case for the committed tail outright (commit (2),
the strict `PastZ`, follows: its `q.2 ∈ m.rz` disjunct is void), and `walAbsD_snoc` needs only `g.om.rz = []`
of the last segment. It goes when `rz` goes (§6 step 3), where the invariant's resize case must be
restated anyway (that restatement then needs the write position in the invariant, not in `tm`: the
invariant's `wr`). Alternative: generalize `tm` to take the write position (every `walTailW`/`walHandleIn`
user, ~45 files), only worth it if `NoRzW` must survive step 3.

**`TailMeta` needs it too**: `HandleLaws.lean:106` (`walHandleIn_mono … hm.win`) turns every exact handle into
a `TailMetaW` one, so `TailMeta` gains the conjunct (or `TailMeta.win` a premise its users discharge). Its
producers (each `rz = []`, to check in Lean): `CreateHandle` (a fresh `OsMeta`, `rz` defaulted), `CloseHandle`,
`CutFin`, `FdatasyncPend`, `TailFdatasync` (synced), `ReadAllReg`/`WAL__ReadAll` (the tail after `ZeroToEnd`'s
fdatasync), `TailWriter`/`SaveHandle`/`HandleAppend` (writes), `bbolt/Commit/TailPub`.

**The draft** (in the patch): `NoRzW`, `NoRzW.synced`; `TailMetaW` = the old body `∧ NoRzW m` (7th conjunct,
so `⟨…, hpz⟩` patterns bind `PastZ ∧ NoRzW`: use `hpz.1`); `TailMetaT` = the old `TailMetaW`;
`TailMeta.win` takes `NoRzW`; `TailMetaW.winT`, `.noRz`, `TailMetaT.pastZ`. Then, as §8: `TruncWalTail`'s post
and `WAL.sync.specCut`'s pre (`Spec/…/WAL__cutTail.lean:55-69`, its proof `WAL__sync.lean:468`, which goes
through `sync.spec` today: give it its own route, `TailMetaW.synced` needs only `TailMetaT`'s conjuncts) to
`TailMetaT`; `cut`'s own pre stays `TailMetaW` (`Save` cuts in a write window).

## 10. W1-I (2026-11-29): §9's steps (1)+(2) done; START HERE for the next agent

**Done (one commit: (1) alone does not build, the truncate's post loses `NoRzW`).** Decided by etcd-grove-03:
`NoRzW m := m.rz = []` (`Handle.lean`; goes with `rz`, §6 step 3). Internal only, no trusted text, no axiom/sorry.
- `TailMeta` and `TailMetaW` gain `NoRzW` as 7th conjunct (`⟨…, hpz⟩` patterns now bind `PastZ ∧ NoRzW`);
  `TailMetaT` = the old `TailMetaW`; lemmas `NoRzW.synced`/`.pwPost`/`.pwK`, `TailMeta.noRz`, `TailMetaW.noRz`/`.winT`,
  `TailMetaT.pastZ`/`.synced`/`.syncedS`; `TailMetaL` (between a `WriteAt`'s attempts) gains `NoRzW` too.
- Producers all have `rz = []` (no stop): synced ones (`CreateHandle`, `CloseHandle`, `CutFin`, `FdatasyncPend`,
  `TailFdatasync`) by `NoRzW.synced`; writes (`TailWriter`, `TailMetaPw`) by `.pwPost`/`.pwK`. The ReadAll tail,
  `SaveHandle`/`HandleAppend` and bbolt's `TailPub` needed nothing (generic in `tm`, or through `.synced`).
- `os.File.Truncate.specWalTail`'s post is `TailMetaT` (pre stays `TailMetaW`); `WAL.sync.specCut`'s pre is
  `TailMetaT` plus a new premise `h.pend = []` (`cut` passes `rfl`: it flushes before truncating). Its own route,
  new file `WAL__syncCut.lean`: `wp_coreCut`/`wp_coreCutNE` (copies of `wp_core`/`wp_coreNE` whose flush is
  `encoder.flush.specPNE` over `walTailWT_writer`, a writer that takes no byte), `wp_proofCut` from the callees
  (Link regenerated: `LAKE_OPTS=--packages=.lake/package-overrides.json etc/gen-link.py --walfs`; without
  `LAKE_OPTS` the generator silently drops Perennial's results).
- The window fdatasync lemmas (`wp_tailFsync`, `syscall/fileutil.Fdatasync.wp_tail{W,NE,WNE}`) take `TailMetaT`;
  `wp_core`/`wp_coreNE` weaken their tail to it (`walTailW_mono … hm.winT`) before the fdatasync.

**Next:** §8's steps (2)-(6) (strict `PastZ`; `WinShape`'s resize case past the stream, `snoc` from `g.om.rz = []`
via the handle at the commit, `HandleAppend`/`WAL__SaveSnapshot`'s `walTail_append`; `WinCrash`/`WinCrashW`; delete
the old-order lemmas), then W1 step 1. Build `…storage.wal.Link` and the WAL tester's leaves at the end.

## 11. W1-J (2026-11-29): the commit's `rz = []` threaded; START HERE for the next agent

**UNCOMMITTED, does not build yet** (session hit its context stop; the Lean edits are left in the worktree
`/shared/etcd-grove-w1b`, and synced to fk-lean2's worktree, both uncommitted; `git diff` shows them, 8 files).
Build `~/eg/logs/w1j-1.log` (targets `WAL__Save`, `WAL__SaveSnapshot`): `Handle`, `Abs`, `SaveAbs` compile; the
first failure is `AppendPure.lean:104`: `List.getLast?_append_of_ne_nil` does not exist (in `walsOk_append`'s
`hrzF`: `(pg ++ segs).getLast? = segs.getLast?` for `segs ≠ []`; use `List.getLast?_append` and
`List.getLast?_eq_some_getLast`/`Option.or`, or prove it by `cases segs.getLast?`). `Append`, `HandleAppend`,
`WAL__Save`, `WAL__SaveSnapshot` are not yet checked past it (watch: `mem_segsAll` (CrashPure) and
`parked_osMeta_agree` (Parked) may not be imported by `Append.lean`). Internal only: no trusted text, no
axiom/sorry/opaque. What the edits do:
- §10 step (1), strict `PastZ` on the written tail: `PastZ.strict` (with `NoRzW`, only `(0, 0)` past `hi`) and
  `TailMetaW.pastZ0` (`Handle.lean`). No new conjunct: `PastZ ∧ NoRzW` already is the strict form.
- §10 step (2), the commit half: the commit learns `g0.om.rz = []` of the layout's tail from the handle.
  `segResF_meta`/`segsResF_meta` (`Append.lean`: an idle segment's invariant half agrees with a held
  `osMeta`); `walInvBody_append`/`walTail_append` take the handle's `osMeta ino (½) m` (given back), `tg`'s
  inode `= ino`, its flight `= none` and `m.rz = []`; `walsOk_append` and `walAbsD_snoc` take
  `∀ g, lay.segs.getLast? = some g → g.om.rz = []` (`walsOk_append` passes it to the `unpurge` layout too);
  `WinCands.snoc` takes `g.om.rz = []` (named `_hrz`: unused until `WinShape` is restricted).
  `walHandleIn_append` takes `htm : ∀ m bs, tm m bs → NoRzW m` (`WAL__Save`: `TailMetaW.noRz`);
  `WAL__SaveSnapshot` passes `TailMeta.noRz`.
- Checked (W1-I's reading): `cut`'s own fdatasync makes no commit: `walTail_append`'s only callers are
  `walHandleIn_append` (`Save`, under `TailMetaW`) and `WAL__SaveSnapshot` (under `TailMeta`); `WAL__syncCut`
  calls none. So no commit runs under `TailMetaT`.

**Not done: `WinShape`'s resize case restricted to past the stream (`S.length ≤ b`).** `WinShape.snoc` then
needs `rz = []` (`WinCands.snoc` has it now); `WinW.snoc` needs nothing (`b < S.length`). The producers of the
resize case must then show the zeros lie past the stream: `WinCands.rz` (`RzW1.lean`, premise `S.length ≤ wr`
suffices since its bytes are `≥ wr`) through `walAbsD_rzStartH`'s four callers:
(a) `rzStart_pureK` (`TailCrashRep.lean:774`, `cut`'s truncate via `TruncSup`): has `S.length = lay.wr` only
under `ok ≠ none`; (b) `rzStart_pure`'s `TailZeros` branch (`ok = none`, and `TailCrashRep:745`'s first arm):
**no stream fact** — check what `ok = none` is (`ReadAll`'s registration? `TailZK`) and whether `S.length ≤ wr`
holds there or the restriction must be `S.getD b 0 = 0` instead (enough for `TailShape.pos`: `X b = S.getD b 0`);
(c) `RzRep.walAbsD_rzStartT` (Repair); (d) `RzGrow.rzGrow_pure` (`ZeroToEnd`'s growth back). Also
`PastZ.winShape` (`Handle.lean`; give it `NoRzW`, its one user `TailStepW.lean:335` is the writer past the
size) and `TailFinW.lean:246`. Then §10 (3)-(5) as before.

## 12. W1-K (2026-11-29): §11 committed, `WinShape` restricted; START HERE for the next agent

**Done (two commits, each builds `…storage.wal.Link` on fk-lean2: `~/eg/logs/w1k-3.log`, `w1k-6.log`).**
Internal only: no trusted text, no axiom/sorry/opaque, no top-level statement.
- `6eae0c6633`: W1-J's edits (§11) finished: `walsOk_append`'s `getLast?` of `unpurge` proved by cases;
  `laysResF_meta` (`Append.lean`) wraps `segsResF_meta` over `laysResF` (iframe does not unfold it).
- `271f45d3b1`: `WinShape`'s resize case is `q.1 = 0 ∧ q.2 ∈ rz ∧ S.getD b 0 = 0` (decided by etcd-grove-03:
  the weaker form, all `tailShape_win`'s `pos` needs). `WinShape.snoc` takes `b < |S| ∨ rz = []`
  (`WinCands.snoc` passes the commit's `rz = []`, `WinW.snoc` its `b < |S|`); `winShape_rz` and
  `WinCands.rz` take the stream's zero; `PastZ.winShape` and `walAbsD_announceW` take `NoRzW`
  (`TailWriterW` passes `TailMetaL`'s 7th conjunct). The creators all get `|S| ≤ wr` through
  `walAbsD_rzStartH`'s new premise `hS` (so `S.getD b 0 = 0` past `wr`), none needed the weaker form:
  (a)+(b) `cut`'s truncate: `os.File.Truncate.specWalTail` (Spec, internal) gains
  `o0 + |out| = |tailStream|` (`WAL__cut` passes `(WalHS.split_rest0 hsplit hrest).2`), so
  `walTail_truncSup`'s `hS` holds for every right and `rzStart_pureK`'s `hS` is unconditional: the
  `ok = none` (`TailZeros`) branch passes it to `rzStart_pure` (new premise); `rzStart_pureR` takes `hS0`;
  (c) Repair: `rzStart_pureRT`'s own `hS` to `walAbsD_rzStartT`; (d) ZeroToEnd's growth:
  `walTail_fallocSup`/`walTail_truncSupG` take `hS` (`ZteWalTail` has it), `rzGrow_pure` takes it.

**Not done:** the WAL tester's leaves (`WalTester/`) not rebuilt; `TailShape.pos` still carries `∉ rz`.
**Next:** §10's steps (3)-(5): `TailShape.pos` without `∉ rz`, `WinCrash`/`WinCrashW` by direct decoding
(`crashTo_tailW` + `tailShape_win`), `drop_rz` and `RzW1`'s window lemmas and `TailStepW`'s resize-window
write lemmas deleted; then W1 step 1 (§6). Build `Link` and the WAL tester's leaves at the end.

## 13. W1-L (2026-11-29): §10 (3)+(4) done; START HERE for the next agent

**Done (two commits; each builds `…storage.wal.Link` on fk-lean2, 4167 jobs: `~/eg/logs/w1l-1.log`, `w1l-2.log`).**
Internal only: no trusted text, no axiom/sorry/opaque, no top-level statement.
- `3615c4e51b`: `TailShape.pos` without `q.2 ∉ rz` (`tailShape_win`: the resize case is `q.1 = 0 = S.getD b 0`).
- `e0b92717fa`: the resize first steps' crash steps decode over the new layout's own candidates.
  `rzStart_pure` (TruncSupPure) via `tailCrashStep_rzStart` = `tailCrashStep_any` with the new
  `WalAbsD` (`walAbsD_full_tail`, as `rzStart_pureR`); `rzGrow_pure` via the new `tailCrashStep_rzGrow`
  (F-Z: `tailCrashStep_any`; `RepOld`: `crashOkA_tailRep` with `repOld_rzGrow`), and takes `C.Ok`,
  `TailZeros ∨ RepOld`, `TailBound` (GrowSup passes `walCodec_ok`, its `TailZK`, its `TailBound`).
  Deleted: `AsOfW.drop_rz`, `W1G.drop_rz`, `latestAt_append_lt`, `valAt_append_pos`, `crashOkA_win`,
  `crashOkA_rz`, `crashOkA_rzStart`, `crashOkA_rzGrow`, `fileCrashedR_rzMeta_win`/`_grow`. Landings keep
  `crashOkA_same`, whose W1 step is `W1G.prefix` (same candidates, shorter bytes). Moved: `tailCrashStep_any`
  (TailWriterW to RzWals, which now imports TailCrashW), `rzSeg_zf` (TruncSupPend to RzWals),
  `repOld_rzGrow` (GrowSup to RzGrow, which now imports TailCrashRep).
- **`TailStepW`'s "resize-window write lemmas": none to delete.** `walAbsD_announceW` is one lemma for
  every window write (after a write past the size too); its truncate-window case is already void
  (`NoRzW`, W1-K). No separate lemma models `cut`'s old flush-after-truncate.

**Not done:** (c) W1 step 1 and (d) the WAL tester's leaves (session at its context stop).
**Next:** (c) per §5/§6: `AsOfW cs v o len` without `rz` (drop `∧ p.2 ∉ rz`; `AsOfOne f f' o len :=
AsOfW f.cand f'.cache o len`; `AsOfOneG`, `W1G` drop `rzOf`), `AsOfW.not_rz_window` deleted, `of_last`/
`split_zero` lose their `∉ rz` premises, the header rewritten to the approved English; repair users
(`grep -rn "AsOfW\|AsOfOneG\|W1G\|segRzOf\|mono_rz" Proof WalTester`). Record before/after in §5.
Then (d): `etc/importers.py --leaves` on the changed files (WalTester/ ones) and build them with `Link`.
Host: fk-lean2's worktree has both commits' files (rsync); bundle-sync its HEAD to `e0b92717fa` first
(as at the start of W1-L: `git fetch <bundle>`, `git reset refs/…`, the working tree already matches).

## 14. W1-M (2026-11-29): W1 step 1 edited, NOT committed; START HERE for the next agent

**State:** W1 step 1 (§5, "W1 step 1 (W1-M)": the before/after Lean text, the users repaired, the one top-level
statement reaching W1) is edited but uncommitted (the session hit its context stop): 18 files under
`Proof/.../storage/wal/` plus this note, in `/shared/etcd-grove-w1b` (uncommitted) and rsynced to fk-lean2's
worktree (also uncommitted, HEAD `5852a4a5cc`). No new axiom/sorry/opaque; the only trusted text changed is
`W1.lean` (the approved restatement).
**Build** (`~/eg/logs/w1m-1.log`: `…storage.wal.Link` + the two WalTester leaves): one failure,
`CutCrash.lean:326`: `w1G_durable C _ _ _ _ (fun i bs hb => …)` passes one `_` too many (its `rzOf` argument is
gone): make it `w1G_durable C _ _ _ (fun i bs hb => …)`. Every other module compiled up to there; the modules
above `CutCrash` were not reached.
**Next:** (1) that fix, rebuild the same three targets, commit; (2) the other 59 leaves of
`etc/importers.py --leaves --git 5852a4a5cc` (`/shared/tmp/w1-m/leaves.txt`; they import W1 only through the WAL
cone); (3) step 2: `W1Bytes` + the wire lemma (§5 "Next" 4); (4) step 3: `OsFile.rzs`/`isResize` out of Impl.lean
with their users (§5 "Next" 2-3, incl. `crashGood_exists`' unused `f.rzs` conjunct and `data_resize_stamps.go`).

## 15. W1-N (2026-11-29): step 2 scoped, nothing in Lean changed; START HERE for the next agent

**State:** fk-lean2's worktree is at `310b2931ba` (bundle-synced from `5852a4a5cc`; its working tree was
byte-identical to `310b2931ba`, so `git reset --hard` to the fetched head; clean). No Lean edited, no build run.
W1's text is still step 1's (with the "until W1's next step" note).

**Why step 2 is wide (found reading the proof).** The wire lemma itself is small, but the `Type`-0 case does
not stay local: a `Type`-0 record **passes `decStep`** (it is not `crcType`; its CRC check is the intended
one's: the same `Data`; an intended CRC record has empty `Data` and `crc = c`, so `crc32c c [] = c` passes
too) and the reader **goes on** past it, accepting the intended frames after it. So every statement that ends
a decoding at "the reader accepts nothing here" is false once bytes 8-9 leave W1:
- `tail_decodeV`/`tail_decode` (`TailCrashPure.lean:388/493`) and their caller chain; `tail_frame_matchV`
  (`:269`) must return "the intended frame, or it with byte 9 zero (`Type` 0)";
- `PendStop` (`Abs.lean:345`: its last conjunct) and so `CrashTo` (`Abs.lean:921`), the WAL's crash
  condition: 22 files under `storage/wal/` mention `CrashTo`, 12 `PendStop`;
- `RepairFile`/`RepairAt` (`RepairDecode.lean`): `Repair` treats a `Type`-0 record as any record and goes on;
  its truncation is then not at "the end of the frames" in the image's sense.
- `WalCodec.Ok` (`WalEncDecode.lean:54`) is abstract: the wire facts need new laws (every `encRec r` starts
  `0x08, r.typ` with `1 ≤ r.typ < 128`; `decRec` of it with byte 0 zeroed is `none`; with byte 1 zeroed is
  `some {r with typ := 0}`), proved for `walCodec` from `WalPbWire.lean`, and a premise that every record
  the WAL writes has `typ ∈ 1..5` (a `RecsFit`-style conjunct).

**It is provable (no hard stop found):** `ReadAll`'s fold stops at a `Type`-0 record with `unexpectedType`
(`WalEncFold.lean:62`, the proved arm `WAL__ReadAll.lean:2266`); the WAL tester's `restartRead` returns
`readFail` on it (after a `Repair` that keeps the `Type`-0 record, which is before any stop), and
`restart()` false is `StatusDown`, not a panic (`examples/etcd/wal/wal.go:647`). So the top-level statement
stays as is. **Proposed form** (internal; decide before editing): a stop predicate
`StopAt C last img off c := ∀ r len c', decStep C last img off c = .accept r len c' → r.typ = 0#32` replacing
"≠ .accept" in `tail_decodeV`, `PendStop`, `RepairFile`; `ReadAll`'s proof then takes the `typ = 0` branch
into `unexpectedType`; `Repair`'s L2 becomes "every stop (or truncation) is at or past the first `Type`-0
record, or at the end of the frames". Also check etcdstart (`WalAreas.lean:205`, `walBoot0`): its boot spec
reads `CrashTo`, so a weaker `CrashTo` must still give what etcdstart's read needs (a failed `ReadAll` there
is a `Fatal`, an exit).

**Next:** (1) the coordinator decides whether step 2 goes ahead at this width (est. 15-25 files of the WAL
cone) or W1 keeps bytes 8-9 (the step-1 text with its note, which the approved English then over-claims
slightly: it says "length word, CRC field and `Data`", W1 also covers `Type`); (2) if ahead: `W1Bytes` in
`W1.lean` (§5's after text), the codec laws + `walCodec_ok`'s proof, `StopAt`, then the files above bottom-up
(`TailCrashPure` → `TailCrashW`/`TailCrash`/`TailCrashRep`/`CutCrash`/`PurgeW1` → `Abs` (`PendStop`,
`CrashTo`) → `RepairDecode` → `ReadAllDecode`/`WAL__ReadAll` → `CrashStart`), building the three targets.

## 16. W1-O (2026-11-29): step 2 started, the codec laws and the wire lemma; START HERE for the next agent

**Decided (etcd-grove-03):** step 2 goes ahead at §15's width; `Type` is proved, not assumed; the internal
predicates weaken to `StopAt`. **Internal-ness checked:** `CrashTo`, `PendStop`, `RepairFile`/`RepairAt`,
`tail_decodeV`, `tail_frame_matchV` are all in `Proof/…/storage/wal/` or internal specs
(`Spec/…/wal/FdatasyncLentE.lean`, `ReadAllTailCallees.lean`: proved specs, no axiom); none is in
`W1.lean`, `Impl.lean`, a `TopLevelRobustness`/`TopLevelDefs`, or an axiom of
`etc/tcb-collections/wal-fsext.txt` (proto/fmt/codec-registration axioms only). WalTester mentions none
of them (only `walCrashTok`); etcdstart reaches `CrashTo` only through `WalFs.walBoot0`'s spec
(`WalAreas.lean:205`), not its own text. `GooseLang/Ext/Fs/TreeGhost.lean`'s `DirG.CrashTo` is unrelated.

**Done (commit after §15's `cbeb2a4087`, one commit, building: fk-lean2 `~/eg/logs/w1o-1.log`, the three targets (`…storage.wal.Link`, WalTester's
`TopLevelRobustness`/`TopLevelWitness`), "Build completed successfully (4587 jobs)"):**
- `WalEncDecode.lean`: `TypOk r` (`1 ≤ r.typ ≤ 5`: the WAL's five record types); two new laws of
  `WalCodec.Ok`: `dec_zero` (`decRec (0 :: bs) = none`: a zero tag) and `dec_typ0` (`TypOk r` → fits →
  `decRec ((encRec r).set 1 0) = some {r with typ := 0}`); `StopAt C last bs off c := ∀ r len c',
  decStep … = .accept r len c' → r.typ = 0#64` (`typ` is `w64`, not `w32` as §15 wrote) with
  `StopAt.of_ne`; `decStep_frame_dec` (a frame around record bytes `x` is accepted only as `decRec x`);
  **the wire lemma** `decStep_frame_torn_stopAt`: the encoder's frame of a `TypOk` record with byte 8 zero,
  or byte 8 intended and byte 9 zero, gives `StopAt` (any byte 9 when byte 8 is zero).
- `wal/Codec.lean`: `walCodec_ok` proves both laws from `WalPbWire` (`dec_zero` by unfolding
  `Wire.readTag`; `dec_typ0`: the zeroed encoding is `recEnc` of `{recOf r with typ := some 0}`, then
  `recDecodeRaw_enc`).

**The plan for the rest (found reading; not started):**
1. `TypOk` from the writer is **pure**: every record is `chainRecs C c ds` with `ds` built by `hdrDs`,
   `opDs`, `segsDs`, `pendDs` (`WalEncRecs.lean:51-70,219`, `WalEncSegs.lean:44`) from the literal type
   constants; prove `∀ r ∈ chainRecs C c ds, TypOk r` from `∀ td ∈ ds, 1 ≤ td.1.toNat ≤ 5` and that for
   each builder (no invariant field needed; `Abs.lean:562`'s `fit` is where `RecsFit` sits if one is).
2. `TailCrashPure.lean`: `TailAsOf` (`:164`) excludes `o + 8`, `o + 9` in both disjuncts (as `W1Bytes`);
   bytes 8-9 then come from `TailVals` (`:158`: each byte intended, or zero above the sync), so they are
   in {intended, 0}. `tail_frame_matchV` (`:269`) takes `hr : r.typ ≠ 0#64` and `∀ y ∈ R, TypOk y`, its
   conclusion unchanged: in the torn cases `decStep_frame_torn_stopAt` contradicts `hr`.
   `tail_decodeV`/`tail_decode` (`:388/493`): conclusion `≠ .accept` → `StopAt` at the same `j` (the
   first frame that stops or is torn; the prefix `recFrames C (R.take j) <+: img` stays true, since a torn
   frame is never below the sync); where the proof applies `tail_frame_matchV`, `r.typ ≠ 0` is the
   negation of the `StopAt` case being proved.
3. Then §15's order: `TailCrashW`/`TailCrash`/`TailCrashRep`/`CutCrash`/`PurgeW1` → `Abs` (`PendStop`'s
   last conjunct and so `CrashTo` to `StopAt`) → `RepairDecode` → `ReadAllDecode`/`WAL__ReadAll` (the
   `typ = 0` branch into `unexpectedType`, `WAL__ReadAll.lean:2266`) → `CrashStart`; check `walBoot0`'s
   use in etcdstart and the WalTester leaves.
4. Last, `W1.lean`: `W1Bytes o len b := o ≤ b ∧ b < o + len ∧ b ≠ o + 8 ∧ b ≠ o + 9`, `AsOfW` over
   `W1Bytes`, the header's "(Until W1's next step …)" note dropped; then record W1's before/after in §5.

## 17. W1-P (2026-11-29): `TypOk` from the writer committed; step 2's `TailCrashPure`/`PendStop` edits as a patch; START HERE for the next agent

**Committed (building: fk-lean2 `~/eg/logs/w1p-2.log`, the three targets, "Build completed successfully (4587 jobs)"):** §16 item 1, `TypOk` from the writer,
pure and proved: `WalEncRecs.lean`: `DsTyp ds` (every pair's type in 1..5), `DsTyp.append`/`.flatMap`,
`typOk_chainRecs` (`chainRecs` keeps the types), `dsTyp_hdrDs`/`dsTyp_opDs`/`dsTyp_pendDs`,
`typOk_recsOf`; `WalEncSegs.lean`: `dsTyp_cutHdrDs`, `dsTyp_segsDs`(`_flatten`), `typOk_recsOfSegs`,
`typOk_chainSegs`. A last-segment `R` gets it as `htyp := fun r hr => typOk_recsOfSegs C Mr d.metadata _ r
(by rw [allRecs_split, hR]; exact List.mem_append_right _ hr)` (as `hfit` from `habs.fit`).

**Not committed (does not build yet): `/shared/tmp/w1-p/step2-wip.patch`** (`git apply` on this commit; the
files under `storage/wal/`). Checked with lean-check: `TailCrashPure.lean` (whole file, 0 errors), `Abs.lean`.
- `TailCrashPure.lean` (§16 item 2, done): `TailAsOf` excludes `o + 8`, `o + 9` in both disjuncts;
  `TailCands.tailAsOf` weakens; new `two_le_encRec` (a `TypOk` record's encoding has ≥ 2 bytes, from
  `dec_enc`+`dec_typ0`), `take_ext`, `frame_getD_core`, `frame_set01` (`frame ((d.set 0 b8).set 1 b9) =
  ((frame d).set 8 b8).set 9 b9`), `set_getD_self`; `tail_frame_matchV` takes `hC`, `htyp : ∀ y ∈ R, TypOk y`,
  `hr : r.typ ≠ 0#64` (conclusion unchanged: bytes 8/9 from `TailVals`, a zero one contradicts `hr` by
  `decStep_frame_torn_stopAt`); `tail_decodeV`/`tail_decode` take `htyp` and conclude `StopAt` (an accepted
  `Type`-0 record at `xs.length` stops there; `hbelow`: below `jE` the intended frame is accepted, `TypOk`).
- `TailCrashW.lean`/`TailCrash.lean`: `htyp` as above, passed to `tail_decodeV`/`tail_decode`;
  `TailShape.asOf` takes the two extra binders. Their last conjunct (`hrej`, now `StopAt`) feeds `PendStop`.
- `Abs.lean`: `PendStop`'s last conjunct is `StopAt`; new `pendStop_stopAt`; `pendStop_nil` (strong
  hypothesis kept, via `StopAt.of_ne`) and `pendStop_congr` unchanged in statement.
- `TailCrashRep.lean`: `pendStop_transfer`'s `hst` is `StopAt` (`[]` case by `pendStop_stopAt`).
- Build of the three targets with the patch (except the `TailCrashRep` edit), fk-lean2 `~/eg/logs/w1p-1.log`: everything built up to `TailCrashW`/`TailCrash` included; failed only `ReadAllFiles.lean:168` (`walDecodeFiles_running`'s `hend` from `PendStop`'s `hrE`, the first consumer below) and `TailCrashRep.lean:575` (the edit not yet synced then).

**What is left, in order (found reading):** the consumers of `PendStop`'s last conjunct: `ReadAllDecode.lean`
(`noCollision_running`, `lastDec_running`, `walDecodeFiles_running`: `hend` is "≠ accept"; with `StopAt` the
decoder can accept a `Type`-0 record and go on, so `walDecodeFiles_running`'s `recs = … ++ X` no longer
holds as stated: it becomes "`… ++ X`, then possibly a `Type`-0 record and anything": the fold
(`WalEncFold.lean:62`) stops at it with `unexpectedType`, `WAL__ReadAll.lean:2266`); `RepairDecode.lean`
(`RepairFile.stop` :47, the `hendX` at :300-327); then `CrashStart`, `CutCrash`, `PurgeW1`, and the
`etcdstart` check (`WalAreas.lean:205`, `walBoot0`). This is the wide part §15 warned of; budget a whole
agent for `ReadAllDecode`+`WAL__ReadAll`.

## 18. W1-Q (2026-11-29): STOPPED, step 2 breaks `ValidSnapshotEntries`' post (and so `ReadAll`'s premise); START HERE for the next agent

**State:** nothing in Lean committed. The WIP is unchanged, `/shared/tmp/w1-q/step2-wip.patch` (byte-identical
to W1-P's `/shared/tmp/w1-p/step2-wip.patch`; `git apply` on `19da34bbee`). Its `TailCrashRep.lean` edit is now
checked: lean-check on fk-lean2, whole edited declaration, 0 errors. The worktrees are reverted to `19da34bbee`
plus this note.

**Why stopped (found reading the consumers of `walDecodeFiles_running`, before editing it).** With `StopAt`, the
reader accepts a `Type`-0 record at the end of the pending run and **goes on**; what follows in the tail is the
torn `Save`'s other intended bytes (the tail above the sync: each byte intended or zero), so the reader can
accept the torn `Save`'s **state record** after it (its CRC chain is the intended one: a `Type`-0 record has the
intended `Data`). `ReadAll` is fine (its fold stops at the `Type`-0 record, `unexpectedType`; the spec's error
arm), but `validSnapshotEntries` (S/wal.go, the loop has no `default` arm) folds every record: it takes that
state's `Commit` (never saved: `PendStop` says the state record was lost) and returns snapshots
`walValidSnaps (d.H…) d.cut` does not hold. So, false once the internal restatement reaches them:
- `vseOut_running` (`VsePure.lean:280`) and so the **post of `ValidSnapshotEntries`/`validSnapshotEntries`**
  (`Spec/…/wal/ValidSnapshotEntries.lean:61`, `validSnapshotEntries.lean:65`: success → `walSnapsAt ps
  (walValidSnaps …)`);
- downstream, etcdstart's boot picks the newest of those and calls `ReadAll` with it, whose **atomic
  precondition requires `some s = walNewestPair (walValidSnaps …)`** (`Spec/…/wal/WAL__ReadAll.lean`): that
  premise could no longer be discharged (`ReadAll` itself then fails at the `Type`-0 record, an exit at boot);
- `running_typ` (`UnsavedDefs.lean:185`, `∀ r ∈ recs, WalTypKnown r.typ`), probably `unsaved_blank`
  (`:117`) and `Unsaved`'s spec; `ReadAllSegment.lean:190`'s exact `recs.map … = … ++ pendDs M es`.

**Options for the coordinator:** (a) weaken `ValidSnapshotEntries`' success post (e.g. "`walValidSnaps`, or the
WAL's tail holds a `Type`-0 record") and `ReadAll`'s premise to match (so `ReadAll`'s error arm covers it), and
follow etcdstart's boot (`WalAreas.lean:205`, `walBoot0`) — a spec change of two internal specs and a premise
change, several more files (est. +10 beyond §15's list); (b) keep bytes 8-9 in W1 (step-1 text with its note;
English says "length word, CRC field and `Data`"; W1 then also covers `Type`), dropping the WIP; (c) a W1
middle form: bytes 8-9 exempt from W1 only for frames with nothing intended after them that the reader could
accept (doubtful: not a byte-local condition). Recommendation: (b) unless the coordinator wants the
per-byte claim badly; (a) is provable but changes two internal posts and `ReadAll`'s premise.

**The restatement prepared (not written):** `walDecodeFiles_running`'s conclusion `∃ Y, (∀ y ∈ Y.head?, y.typ =
0#64) ∧ recs = … ++ X ++ Y` (via `lastDec_running` with `X ++ Y`: `LastDec`, `walDecodeFiles_core` and
`walDecodeFiles_suffix` are generic in `X`); `noCollision_running` likewise; `walReadFiles_running`/`_end` carry
`Y` to their 9 users (`ReadAllSegment`, `ReadAllLoop` ×2 (fine: `RecDec`/`RecMd` are vacuous at `Type` 0),
`UnsavedDefs` ×2, `ReadAllPure` (fold success ⇒ `Y = []`), `ReadAllWFPure`, `VsePure`, `ReadAllLoopP`,
`WAL__ReadAll:609`).

## 19. W1-R (2026-11-29): step 3, `OsFile.rzs`/`isResize` out of the semantics; START HERE for the next agent

**State:** see §5, "W1 step 3 (W1-R)": the trusted removal is done in one change (Impl.lean per W1-D's patch,
`data_resize_stamps.go` and its `doc.go` line deleted), by cutting the two ghost facts tied to `f.rzs`
(`MetaOk.rz`, `OsCoh.tok_rz`) and their proofs (Fs: Ghost, Write, Truncate, Facts, Specs, ClearCut, World,
TreeStepLemmas, CrashTakeFiles; WAL: CrashTakeSeg, CrashPure, Inv docstring). Trusted text touched: only
Impl.lean's `rzs` field, `isResize`, `announce`'s update and the docstrings (no behaviour change). No axiom,
sorry or opaque. The whole change is `/shared/tmp/w1-r/step3.patch` (`git apply` on `1c4819c5d0`); it is
**NOT committed: it does not build yet.** Build `~/eg/logs/w1r-1.log` (WAL `Link` + WalTester
`TopLevelRobustness`/`TopLevelWitness`) fails first in `GooseLang/Ext/Fs/Ghost.lean` at 1398-1468 (anonymous
constructors `⟨…⟩` of `MetaOk`/`OsCoh` in Ghost itself that still carry the removed `rz`/`tok_rz` slots: "Invalid
`⟨...⟩` notation", "no additional binders", "No goals"); nothing above Ghost was checked (session stopped at its
context limit). This commit holds only these notes; the Lean edits are the patch, and are left applied,
uncommitted, in fk-lean2's worktree.
**Order deviation (form decided):** W1-E's §6 order removed the WAL's rz bookkeeping first; the trusted field
needed none of it, so the ghost `OsMeta.rz` (and `NoRzW`, `TcFrom`/`withTc`/`rsPostK`, `rzOf`, `TailMetaT`,
`touch_rz`/`announce_rz`) **stays**, as ghost-only client bookkeeping. Left: (1) apply the patch, fix Ghost.lean:1398-1468 and the
next constructor sites the build finds (lean-check each Fs file: `w1lc.sh`), build the three targets, commit; (2) the other Fs importers (`etc/importers.py --count` on `Ghost.lean`: 10233 modules, effectively
a full build): bbolt's Fs leaves, os/syscall/fileutil links, RaftNoAx/KvNet copies — not built; (3) optional:
remove ghost `OsMeta.rz` per §6 (1)-(3) with §9's `NoRzW` over `wr`.

## 20. W1-S (2026-11-29): step 3 committed and built; START HERE for the next agent

**Done:** `c9c5a49bc3` (W1-R's `/shared/tmp/w1-r/step3.patch`, notes excluded, plus the three anonymous
constructors that still filled `MetaOk.rz`/`OsCoh.tok_rz`: Ghost's `metaOk_ofDisk` and `osInit_wf_coh`, Specs'
sync post) and `c54adb8b29` (`Proof/os/FsyncMask.lean`: the same sync-post slot, a copy of Specs'). No proof
needed the removed facts; trusted text as W1-R's patch (Impl.lean's removals and docstrings only); no axiom,
sorry or opaque; no statement changed. `git grep` finds no `rzs`/`isResize`/`tok_rz` left anywhere.
**Built on fk-lean2** (worktree `~/eg/wt/w1-restate/2026-11-29`, detached at `c54adb8b29`, clean, synced by bundle):
`~/eg/logs/w1s-2.log` (4587 jobs: WAL `Link`, WalTester `TopLevelRobustness`/`TopLevelWitness`);
`w1s-4.log` (3931 jobs: every module of `Proof/os`, `Proof/syscall`, fileutil's proofs, `GooseLang/Ext/Fs`
incl. `TestsInit`, osfs crashlog/walfs `TopLevelRobustness`/`TopLevelWitness`; target list
`/shared/tmp/w1-s/batch3.txt`); `w1s-5.log` (5862 jobs: bboltfs `TopLevelRobustness`/`TopLevelWitness`, bbolt
`Crash.Link`, `Results`, `internal.common.Results`, `Commit.FreepagesLink`, etcdserver `BootFsLaws`, Net echo
`NetFsCrashLinked`, Fs `TreeSharedTest`; `/shared/tmp/w1-s/batch5.txt`).
**Not built** (of `etc/importers.py --leaves GooseLang/Ext/Fs/Impl.lean`, 3453 leaves,
`/shared/tmp/w1-s/leaves.txt`): the rest: the etcd examples' `InitLinked`/`TopLevel*` (putget*, lease*, auth*,
txnlin*, watch, restart, cache, ...), etcdstart, `raft.v3.TracedLinked`, Dsverify, KvRaft, KvNet, RaftNoAx,
the rest of Net, SpecPlan. Risk is low: no part copies of the edited files exist, and the only break pattern
(anonymous `MetaOk`/`OsCoh`/`OsFile` constructors) has no other match by `git grep`; a full build settles it.
**Left:** a full build (gates) before landing; step 2 stays paused for the fork change; optional §19 (3).

## 21. W1-M (2026-11-30): row 3's marker branch and lean merged, NOT built; START HERE for the next agent

**Done (phase 1, no build):** `d6af3ffed6` merges `row3-marker-impl-wip/2026-11-30` (`3b0649e484`: R3-38 marker,
`walLive`, drop records, etcd pin `fc5c79be4` on W1's `7de60dd3c`); `417af51a66` merges lean `ddbfdf8f72`
(Perennial `f5be43244`, raft pin `f3888e784`). Commit messages list every conflict. In short:
- **etcd pin**: row 3's `fc5c79be4` (W1's comment on `7de60dd3c` kept); Code/GeneratedProof = row 3's.
  examples' go.mods: that etcd, lean's raft.
- **`WAL__cut.lean`**: both sides proved the flush step independently; row 3's text (`cut_flush`, `w.drop`) with
  W1-I/K re-applied: `hpend : h.pend = []` for `specCut`'s premise, the truncate's `o0+|out| = |tailStream|` from
  `WalHS.split_rest0` (L~275, ~318, ~343). wal `Link.lean`: `wp_cut`'s callees in row 3's order.
- **`TypOk`/`DsTyp`** (W1, internal; `walCodec_ok` proves `dec_typ0` for any type < 128): six types (snapDropType
  6); `dsTyp_opDs` has the `drop` case.
- **raft** (lean: restart raises, `rcommit`/`rhs`, `HlT`; ours: lifetime law, `StorNames.t0`): both premises in
  `NewRawNode`/`RawNodeStart`/`RestartNode`/`setupNode`; `RestartNode`'s `hsCommitted_of_raft` at `σ.rhs` with
  keepfix (c)'s budget via `StorContents.rhs_term`.
- **server** (lean: `StorageHoldsHF` + `σ.b ≤ |pre++A|`; row 3 R3-34/37: `σ.b ≤` replaced by `walBaseIn`/`ViewOkB`,
  `wal.restartOk_start` deleted): row 3's structure, every server `StorageHolds` → `StorageHoldsHF` (= the form row 3
  meant); `newRaftNode` takes lean's `rhs_of_le` rewrite on `Hdrv`.
- Copies regenerated (`gen-raft-tla.py`, `copy-part.py`); `gen-init.py`, `copy-part.py`, `gen-raft-tla.py --check`,
  `tier-check.py --check`, `api-check.py` clean. No axiom, sorry, opaque or trusted text changed by a resolution;
  single-side trusted text carried in: `TrustedCode/.../idutil.lean` docstring (D4b, ours), bbolt pin `c7bf5a9`.

**Needs the build to confirm** (first suspects): `WAL__cut.lean` (the three W1 deltas); `WalEncRecs.dsTyp_opDs`;
raft `NewRawNode`, `RawNodeStart` (~L693), `RestartNode` (~L548, ~L638, ~L987), `setupNode`; server
`bootstrappedRaft__newRaftNode` (~L190-256: `Hrst`/`hRestartAlloc` against lean's `rhs` post), `InvWal`
(`ViewOkB`), `WalApi`, `StopShutdown`, `EtcdServer__run`, `InvRaftNode`, `InvWalCrash*`, `InvCrashImage`; lean
proofs that destructure the stop facts with lean's extra `σ.b ≤` component.

**Next:** (1) when the coordinator says gap1c's gates are done, seed `.lake/build` from
`/shared/etcd-grove-gap1c/.lake/build` (`cp -a`, never `-al`; `df -h /shared` ≥ 40 GB first). (2) Rerun
`etc/gen-link.py` (all modes, `LAKE_OPTS=--packages=/shared/tmp/manifest-f5be.json`) (`etc/goose.py --check --perennial /shared/perennial-f5be43244`
passed in phase 1: 77 translations up to date, go.mod pins consistent). (3) Build the WAL/W1 leaves (W1-S's target lists `/shared/tmp/w1-s/batch3.txt`,
`batch5.txt`, plus WAL `Link`, WalTester `TopLevel*`, etcdserver `Link`, raft `Link`) with
`--packages=/shared/tmp/manifest-f5be.json` via `/shared/tmp/build-slot.sh`; fix. (4) W1 step 2 (§20 plan: the
`Type` field proved, option (a)); note row 3's drop records now sit in the reader's fold.

## 22. W1-B (2026-11-30): merged W1 built in part; STOPPED on row 3's open WAL work; START HERE for the next agent

**Done:** `gen-link.py` (every mode, with LAKE_OPTS) and `gen-btree-link.py`: all Links already up to date;
`gen-init`, `copy-part`, `gen-raft-tla`, `tier-check --check` clean. Two merge breaks fixed (lean's side
written against lean's definitions, W1/row 3's definitions kept), copies regenerated:
- `5eacc353d1` `Protocol/EnterCut.lean` (`durPers_cut_gen`, lean's): W1/row 3's `durPers` ends with `campLink` of
  `S.term` and the campaign map's closure, which lean's `durPers` lacks. New pure `camp_cut_prefix` (a common
  prefix of two full logs differing at `x` is a prefix of any prefix of the second reaching `x`) with
  `DurLe`'s campaign inclusion; the closure is `S0`'s.
- `edb000030c` `newRaft.lean`: W1's `XfOk.nil (h0 := …)` (the lifetime law `t0 ≤ term`) at lean's untraced
  restart term `raisedTerm (plogLast …) hs` (`unfold raisedTerm; split <;> omega` from `Ht0`).
No statement, axiom, sorry, opaque or trusted text changed.

**Build** `/shared/tmp/w1/build2.log` (targets `/shared/tmp/w1/targets1.txt`: W1-S's batch3/batch5, WAL/etcdserver/
raft `Link`, WalTester `TopLevel*`): 5 modules failed, the two above plus three that are **row 3's open R3-38
work** (its STATUS at `3b0649e484`: "Open, in order: `validSnapshotEntriesPinned` (the drop arm …),
`RecordSnapshotDrop`, `ReadAll` (raStep/goOp's drop branch …)"; r3-38-marker-contract.md "What is left": "Re-prove
the WAL tester's reference"): `wal/ReadAllIdx.lean` (no `drop` arm, 14 errors), `wal/validSnapshotEntriesPinned.lean`,
`WalTester/…/SimFold.lean` (`gStep` has no `drop` case; `gFold_readsBack` against the new `walRead` = fold of
`walLive`). All three are byte-identical to row 3's `3b0649e484` (not merge damage); they block the WAL `Link`,
WalTester's `TopLevel*`, and so the etcdserver `Link`. Not fixed here (brief: a proof needing row 3's later
commits; row 3's `137aa29120` is not in this clone, so which of its commits fix them is unchecked).
Rebuild after the fixes: `/shared/tmp/w1/build3.log`: raft `Link`/`Linked` **built**; EnterCut and newRaft
green; 7 modules fail: the three above, and in the server `InvWalCrashPure` (no `drop` arm, row 3's text but 2
lines), `RnNewStorage` (L393: `walHistH_closeAU` now wants `walFoldChkFrom walFresh (walLive Hs)`: row 3's §F4,
open), `SnapTake` (L103) and `SnapRO` (L505): `failed to synthesize go_etcd_io.etcd.server.v3.etcdserver.Assumptions`
(both files = row 3's, SnapTake 1 line off lean's: **not diagnosed**, first suspect for merge damage; check
where `Assumptions` comes from on each side). The etcdserver and WAL `Link`s stay unbuilt behind these.

**Environment note:** the worktree had no `.lake/packages`; Lake cloned iris/batteries/Qq (git entries in
`manifest-f5be.json`) and invalidated a module. Now `.lake/packages/{iris,batteries,Qq}` are symlinks to
`/shared/etcd-grove/.lake/packages/*` and `.lake/package-overrides.json` = the manifest (as gap1c's).

**Next:** merge row 3's later branch (with its Perennial `d76fe0fd5`) once the coordinator says so, or wait for
row 3 to finish `ReadAll`/`validSnapshotEntriesPinned`/the tester; then rebuild `targets1.txt`, the build of
record and `tcb-report.py --check` on wal-fsext/wal-safe/wal-tester. W1 step 2 not started.

## 23. W1-C (2026-11-30): `SnapTake`/`SnapRO` fixed; step 2's plan on the unblocked modules; START HERE for the next agent

**`Assumptions` diagnosis (not merge damage):** row 3's `19541e2b41` (R3-38, in `3b0649e484`) ends `walHdl` with
`walRcp` (the handle's `w.drop` field), so `WalFs.walOpenWS` (`HandleShared.lean`), hence `storage.walOpen`
(`WalRecs.lean`, `[wal_sem]`), hence `isWalStorage` (`WalApi.lean`), now take `wal.Assumptions`, which a server
section gets from `etcdserver.Assumptions.import_wal_Assumption`: `isWalStorage` gained a
`[package_sem : etcdserver.Assumptions]` binder (Lean includes it because it is used). `SnapTake.lean`'s and
`SnapRO.lean`'s `section defs` (row 3's text, unchanged since lean) had only `raftAsm`, so `srvSnapDir` (L103)
and `srvSnapRO` (L505) failed at row 3's own head too (row 3 had not built the server there). **Fix:**
`variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]` in both sections (internal defs
gain an instance binder; every user already has one in scope).

**Step 2 plan (option (a), §18), split by what row 3 blocks:**
1. Pure, unblocked (`storage/wal/` below the reader): the wire lemma and codec laws are in (W1-O/P; `TypOk`
   six types since W1-M). `TailCrashPure.lean`'s additive helpers from the WIP (`two_le_encRec`, `take_ext`,
   `frame_getD_core`, `frame_set01`, `set_getD_self`; no statement changed) are a patch, NOT checked (stopped at
   the context limit): `/shared/tmp/w1/w1c-tailcrashpure-helpers.patch`; lean-check `-a` then commit.
2. The restatement proper (`TailAsOf` over `W1Bytes`, `tail_frame_matchV`/`tail_decodeV`/`tail_decode` to
   `StopAt`, `TailCrashW`/`TailCrash` `htyp`, `PendStop`'s last conjunct, `pendStop_transfer`): the WIP
   `/shared/tmp/w1-q/step2-wip.patch` still applies cleanly to this branch (`git apply --check`), but it
   cannot be committed alone: `PendStop`'s consumers break (`ReadAllFiles.lean:168` `walDecodeFiles_running`,
   then §18's nine users of `walReadFiles_running`: `ReadAllSegment`, `ReadAllLoop`, `UnsavedDefs`,
   `ReadAllPure`, `ReadAllWFPure`, `VsePure`, `ReadAllLoopP`, `WAL__ReadAll`), and those are the reader that
   row 3's open R3-38 work is rewriting (`ReadAllIdx`, `validSnapshotEntriesPinned`, the drop arm of
   `ReadAll`'s fold). Option (a)'s weakened `ValidSnapshotEntries` post and `ReadAll` premise sit in exactly
   those modules. **Blocked on row 3** (hard stop: needs row 3's later commits); do it on top of them.
3. After row 3: apply the patch, carry `Y` (§18's prepared form) through the nine users, weaken VSE's post /
   `ReadAll`'s premise (an internal spec change, decided (a) by etcd-grove-03), `RepairDecode`, `CrashStart`,
   `CutCrash`, `PurgeW1`, etcdstart's `walBoot0`; last `W1.lean`'s `W1Bytes` (trusted text: report first).

**Build** `/shared/tmp/w1/build4.log` (build `20261130-031906-231951`; targets `/shared/tmp/w1/snaptargets.txt`, the 35
users of the snapshot defs): `SnapTake`, `SnapRO` **built**; 3 failures: `InvWalCrashPure` (row 3's, no `drop`
arm, known); `ApplyAllSnapLemmas.lean:393` (same `Assumptions` pattern, a section without `package_sem` now
reaching `isWalStorage` through `srvSnapRO`: a one-line follow-up of this fix, not done: stopped by the
coordinator at the context limit); `StopShutdown.lean:712` (`istart: walCommitMono Hsw is not an emp valid`:
row 3's §F4 `walFilesC`'s `walCommitMono`, open row-3 work, first reached now that `SnapRO` builds).
**Blocked only by row 3:** WAL `Link`, WalTester `TopLevel*`, etcdserver `Link` (behind `ReadAllIdx`,
`validSnapshotEntriesPinned`, `SimFold`, `InvWalCrashPure`, `RnNewStorage`, `StopShutdown`), and step 2 (2)-(3).
**Next:** fix `ApplyAllSnapLemmas:393` (add the section variable), check and commit the helpers patch, rebuild
`snaptargets.txt`; the rest after row 3's later commits.

## 24. W1-D (2026-11-30): §23's follow-ups done; snapshot targets rebuilt

- `aab27e43f1`: `ApplyAllSnapLemmas.lean`'s `section snapDir` takes `[package_sem : etcdserver.Assumptions]`
  (the same pattern as §23's `SnapTake`/`SnapRO`: `srvSnapDir_of_RO` reaches `isWalStorage` through `srvSnapRO`).
- `364fc80ea9`: §23 step 2 (1)'s five pure helpers in `TailCrashPure.lean` (`two_le_encRec`, `take_ext`,
  `frame_getD_core`, `frame_set01`, `set_getD_self`), additive. `lean-check -a` reported 0 errors, and its warnings were already there before the patch.
- **Build** `20261130-032437-250976` (`/shared/tmp/w1/build5.log`, targets `/shared/tmp/w1/snaptargets.txt`):
  `ApplyAllSnapLemmas` **built**. 2 failures, both row 3's open work listed in §23: `InvWalCrashPure` (missing
  `drop` alternatives and knock-on rewrites, R3-38's new `walHdl` arm) and `StopShutdown.lean:712`
  (`istart: walCommitMono Hsw is not an emp valid`, §F4's `walFilesC`). No other failure. The targets above
  them (`EtcdServer__start`/`run`, `NewServer`, ...) were not reached through those two.
  `ReadAllIdx`, `validSnapshotEntriesPinned`, `SimFold`, `RnNewStorage` are not in this target set.
- **Next:** unchanged from §23. Step 2 (2)-(3) and the Links come after row 3's later commits. `step2-wip.patch` is not applied.

## 25. W1-E (2026-11-30): lean `9a65ce6dde` (row 3 landed) merged; step 2's plan against row 3's final specs

**Merge** `90c8d049a4`: 9 conflicts, all resolved to lean's side (each file now equals lean's): the `package_sem`
variable in `SnapTake`/`SnapRO`/`ApplyAllSnapLemmas` (W1-C/D's fixes duplicated lean's), `InvWalCrash`'s stop
image (row 3's `walLive Hs`, `walCommitMono Hs`), comment wording in `bootstrappedRaft__newRaftNode` and raft
`RestartNode` (copies regenerated). EnterCut/newRaft/helpers auto-merged. Every generator `--check` clean, every
Link up to date, `goose.py --check` rc 0 against Perennial `d76fe0fd5`.

**Step 2 plan (option (a), decided by etcd-grove-03; §15, §18, §23), on row 3's landed reader:**
1. Pure core (one commit when `lean-check -a` is clean): apply `/shared/tmp/w1-q/step2-wip.patch` minus the
   five helpers already in (`/shared/tmp/w1/e/*.patch`; `TailCrashPure-ctx.patch` is `TailCrashPure`'s part with
   the helpers as context; all five apply with `git apply --check`). It gives `tail_frame_matchV`/`tail_decodeV`/
   `tail_decode` the `htyp : ∀ y ∈ R, TypOk y` premise and the `StopAt` conclusion, `TailAsOf` over `W1Bytes`,
   `PendStop`'s last conjunct as `StopAt` (`Abs.lean`), `TailCrashW`/`TailCrash`'s `htyp`, `TailCrashRep`.
2. The reader: `walDecodeFiles_running` (`ReadAllDecode.lean:133`, row 3 kept its form) and
   `walDecodeFiles_running_end` (`ReadAllEnd.lean:128`, new with row 3) conclude `∃ Y, (∀ y ∈ Y.head?, y.typ =
   0#64) ∧ recs = … ++ X ++ Y` (§18's prepared form); `walReadFiles_running`/`_end` carry `Y` to their users
   (now 14 files: `FilesAt`, `FilesAtRun`, `ReadAllDecode`, `ReadAllEnd`, `ReadAllFiles`, `ReadAllLoop`,
   `ReadAllLoopP`, `ReadAllOk`, `ReadAllPure`, `ReadAllSegment`, `ReadAllWFPure`, `UnsavedDefs`, `VsePure`,
   `WAL__ReadAll`). `ReadAll`'s fold: a `Type`-0 head is `unexpectedType` (the error arm), so success ⇒ `Y = []`.
3. The internal spec change (a): `ValidSnapshotEntries`/`validSnapshotEntries`' success post (row 3's
   `walSnapsAt ps (walValidSnaps (d.H.map toM) d.cut)`) gains the alternative "the tail holds a `Type`-0
   record" and `WAL__ReadAll.spec`'s atomic premise (row 3's `some s = walNewestPair (walValidSnaps …) ∧
   walOpenPos … ≤ d.unl ∧ walCommitMono …`) is weakened to match, its error arm covering it; ledger entry in
   `notes/specs-only/ledger.md` first. Then etcdstart's `walBoot0` (`WalAreas.lean`), `RepairDecode`,
   `CrashStart`, `CutCrash`, `PurgeW1`, the WalTester reference (`SimFold`). Last: `W1.lean`'s `W1Bytes`
   (trusted text: report before/after first).

**Build** `20261130-090215-462467` (`/shared/tmp/w1/build-e2.log`; targets `/shared/tmp/w1/targets-e.txt`, W1-B's
`targets1.txt` ∪ `snaptargets.txt`, 300 modules): **all built**, incl. the WAL, etcdserver and raft `Link`s,
WalTester `TopLevelRobustness`/`TopLevelWitness`, walfs/crashlog/bboltfs `TopLevel*`. One merge break, fixed in
`81951d330a`: row 3's `WAL__RecordSnapshotDrop` called lean's `walTail_append`; W1's (W1-J) also takes the held
`osMeta` half, the inode and `noRz` (as `SaveSnapshot`'s call). No statement, axiom, sorry or trusted text changed.
**TCB collections not run:** `tcb-report.py --check` refuses unless every root of the tree is built
(`proof_roots.check_built`: 689 stale modules, Net/dsverify/... outside the W1 targets); needs a full build first.

**START HERE (next agent):** (1) a full build (`/shared/tmp/build-slot.sh etc/timed-build.py
--packages=/shared/tmp/manifest-d76f.json`), then `LAKE_OPTS=--packages=/shared/tmp/manifest-d76f.json
etc/tcb-report.py --collection etc/tcb-collections/{wal-fsext,wal-safe,wal-tester}.txt --check` (report a
difference; do not update). (2) Step 2 item 1: `git apply /shared/tmp/w1/e/{Abs,TailCrash,TailCrashRep,TailCrashW}.lean.patch
/shared/tmp/w1/e/TailCrashPure-ctx.patch` (all `--check` clean at `81951d330a`), `lean-check -a` each edited file
in import order (`Abs`, `TailCrashPure`, `TailCrashW`, `TailCrash`, `TailCrashRep`), then item 2 (`PendStop`'s
consumers break there, §23 (2): one commit with the reader).

## 26. W1-F (2026-11-30): full build and the TCB checks green; step 2 untouched; START HERE for the next agent

**Full build** `20261130-090511-463680` (`/shared/tmp/w1/build-f.log`), no targets (every root), at `266143ae1c`:
green, 32139 jobs, lake exit 0. **TCB checks** (`LAKE_OPTS=--packages=/shared/tmp/manifest-d76f.json`, logs
`/shared/tmp/w1/tcb-f-*.log`), none updated: `--check` matches `etc/tcb-baseline.txt` (355 axioms, 0 sorries,
86 opaques); `wal-fsext` (12, 0, 2), `wal-safe` (18, 0, 3), `wal-tester` (11, 0, 2) match their baselines.

**Step 2: nothing in Lean changed** (stopped at the coordinator's context limit). The five patches
(`/shared/tmp/w1/e/{Abs,TailCrash,TailCrashRep,TailCrashW}.lean.patch`, `TailCrashPure-ctx.patch`) still pass
`git apply --check` at `266143ae1c`.

**Item 2, the form worked out (not written).** `StopAt` (`WalEncDecode.lean:279`) lets the reader accept a
`Type`-0 record at the end and go on, so:
- `lastDec_running` (`ReadAllDecode.lean:107`): `hend : StopAt …` ⊢ `LastDec C c D D.length (X ++ Y) last` with
  `Y := (walDecodeFrom C true last (recFrames C (chainRecs C c D ++ X)).length (chainEnd …)).recs`; its head
  has `typ = 0` (unfold `walDecodeFrom`: `stop` gives `[]`, `accept r` gives `r :: _` with `hend`).
- `walDecodeFiles_running`: define that `Y` up front, apply `hLD`/`walDecodeFiles_core` at `X ++ Y`; conclude
  `∃ Y, (∀ y ∈ Y.head?, y.typ = 0#64) ∧ recs = … ++ X ++ Y`.
- `walDecodeFiles_running_end` (`ReadAllEnd.lean:128`): the decoder's `off`/`crc` are past `Y`, so they hold
  only when `Y = []`: conclude `∃ Y, head typ 0 ∧ recs = … ∧ (Y = [] → off = … ∧ crc = …) ∧ Reach …` (`Reach`
  is before `X`, unchanged). `walReadFiles_running`/`_end` (`ReadAllFiles.lean:64`, `ReadAllEnd.lean:222`)
  carry the same `Y`; their users (`ReadAllLoopP:291`, `WAL__ReadAll:686`, `ReadAllPure:113`, ...) get
  `Y = []` from the fold's success (a `Type`-0 head is `unexpectedType`).

**START HERE (next agent):** step 2 items 1–2 as in §25 (2), with the form above; one commit when the
affected leaves build (`etc/importers.py --leaves`). Items 3–4 as in §25 (item 4 trusted: report first).

## 27. W1-G (2026-11-30): step 2 items 1–2 in progress, NOT committed (WIP patch); STOPPED at `FilesOk`; START HERE for the next agent

**WIP patch** `/shared/tmp/w1/g-wip.patch` (`git apply` on `cb3084713f`; the worktree holds it uncommitted too).
- **Item 1 checked** (`lean-check -a`, 0 errors, in order): the five `/shared/tmp/w1/e/` patches applied as they
  are: `Abs` (`PendStop`'s last conjunct `StopAt`; `pendStop_stopAt`, `pendStop_nil` kept as a corollary),
  `TailCrashPure`, `TailCrashW`, `TailCrash`, `TailCrashRep`. Build `20261130-101358-757328` (targets: the 21
  modules mentioning the changed names): every module built but `ReadAllFiles` (and what imports it); so
  `CutLay`, `CutSynced`, `TailSyncWin`, `TailSyncLayP`, `TailSyncPendE`, `HandlePend`, `ZteWalTail`,
  `FdatasyncLentE`, `TailCrashPend` need no edit.
- **Item 2, checked so far** (`lean-check -a`, 0 errors): `ReadAllDecode` (`lastDec_running`: `hend : StopAt`,
  concludes the head of `Y := (walDecodeFrom … end).recs` has `typ = 0` ∧ `LastDec … (X ++ Y)`;
  `walDecodeFiles_running_recs` (that `Y` explicit) and `walDecodeFiles_running` (§26's `∃ Y`));
  `ReadAllFiles` (`walReadFiles_running`: `∃ es, (es ≠ [] → …) ∧ ∃ Y, head typ 0 ∧ recs = … ++ pend ++ Y`);
  `ReadAllEnd` (new `walDecodeFrom_framesEndZ`; `walDecodeFiles_running_end`: `∃ Z, head typ 0 ∧ recs = … ++ Y
  ++ Z ∧ (Z = [] → off ∧ crc) ∧ Reach`; `walReadFiles_running_end` likewise with `Y`, users destructure
  `⟨es, hes, Y, hY0, hrec, hoc, fl, hreach⟩`).
- **Not done:** the users of `walReadFiles_running`/`_end` (`ReadAllLoop` ×2, `ReadAllLoopP:291`, `ReadAllPure:113`,
  `ReadAllSegment:199`, `ReadAllWFPure:99`, `UnsavedDefs` ×2, `VsePure:486`, `WAL__ReadAll:686`), and
  `FilesAtRun`/`FilesAt` (below).

**Why stopped (finding, to decide).** `FilesOk` (`FilesAt.lean:40`, the read-mode/VSE decoder invariant; users
`validSnapshotEntriesPinned`, `VseAttempt*`, `Unsaved`, `WalRecsH`/`WalRecsCrash`, the server's `InvWalCrash`,
`RnNewStorage`, `StopShutdown`, ...) ends with "the reader accepts nothing at the end"; `FilesAtRun` proves it
from `walDecodeFiles_running`'s `hend`, which is now only `StopAt`. So `FilesOk`'s last conjunct must become
`StopAt`, and then: (1) `filesAt_ok`'s last-file end case (`FilesAt.lean:215`) is false as stated: an accepted
`Type`-0 record there has no `FilesAt` after it (VSE's loop goes on past it: §18's problem, item 3's spec
change); (2) `filesAt_fail`'s end case (`:283`) needs "no `RecFail` where the pure reader accepts a `Type`-0
record", or `rdRest … ≠ []` (a `Type`-0 frame's bytes 8-9 zero: field tag 0, which `proto.Unmarshal` refuses
while `C.decRec`'s acceptance is what `StopAt` allows; not checked). These are VSE/read-mode reader facts,
i.e. item 3's territory; item 2 alone cannot reach a commit (`VsePure:486` too, §18). **Recommendation:** do
items 2 and 3 together (ledger entry first), or weaken `FilesOk`/`FilesAt` with a `Type`-0 exit in the
same change as VSE's post; the `ReadAll` users (`ReadAllLoopP`, `WAL__ReadAll`, `ReadAllPure`) get `Y = []`
from the fold's `unexpectedType` as planned.

**START HERE (next agent):** `git diff` in the worktree = `/shared/tmp/w1/g-wip.patch`. After the coordinator's
decision on the above: `FilesAtRun`/`FilesAt`, then the ten users listed, `lean-check -a` each in import order;
commit when `etc/importers.py --leaves` of the changed files builds; then the TCB checks (§26's commands).

## 28. W1-H (2026-11-30): STOPPED at the early check: the `proto.Unmarshal` fact `filesAt_fail` needs is false in the model; START HERE for the next agent

**State:** nothing in Lean changed or committed; the worktree's uncommitted diff is still W1-G's WIP
(`/shared/tmp/w1/g-wip.patch`, `git diff --stat`: 8 files, +277/-116). No ledger entry written yet (it was to come
right before editing `ValidSnapshotEntries`/`WAL.ReadAll`).

**The check (brief: "a `Type`-0 frame that `StopAt` lets the pure reader accept cannot also fail
`proto.Unmarshal`").** In Go it holds: `Unmarshal` is deterministic and `decRec` is its result. In the model it
is FALSE: `RecFail` (`WalEncDecoder.lean:334`) is `UFail C u = ∀ r, u ≠ C.encRec r`, the weakened `Unmarshal`
spec of W3a (`Spec/google_golang_org/protobuf/proto/UnmarshalWalRecord.lean`: an error only says the bytes are no
record's encoding), so a failure is allowed on any accepted bytes that are not some `encRec r`. Two cases:
1. Under `FilesOk`'s abstract end condition (`StopAt` alone), any non-canonical bytes `recDecode` reads as a
   `Type`-0 record (fields reordered, repeated) are accepted by `rdRest` and may fail `Unmarshal`.
2. Even at the concrete torn frames (`dec_typ0`, `Codec.lean:43`): for `y` a CRC record with empty `Data`
   (`TypOk` allows `typ = 4`), `recOf y` has `data = none`, so `(encRec y).set 1 0 = recEnc ⟨some 0, some crc,
   none, []⟩` (no field 3), while every `encRec r'` with `typ = 0` has `data = some _` (`recOf`,
   `WalPbWire.lean:89`): `UFail` holds, `decRec` accepts.
So `filesAt_fail`'s end case (`FilesAt.lean:283`, conclusion `(rdRest C fs off c).recs = []`) is unprovable once
`FilesOk`'s last conjunct is `StopAt`.

**Options:**
- **(A, recommended)** weaken `filesAt_fail`'s conclusion to the `Type`-0 exit: `∀ y ∈ (rdRest C fs off c).recs.head?,
  y.typ = 0#64` (provable from `StopAt` by unfolding `walDecodeFrom`, no `Unmarshal` fact), and
  `vse_exit_streams`' "the reader read exactly the records handled" (`VseAttemptLemmas.lean:97`) to "… then
  possibly records headed by a `Type`-0 one". Its only user is VSE's exit, whose success post item 3 already
  weakens with the alternative "the tail holds a `Type`-0 record": the same alternative covers the failed-
  `Unmarshal` exit. No trust-base change; no extra spec beyond item 3's.
- (B) strengthen `proto.UnmarshalWalRecord.spec`'s error post from `UFail` to `decRec bs = none` (true of Go; a
  trust-boundary change, reverses W3a's weakening: hard stop, needs the user).
- (C) keep `filesAt_fail` as is by restricting the end frame to encodings (`∃ r, bytes = encRec r`) and proving no
  empty-`Data` CRC record is in a torn run (writer fact; `cut`'s CRC record is synced before rename): more work,
  and still a new condition in `FilesOk`.

**START HERE (next agent), after the coordinator's decision:** with (A): ledger entry (§ brief: `ValidSnapshotEntries`/
`WAL.ReadAll`, plus `filesAt_fail`'s weakening noted), then `FilesOk`'s last conjunct `StopAt`, `FilesAt`
(`filesAt_ok`'s last-file end case gets the `Type`-0 exit: an accepted record there has `typ = 0`, so the
lemma's conclusion becomes `FilesAt … ∨ r.typ = 0#64`), `FilesAtRun`, `VseAttempt*`, `VsePure:486`, the ten users
of `walReadFiles_running`/`_end` (§27), then item 3's spec change and follow-ons (§25).

## 29. W1-I (2026-11-30): STOPPED before the ledger entry: item 3's alternative has no vocabulary, and `RepairDecode` breaks under item 1; START HERE for the next agent

**State:** nothing in Lean committed. Worktree diff = `/shared/tmp/w1/i-wip.patch` (W1-G's `g-wip.patch` plus
`FilesAt.lean` for option (A), alone in `/shared/tmp/w1/i-filesat.patch`). No ledger entry written (no spec edited).

**`FilesAt.lean` (option (A), written, NOT checked):** `FilesOk`'s last conjunct `StopAt C true last …`;
`filesAt_ok` concludes `FilesAt … ∨ r.typ = 0#64` (`Or.inl` at the two record steps, `Or.inr (hend …)` at the
last file's end); `filesAt_fail` concludes `∀ y ∈ (rdRest C fs off c).recs.head?, y.typ = 0#64` (the end case by
`walDecodeFrom_unfold`). `lean-check -a` cannot reach it: its import `RepairDecode` fails (below).

**Finding 1 (a module outside §27's list breaks under item 1).** `RepairDecode.walRepairFile` (`:238`) builds
`PendStop` (`:349`, now `StopAt`) and `RepairFile.stop` (`:47`, "Repair's reader accepts nothing at the end",
`∀ … ≠ .accept`) from `hab.tailStop`, which is now only `StopAt`: errors at `:336`, `:358`. `PendStop`'s
part is mechanical (`StopAt.of_ne (decStep_zeroWord …)`), but `RepairFile.stop` is false as stated: Repair's
reader (S/repair.go) checks no type either, so it also goes on past an accepted `Type`-0 record, and its
truncation point moves. Users: `Repair.lean:280`, `RepairReg.lean:81`, `RzRep`. So `Repair`'s proof (and
possibly `Repair.spec`'s post: which bytes it keeps) is in item 2's cone, not only item 3's.

**Finding 2 (item 3 as planned is not expressible).** §25 item 3 weakens VSE's post with "the tail holds a
`Type`-0 record" and `ReadAll`'s premise "to match, its error arm covering it". But the alternative is a fact of
the files' bytes, and the specs' state `WalDur` does not hold it: the torn `Save` is not in `d.H` (`PendStop`: it
was lost at the crash), and the layout `lay` is existential inside `walInvBody` (`Inv.lean:2355`), so a pure
`T d` cannot say the reader meets a `Type`-0 record. `ReadAll`'s success post `walReadAllOk` (`WalReadAllPost:127`)
needs `some s = walNewestPair (walValidSnaps I k)`; in the clean case (`Y = []`) `ReadAll`'s proof can derive it only
from the premise, and a premise weakened to "valid, or validated by some other commit" does not give it. The VSE
and `ReadAll` calls see the same pinned files, but nothing in the specs links them. The case is real: a received
snapshot's `SaveSnap` synced, its `Save` torn (R3-33's dangling snapshot), VSE reads the torn state's commit and
returns the dangling snapshot.

**Options:** (i) a new incarnation-indexed persistent ghost fact, e.g. `walTornI dir i` ("the reader of
incarnation `i`'s files meets a `Type`-0 record", fixed while no handle writes: `walIncFact`-style), given by
VSE's post and taken by `ReadAll`'s premise (`… ∨ walTornI dir i`), its error arm proved from it: an
invariant change (`walInvBody` keeps the reader's verdict per incarnation) plus `Open`'s incarnation step;
(ii) §18 (b): keep bytes 8-9 in W1 (drop the WIP's `StopAt`); (iii) restrict the end frame (§28 (C)) so that
`StopAt` is never needed past a synced point (a writer fact; unclear for the torn `Save` itself).
Recommendation: decide between (i) and (ii) with the user's goal (the per-byte W1 claim) in view; (i) is
several more files (`Inv`, `Open`, VSE, `ReadAll`, `Repair`) beyond §25's list.

**START HERE (next agent), after the decision:** `git diff | cmp - /shared/tmp/w1/i-wip.patch`. With (i): design the
ghost first (Scope), then the ledger entry, then `RepairDecode` (both findings), `FilesAt`, §28's order. With
(ii): `git checkout` the WIP's files (W1-G's and `FilesAt`) and restore step-1's W1 text per §18 (b).

## 30. W1-J (2026-11-30): Step 2 dropped (user, 2026-11-30); W1 prepared for landing; START HERE for the next agent

**Decision (the user, 2026-11-30, via etcd-grove-03): §18 option (b).** W1's trusted premise keeps the record's
`Type` field (bytes 8-9 of every frame etcd writes) in the frame core it constrains (`frameCore`, as step 1 left
it: `8 +` the record's size, nothing exempted). Step 2 (the per-byte claim over `W1Bytes`, §5's proposed text,
and the proofs over `StopAt`) is **dropped**. Nothing of step 2 was ever committed: the uncommitted WIP in this
worktree was checked byte-identical to `/shared/tmp/w1/i-wip.patch` and discarded (`git checkout -- .`). W1's
statement is step 1's, unchanged; only `W1.lean`'s header comment changes, to record the decision (the "until
W1's next step" parenthetical and the "is the user's" sentence; before/after in `/shared/tmp/w1/queue.md`).

**Future item (not planned): W1 over `W1Bytes` (bytes 8-9 exempt).** Kept as patches: `/shared/tmp/w1/g-wip.patch`
(W1-G, step 2 items 1-2 over `TailCrash*`, `ReadAll*`, `Abs`) and `/shared/tmp/w1/i-wip.patch` (that plus
`FilesAt.lean`'s option (A)), on `425f6d34f0`. Why it was dropped (§18, §28, §29): with bytes 8-9 exempt, a torn
frame can come back as a `Type`-0 record that passes the CRC, and the reader (which checks no type) accepts it and
goes on into the torn `Save`'s other bytes, so (1) `ValidSnapshotEntries` can return a snapshot validated by a
never-saved state's `Commit` (§18), and the alternative ("the tail holds a `Type`-0 record") has no vocabulary in
the specs' state `WalDur` (the torn record is not in `d.H`, the layout is existential in `walInvBody`: §29 finding
2); (2) `Repair`'s reader likewise goes on past such a record, so `RepairFile.stop` is false as stated and
`Repair`'s proof (maybe `Repair.spec`'s post) is affected (§29 finding 1); (3) the proof `filesAt_fail` needs a
`proto.Unmarshal` fact false in the model (§28). Reviving it needs §29 option (i): an incarnation-indexed ghost
fact (`walTornI dir i`) in `walInvBody`, given by VSE's post and taken by `ReadAll`'s premise, plus `Open`,
`Repair`, `RepairDecode` and `FilesAt`: a Scope of its own.

**What W1 lands with (trusted text vs lean):** step 1 (`AsOfW` without the resize stamps), step 3 (`OsFile.rzs`,
`isResize` out of the semantics, `data_resize_stamps.go` removed), the cut-flush fork change (already on lean
since `7de60dd3c`), and, carried from row 3's line, the `crashSizes` restatement
(`notes/axiom-review/szcrash-restate.md`; not on lean). The land request: `/shared/tmp/w1/queue.md`.

Left in place (proof side, not trusted, used by nothing now): step 2's start, `203a5b3d3e` (`WalCodec.Ok`'s
`dec_zero`/`dec_typ0`, proved for `walCodec`; `TypOk`; `StopAt`; the wire lemma `decStep_frame_torn_stopAt`), for
the future item; a proof cleanup may remove them. **Open for the land request:** W1 has no example in
`examples/osfs/semantics/` (CLAUDE.md asks one for every trace-level assumption a theorem over the extension
takes; it never had one: `data_resize_stamps.go`, removed by step 3, only named it).

**W1-J handoff (2026-11-30). START HERE.** Done: `340a44ca22` (WIP discarded after `cmp` with `i-wip.patch`; W1.lean's
header records the decision; this §30), `29d1c0e853` (merge of lean `50b849e017`, clean; Perennial pin unchanged,
`d76fe0fd5`; `gen-init`, `gen-raft-tla`, `copy-part`, `tier-check`, `bounds-check`, `issues-status` `--check` pass).
Full build green at the merge: build `20261130-112554-785800` (32291 jobs, `/shared/tmp/w1/j-build1.log`).
**Left:** (1) `etc/gates.sh` with `LAKE_PACKAGES=/shared/tmp/manifest-d76f.json PERENNIAL_CHECKOUT=/shared/perennial-d76fe0fd5
PERENNIAL_DIR=/shared/perennial-d76fe0fd5` (not run: the session's context stop); (2) fill the gates result into the land
draft `/shared/tmp/w1/queue.md` (trusted-text before/after: W1 step 1, `rzs` removal, the `crashSizes` restatement
carried from row 3's line, not on lean: the coordinator to confirm it lands here); (3) approval by coordinator-E /
Upamanyu; (4) optional: W1's semantics example (above).

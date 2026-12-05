# Unit `wal-stuck`: the shared handle survives `EFBIG` under coverage

**Retired 2026-12-05** (Upamanyu's choice (a), via coordinator-E, #50 7436803699): `EFBIG` at `maxBytes` is
excluded by an environment assumption (`etcdEnvAssumption`, on `robust-assume`), so the shared handle never
needs to survive it and the WAL room laws retire. The unit's branch `wal-stuck/2026-12-04` (`96967c074b`) is
kept, unlanded; this file records its analysis (why `EFBIG` was reachable under `NoIoErr`, the stuck-handle
design, and the two blockers found), for reuse if the assumption is ever narrowed.

Branch `wal-stuck/2026-12-04` (off `lean` `8197ab3e07`). Decided by etcd-grove-03 on #50 (7402275073; the
statements' answers 7420253720), worked by upamanyus worker fd2397cc. The decision's record:
`noioerr.md`, "Decision (2026-12-04, etcd-grove-03, #50 7402275073)".

## Why (the design reason)

- **`EFBIG` is reachable under coverage.** `NoIoErr` (`walCov Sio`: every inode covered) excludes every
  write error for which `fsExt` has a success; at ext4's `s_maxbytes` (`fsExt`'s `maxBytes`) there is none,
  so `EFBIG` stays. The reopened tail can be arbitrarily long: a crash between `SaveSnapshot`'s sync and its
  size check and `cut` leaves the snapshot record durable past `SegmentSizeBytes`, the restart's
  `RecordSnapshotDrop` appends a drop, and the cycle repeats. `Robust` quantifies over every step bound, so
  no fixed bound, nor one indexed by the restart count, holds. Session 2's three options (room laws or a
  third `walHdl` arm past a threshold; a bound modulo trailing drops; a public tail measure) all still meet
  `EFBIG` under `walCov`.
- **The error arm cannot lose the handle.** Under coverage the specs allow partial shares (the raft loop and
  the apply thread, `⌜walCov Sio ∨ q = 1⌝`). A writer failing with `q < 1` would leave `walShInv` with no
  handle, and the other thread acquires `w.mu` before the failing thread's `Fatal` runs (after `Unlock`).
- **What `fsExt` gives instead: a full tail.** `fsExt` lands nothing at or past `maxBytes` and cuts a crossing
  write short at the page-aligned `maxBytes`. Every attempt below `maxBytes` therefore has a success, which
  `NoIoErr` makes the outcome (errno 0, no `EINTR`); the first failing attempt is at `maxBytes`, with nothing
  landed. With the os model's `Write` keeping the offset past what landed (`os-write-error`, #50
  7402464743), the write that fails leaves the tail's offset, write position and size at `maxBytes`, and no
  later write lands anything: the handle is **stuck**, and every field the methods read is still there.
- **Not an etcd bug**: in Go the error `Fatal`s (`Robust` counts the exit as safe). No `issues/` file. The
  shared page buffer a failed flush drops: `nonissues/etcd-wal-failed-flush-drops-shared-buffer.md`.

## Step 2's bottom layer: the tail's writer under coverage (`TailWriterWS.lean`, done, no `sorry`)

- `wp_tailWriteWS` (`hS0 : ∀ st i, Sio.ino st i`, the write position and the tail's size at most
  `maxBytes`): the loop of `wp_tailWriteWNE` without its end bound. Below `maxBytes` an attempt goes through
  `wp_tailPWriteFinishWNE` (errno 0); at `maxBytes` through `wp_tailPWriteFinishW` (`k = 0` forced; `EINTR`
  retried; `e = 0` impossible). Post: the success arm of `wp_tailWriteWNE` (with `wr + |data| ≤ maxBytes`),
  or `⌜err ≠ nil ∧ wr + n = maxBytes ∧ n < |data|⌝ ∗ errOkOrNil err ∗ os.ownOff f (o + n) ∗ osFd ∗ walTailKey
  ∗ tailVar (…, maxBytes, …) ∗ ∃ m' bs', the halves ∗ ⌜TailMetaL m' bs' (wr + |data|) ∧ m'.size = maxBytes ∧
  LoWr m' maxBytes⌝`. The loop carries one invariant more than `wp_tailWriteWNE`'s, `m'.lo ≤ m.size` (for
  `LoWr` at the stop).
- `TailMetaSk m bs := ∃ E, TailMetaL m bs E` (the window the failed write opened stays open: no `sync` can
  close it).
- `walTailSk f fd name dir γ i H md cuts o0 out := walTailW … o0 maxBytes out TailMetaSk ∗ ⌜o0 + |out| =
  maxBytes⌝`: the tail full.
- `tailWBS … o0 out xs := ∃ ys, ⌜ys <+: xs ∧ |ys| < |xs|⌝ ∗ walTailSk … o0 (out ++ ys)`.
- `wal.tailWriterWS hS0 … (hszM : sz ≤ maxBytes) : io.writerStreamPNE (wal.fileWi f) (tailOkW …)
  (walTailWS … o0 sz) (tailWBS … o0)`: `wal.tailWriterWNE` without the end bound, a failed write leaving the
  tail full.

## Step 1: the stuck arm (`HandleStuck.lean`, `HandleShared.lean`)

- `WalHS.Stuck Mr h := h.pend = [] ∧ h.out <+: (tailStream Mr h.H h.md h.cuts).drop h.o0`.
- `walHandleSk P Mr w dir h`: `walHandleIn`'s conjuncts at its defaults (named, no registration pending),
  except: the tail `walTailSk … h.o0 h.out`; the encoder `ownEncoder e wi c h.pend` at any CRC `c`; the pure
  block `⌜WalHS.Stuck Mr h ∧ 0 ≤ fd.toInt⌝` (no `Split`, no index facts, no `enti`/`snapi` bound: only a
  successful `cut` uses them). A copy, as `walHandleC`.
- `walStuckWF P Mr w dir i` (sealed, `walStuckWF_iff`): `∃ h, walHandleSk … h ∗ ⌜|h.md| < 2^41⌝ ∗ ⌜h.inc = i⌝ ∗
  walRcp P Mr w h.pc`.
- `WalShN` gains `γs` (last field). `walUnstuck γ := dghostVar γ.γs (own 1) false`; `walStuckMk γ :=
  dghostVar γ.γs discard true` (persistent, timeless; no thread identity, 03's point 3). Laws: `walStuck_set :
  walUnstuck γ ⊢ |==> walStuckMk γ`, `walUnstuck_stuckMk : walUnstuck γ ∗ walStuckMk γ ⊢ False`.
- `walHdlS Sio … γ := (walHdl Sio … γ.inc ∗ walUnstuck γ) ∨ (⌜walCov Sio⌝ ∗ walStuckWF … γ.inc ∗
  walStuckMk γ)`; `walHdlS_unstuck`, `walHdlS_stuck`.
- `walShInv`'s first arm: `walHdlS … γ ∗ γ.γl ↦ none` (was `walHdl … γ.inc ∗ …`).
- `walOpenWS_acquire`'s post and `walOpenWS_release`'s pre: `walHdlS … γ` (was `walHdl … γ.inc`).
  `walOpenWS_releaseU`: release from `walUnstuck γ ∗ walHdl …` (the methods' unstuck case).
  `walOpenWS_reclaim` takes `¬ walCov Sio` (WalTester's 4 sites pass `walCov_ioNone`). `walOpenWS_alloc`
  (allocates `γs ↦ false`) and `walOpenWS_finish`: statements unchanged. `walHdl` unchanged, so
  `CreateSrv`, `WalReopenLaw`, `OpenWalDefs` do not move. No spec statement changes.
- **The five methods' stuck cases are `sorry` (step 3).** `Save`, `SaveSnapshot` (`wp_shared`), `Sync`,
  `ReleaseLockTo`, `Close` (`wp_shared`) case on `walHdlS` after `acquire`; the unstuck case is the old proof
  (threading `walUnstuck` to `walOpenWS_releaseU`), the stuck case `sorry`, marked. Until step 3 every result
  reaching these methods reaches a `sorry`: the branch is not landable before step 3.

**Paused 2026-12-04 pending the maxBytes-stall decision** (etcd-grove-03, #50 7422093252: a semantics change
may make the stuck route unnecessary). The middle layer below had reached: every listed callee spec and proof
edited, the `walCov_*` lemmas and their callers updated; the build state at the pause is in the commit message
of the commit that records it.

## Step 2's middle layer: the callees' error arm under coverage (second session; see the pause above)

Generalized in place (03's point 4: no `specCov` siblings). They already carried `Sio` (the `specNoErr` family
and `cut.spec`/`specCut`, linked with `(Sio := Sio)` by `etc/gen-link.py --walfs` as before): no Link or
generator change. The room premises are gone; under coverage the one error left is `EFBIG` past `maxBytes`:
- `encoder.encode.specTailNoErr` (over `wal.tailWriterWS`): the success arm, or `∃ out', ⌜err ≠ nil ∧ pend' =
  [] ∧ out' <+: out ++ pend ++ frame ∧ |out'| < |out ++ pend ++ frame|⌝ ∗ walTailSk … o0 out'`.
- `WAL.saveEntry.specNoErr`, `encodeState.specNoErr`, `saveState.specNoErr`, `sync.specNoErr`: the success arm(s),
  or `⌜err ≠ nil ∧ maxBytes < h.o0 + |h.out| + |h.pend| (+ |data| + 64)⌝ ∗ ∃ out', walHandleSk P Mr w dir { h with
  out := out', pend := [] }` (`encodeState`/`saveState`: `st := hs`, `w.state` set before the encode; `saveState`
  also `¬ hsEmptyP hs`). `sync`'s core `wp_coreNE` returns the opened pieces with `walTailSk … (out ++ ys)`,
  `ys <+: pend`.
- `WAL.cut.spec`: its first flush (`cut_flush`, over `wal.tailWriterWS`) may fail so; a third arm `⌜err ≠ nil ∧
  walCov Sio ∧ maxBytes < h.o0 + |h.out| + |h.pend|⌝ ∗ w.drop ↦ nil ∗ ∃ out', walHandleSk …`. After a successful
  flush the stream ends at most at `maxBytes`, so the truncate's and `sync`'s rooms follow; `sync.specCut`'s room
  premise was implied (nothing pending) and is dropped.
- `CalleeCov.lean`: `walCov_saveEntry`, `_saveState`, `_encodeState`, `_sync`, `_encodeTail` take no room and end
  with the stuck arm (`⌜… ∧ walCov Sio ∧ …⌝`). `Save`'s four calls and its `cut`, `SaveSnapshot`'s encode, `sync`
  and `cut`, and `Sync`'s inline `sync.specNoErr` refute it with the room their handles still carry
  (`walHdl_open`'s `hroom`; steps 4-5 take it away, and the stuck arm then goes to `walHdlS`'s stuck arm).
- Not changed: `sync.specCNoErr` (`Close`'s callee; its proof refutes `wp_coreNE`'s new arm with its premise),
  `Sync`/`Close`'s specs, `walSync_law`, `rnDurK_enter` (03 decides, #50).
- Ledger: `notes/specs-only/ledger.md`, 2026-12-04, "the WAL's internal no-error specs take a room premise …".

## Step 3: the statements (drafted 2026-12-04, for review; ledger 2026-12-04, "`Save`, `SaveSnapshot` and `Sync` have no arm for a stuck shared handle")

What each method does in Go on a stuck handle (pend empty, the tail's offset, write position and size at
`maxBytes`; every later `pwrite` at `maxBytes` fails with `EFBIG`, nothing landed; S/ = `server/storage/wal/`):
- **`Sync`** (S/wal.go:1368, 1341): `encoder.flush()` → `PageWriter.flush` with `bufferedBytes = 0`: no write,
  `nil`; `unsafeNoSync` false; the covered `Fdatasync` succeeds. Returns `nil`, nothing made durable.
- **`ReleaseLockTo`** (:1378): no write; `parseWALName` of the locks' names, `snapBefore`, the locks' `Close`
  (errors ignored). Returns `nil` as on a live handle.
- **`Save`** (:1489): the batch check; the empty short cut (`nil`, nothing written); else `w.drop = nil`, the
  records (`saveEntry`/`encodeState`: each is buffered, `PageWriter.Write` under the watermark, or fails: a flush or
  a direct page write at `maxBytes`; a failed flush empties the buffer), then `Seek(0, SeekCurrent)` = `maxBytes`
  ≥ `SegmentSizeBytes`, so `cut`: `w.drop = nil`, `encoder.flush()` with the call's records buffered → `EFBIG`;
  `Truncate`, `sync`, the rename are never reached. Always an error (but the short cut).
- **`SaveSnapshot`** (:1552): as `Save`; the shared handle has a pipeline (`w.fp ≠ nil`), so `cut`: an error.
- **`Close`** (:1423): `fp.Close()`, `sync` (`nil` as `Sync`'s), the locks' `Close`, `dirFile.Close()`: `nil`.
- **No panic** anywhere on these paths: `PageWriter.Write`'s `copy`s stay within `buf` (`defaultBufferBytes +
  pageBytes`), `flush`'s `pageOffset` update is arithmetic modulo `pageBytes > 0`, `write`'s metrics are counters,
  `cut` returns before `Truncate`/`Seek`/`Rename`, `Fdatasync`'s slow-sync `Warn` is a log.

The statements (`Spec/go_etcd_io/etcd/server/v3/storage/wal/`), beside the old ones, unproved and unlinked; each
replaces its spec when its proof lands:
- **`WAL.Sync.specSk`**: `Sync.spec`'s two arms and `(⌜walCov Sio⌝ ∗ walStuckMk γ ∗ ((⌜err = nil⌝ ∗ walOpenWS … γ
  q) ∨ ⌜err ≠ nil⌝))`: found stuck (`nil`, the share back, no `walSyncedLb`: the failed write that made the handle
  stuck dropped the buffered records of earlier `Save`s that did not sync), or made stuck by this call's flush
  (step 5's handles without room; the share burned).
- **`WAL.Save.specSk`**: `Save.spec`'s three arms and `(⌜err ≠ nil ∧ walCov Sio⌝ ∗ walStuckMk γ ∗ ∃ d, Q d)`; the
  short cut on a stuck handle is the success arm (nothing to sync: `walMustSync H hs []` is false when `hsEmptyP hs`).
- **`WAL.SaveSnapshot.specSk`** (the `shared` state; `pre` unchanged): `(⌜err ≠ nil ∧ walCov Sio⌝ ∗ walStuckMk γ
  ∗ ∃ d, Q d)` added.
- **`WAL.ReleaseLockTo.spec`, `WAL.Close.spec`: unchanged.** `ReleaseLockTo`'s stuck case is its commit over the
  stuck handle's locks (`walTailSk` is `walTailW … TailMetaSk`, the same tail record `walInv_releaseLks` takes).
  `Close`'s is impossible once the invariant's stuck arm holds the burned share (below): `Close` holds the whole
  share.

**The burned share** (a change to `walHdlS`, `HandleShared.lean`, not yet made): the stuck arm becomes
`⌜walCov Sio⌝ ∗ walStuckWF … γ.inc ∗ walStuckMk γ ∗ ∃ q' : Qp, ghostVar γ.γ q' true`. The thread whose call errs
on a stuck handle (it went stuck, or found it so) leaves its share there (`walOpenWS_releaseBurn : walShPers ∗
walHeld γ q ∗ ⌜walCov Sio⌝ ∗ walStuckWF … ∗ walStuckMk γ ∗ (∃ q', ghostVar γ.γ q' true)? ⊢ |={⊤}=> ownMutex`,
the shares summed when it found the handle stuck), so the error arms return no share, as the old error arms;
a thread that succeeds on a stuck handle (`Sync`, `ReleaseLockTo`, `Save`'s short cut) releases through
`walOpenWS_release` and gets its share back. `Close`: `walHeld γ 1` (the whole share in the invariant's locked
arm) and the stuck arm's `q'` give `1 + q' ≤ 1`, false (`qp_add_one_not_le`). `walOpenWS_reclaim`'s `¬ walCov`
premise then becomes removable (not needed: WalTester passes it).

**What changes above the WAL** (after the review, with the proofs): the storage wrappers
(`storage.storage.{Sync,Save,SaveSnap}.spec`) take the same arm; `walSave_law`, `walSaveSnap_law` (server,
`RnNewStorage.lean`) gain an error arm `⌜err ≠ nil⌝ ∗ walStuckMk h.γ`, which the raft loop and the apply thread
send to their `lg.Fatal` (the branch the batch-too-large arm already takes); `walSync_law`'s post becomes
`walSyncedLb n ∨ walStuckMk γ` (and the `Fatal` on an error); `rnDurK_enter` (`InvWalCrashSteps.lean:537`) needs
a stuck arm (the raft loop's `Sync` after a snapshot `Save`, `raftNode__start.lean:766`). `walClose_law`,
`walCloseK_law`, `walRelease_law`: unchanged.

## Step 3: the proof plan (sizes are estimates)

1. **The burned share** (`HandleShared.lean`): `walHdlS`'s stuck arm, `walHdlS_stuck` (takes the share),
   `walOpenWS_releaseBurn`, `walOpenWS_heldOne_stuck` (`walHeld γ 1` and a stuck arm: false); the five stuck
   cases' `icases` patterns. ~80 lines, 0.25 session.
2. **The stuck writer** (`TailWriterSk.lean`, new): `wal.tailWriterSk … : io.writerStreamP (wal.fileWi f) (fun _ =>
   True) (fun ys => ⌜ys = out⌝ ∗ walTailSk … o0 out) (fun a b => ⌜a = out⌝ ∗ walTailSk … o0 out)`: an empty write
   succeeds, any other fails at `maxBytes` with `k = 0` (`EINTR` retried). Needs `wp_tailPWriteStartSk`, the
   `pwrite` start of `wp_tailPWriteStartW` without its stream-prefix premise `hS`, and `wp_tailPWriteFinishW` at
   `maxBytes` (`k = 0` forced, `e = 0` impossible: `TailWriterWS.lean` has this stop). ~250 lines, 0.5-1 session.
3. **The stuck handle with pending bytes** (`HandleStuck.lean`): `WalHS.StuckP` (`WalHS.Stuck` without `pend = []`)
   and `walHandleSkP`, or `walHandleSk` over it with `pend = []` a separate conjunct. ~40 lines.
4. **The callees on a stuck handle** (`CalleeSk.lean`, new; internal lemmas, not specs): `encoder.encode` over
   `tailWriterSk` from `encode.specG` (buffered, `pend` grows; or the error, `pend = []`); `saveEntry`,
   `encodeState`/`saveState` (`st := hs`), the `Seek` on `walTailSk` (`maxBytes`, with `64000000 ≤ maxBytes`),
   `cut`'s first steps (`w.drop = nil`, the flush fails when `pend ≠ []`), `sync` with `pend = []` (the flush
   writes nothing; `Fdatasync` on `walTailSk`: a `TailFdatasyncNE` variant at `TailMetaSk`, which no sync closes).
   ~400 lines, 1-1.5 sessions. The `Fdatasync` on the stuck tail is the riskiest piece (`TailMetaSk`'s window).
5. **The methods' stuck cases**: `Sync` ~60 lines; `Save` ~200 (the short cut's commit, the entries' loop over
   the stuck `saveEntry`, the state record, the `Seek`, `cut`); `SaveSnapshot` ~120; `Close` ~20 (refuted, 1);
   `ReleaseLockTo` ~150 (its body after `walHdl_open` factored into a lemma over the conjuncts `walHandleIn` and
   `walHandleSk` share, or a copy). The commit on a stuck handle (`Save`'s and `SaveSnapshot`'s update before the
   records) needs the tail's commit lemma at `TailMetaSk`: a risk if it uses `TailMetaW`'s facts. 1.5-2 sessions.
6. **Above the WAL** (after review): the storage wrappers (3 × ~20 lines), the server's laws (~60), and
   `rnDurK_enter`'s stuck arm (unknown until the review settles what it holds). 0.5-1 session, more if
   `rnDurK_enter` needs a new invariant arm.

Total: 4-6 sessions for the WAL side (1-5), plus 6.

## Blocker found 2026-12-05 (third session): `Fdatasync` on the stuck tail needs an invariant change

The riskiest piece of item 4 (`sync` with nothing pending on a stuck handle: `Sync.specSk`'s stuck-and-`nil`
arm) does not go through over the current invariant. Its `Fdatasync` must step `walInv` (any `Fsync` rule needs
the invariant's halves of the tail's `OsMeta` and bytes, and gives back `m.synced`, every byte `durB`), and the
invariant cannot describe the result:
- After the sync the tail is exact (`lo = hi = size`), so `WalAbsD.last` is `TailLast`, whose `ByteOk` covers
  every byte. A written byte (`b < wr`, here all of them: `wr = size = maxBytes`) that is not below `so` needs
  `ex ≠ []` (announced, not yet durable), which `durB x` does not have. So the synced layout needs `so = wr`
  (`syncLay`'s `so := lay.wr`).
- `walTailsRes` keeps `TailBound` of a registered tail: `max so z0` is the end of a prefix of the last
  segment's records. On a stuck tail `wr = maxBytes` is in general inside a frame (the failed write lands a
  strict prefix `ys` of the page writer's data, cut at the page-aligned `maxBytes`). So `so := wr` breaks
  `TailBound`, and `walInvBody_sync`'s success continuation (`lay.wr` = the stream's end) is unreachable too.
- Keeping `so` and moving `old` instead fails the same `ex ≠ []`. No existing sync lemma fits (`_syncIdle`:
  already synced; `_syncP`/`_syncPE`: lent tokens of `ReadAll`).

Semantically the step is fine (the disk ends with a torn frame prefix at EOF, which the reader drops), but
representing it needs one of:
1. **An invariant arm for a synced stuck tail**: `walTailsRes`'s `TailBound` (or `WalAbsD.last`) gains a
   disjunct "exact, durable, `= stream.take wr`, `wr = maxBytes`", with its own crash lemma (the image
   `stream.take wr`: `I` the longest prefix of `H` whose frames fit, then a torn frame at EOF, `PendStopW`
   with an empty run), and every consumer of `TailBound` (35 files mention it) handles or refutes the arm.
   Estimate 600-1500 lines, 2-4 sessions; the crash side of steps 4-5 grows with it.
2. **No `Sync`/`Save`/`SaveSnapshot` on a stuck handle at all**: those three take the writer token of
   03's ruling B (owned by the raft loop; the error arms consume it), so a stuck handle is refuted at their
   entry and only `ReleaseLockTo` (no write, no sync) and `Close` (refuted by the burned share) meet one.
   This drops `Sync.specSk`'s stuck-and-`nil` arm for general clients (03's ruling keeps it) and removes
   the need for items 2 and 4 entirely (the stuck writer, the callees on a stuck handle, the stuck commit
   of item 5): the methods' stuck cases become refutations. WalTester is unaffected (`¬ walCov`).
Paused here for 03's decision (no code of items 2/4 written). 03 chose option 2 (#50 7430193320).

## Second blocker found 2026-12-05: the apply goroutine also writes, and it panics

Option 2's premise, "the raft loop is the only WAL writer and `Fatal`s on every error", is false at the pin. The
apply goroutine's `EtcdServer.snapshot` (S/../etcdserver/server.go:2121, from `applyAll` →
`snapshotIfNeededAndCompactRaftLog`) calls `storage.SaveSnap` → `WAL.SaveSnapshot` and on an error calls
`lg.Panic` (:2160-2161), a top-level panic in the model (`Spec/go_uber_org/zap/Logger__Panic.lean`), which
`Robust` does not count as safe. The proof already knows this writer: the WAL open token's apply-side half
(`AuthCompRows.lean:243`, `InvBuild.lean:363`, `InvStart.lean:304`: "its disk snapshot's `SaveSnap`").

It runs after batch k's `notifyc`/`raftAdvancedC`, concurrently with the raft loop's batch k+1. So: the raft loop's
`Save` fails with `EFBIG` (stuck), unlocks; the apply goroutine's `SaveSnapshot` takes `w.mu`, fails, panics before
the raft loop's `Fatal`. Or the apply goroutine's `SaveSnapshot` is itself the first write to cross `maxBytes`.
Either way the panic is reachable in the model under `walCov` (with `EFBIG` reachable, `noioerr.md`'s decision), so
**no WAL specification can make etcd's robustness go through**: neither option 1 nor option 2 nor the posted
`specSk`s. Recorded as `nonissues/etcd-apply-snapshot-wal-error-panics.md` (`blocks-proof: yes`). The earlier
nonissue `etcd-wal-failed-flush-drops-shared-buffer.md` ("`Fatal` on every `Save`/`SaveSnapshot` error") holds of
the raft loop only.

What could resolve it (03 to decide): (a) an environment assumption (a named axiom, or part of `NoIoErr`'s
coverage) that the WAL's tail never reaches `maxBytes`, e.g. `fsExt`'s `EFBIG` excluded on covered inodes, which
makes `wal-stuck` unnecessary (back to the room design, with the room as that assumption); (b) bound the tail's
length after all; (c) treat the apply path's `Panic` as a known limitation. No ledger entry or Lean text for option 2
written: its token cannot be "owned by the raft loop alone".

## What is left

- **`sync.specCNoErr`**: the same generalization (a closed stuck handle, `walHandleC`'s counterpart), when
  `Close` loses its room.
- **Step 3**: the proofs, by the plan above (statements under review). Two facts found for it: (1) on a stuck handle the encoder's
  writes must not need `tailOkW` (the failed record's lost bytes break "`out ++ xs` a prefix of the stream"),
  so the stuck writer is a stream whose every write fails at `maxBytes` with nothing landed, which needs a
  `pwrite` start lemma without the stream-prefix premise (`wp_tailPWriteStartW`'s `hS`); (2) `walSync_law`
  (`etcdserver/RnNewStorage.lean:49`) has one user chain: `rnNewStorageOk_holds` → `isWalStorage_intro`'s
  `Sync` field → `walSync_spec` (`WalApi.lean:540`) → `raftNode__start.lean:766`, the raft loop's `Sync`
  after a snapshot `Save`, whose `walSyncedLb` feeds `rnDurK_enter_law_holds` (`ileft; iexact Hsynced`).
  The stuck case is not obviously harmless there (the apply thread's failed `SaveSnapshot` can drop the raft
  loop's buffered bytes before this `Sync`): `walSync_law` takes `walSyncedLb ∨ walStuckMk γ` and
  `rnDurK_enter` needs a stuck arm, or the proof shows the stuck mark makes the next step the other thread's
  `Fatal`. The `Save`/`SaveSnapshot` success arms keep `walSyncedLb` (03's point 2).
- **Step 4** (crash side) and **step 5** (`Reopen`'s law) as in `noioerr.md`'s decision.

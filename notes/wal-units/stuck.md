# Unit `wal-stuck`: the shared handle survives `EFBIG` under coverage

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

## What is left

- **`sync.specCNoErr`**: the same generalization (a closed stuck handle, `walHandleC`'s counterpart), when
  `Close` loses its room.
- **Step 3**: the five methods on a stuck handle. Two facts found for it: (1) on a stuck handle the encoder's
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

# Row 3, corrected: `bootstrap`'s restart contract over the reader (packet for Upamanyu, 2026-11-28)

Session R3-1 (coordinator etcd-grove-03), branch `row3-reader/2026-11-28` off the held crash-restart line
`etcd-safe-crashrestart-held/2026-11-28` @ `beaf83ccb8`. Rule #8: a statement/axiom change; not landed, not
queued. Sources: the review `/shared/tmp/trust-review/row3.md`, DELTA-8's
`notes/axiom-review/bootstrap-crash-eagerfold.md` (branch `etcd-safe-crash-delta-now/2026-11-27`), B2's
section of `bootstrap-restart-commitle.md` (branch `b2-walcl-p5/2026-11-28`). Lean (`5212560c0d`) is not
affected: its `walFiles` holds both the reader's and the eager fold's `σ` (DELTA-8's pre fix), so its
`bootstrap.wp_proofRestart` claims nothing of a WAL whose folds differ. The packet is for the crash line,
whose pre `srvFilesC`/`walFilesC` keeps only the reader (`walRead (walSrvHist d.H) = some σ`).

## The text: old and new

Old (crash line, `WalApi.lean`; `bootOkR`'s slot, the post of `bootstrapRestartContract`, so of the axiom
`bootstrap.wp_proofRestart`, and of `bootstrapCrashContract`):

    wal.restartOk cfg id cid w σ :=
      (∃ h Hs, ⌜h.w = w⌝ ∗ walOpenedH h cfg.DedicatedWALDir' id cid σ Hs true ∗ walPurgeRight h ∗
         WalFs.walSyncedLb h.dir h.γ.inc |Hs| ∗ ⌜walIdxLe (2^61-1) Hs ∧ walCommitLeFrom walFresh Hs⌝) ∗
      ⌜walReadFacts σ⌝
    walOpenedH h dir id cid σ Hs := walOpen h 1 ∗ walHistH h Hs ∗ ⌜walFoldChkFrom walFresh Hs = some σ⌝ ∗ …

New:

    srvFilesC dd id σ Hs D      -- the files' history named: walFilesC's d has walSrvHist d.H = Hs
    bootstrapRestartContract … := □ ∀ σ Hs i L D M, ⌜… walReadFacts σ⌝ -∗ … -∗
      {{ … srvFilesC cfg.DataDir' id σ Hs D }} bootstrap cfg {{ b err, err ≠ nil ∨ bootOkR … σ Hs … b }}
    wal.restartOk cfg id cid w σ Hs :=
      (∃ h, ⌜h.w = w⌝ ∗ walOpen h 1 ∗ walHistH h Hs true ∗ ⌜walRead Hs = some σ⌝ ∗ walMetaIs h id cid ∗
         ⌜h.dir = cfg.DedicatedWALDir'⌝ ∗ walPurgeRight h ∗ WalFs.walSyncedLb h.dir h.γ.inc |Hs|) ∗
      ⌜walReadFacts σ⌝

Directions: (1) post, `walFoldChkFrom walFresh Hs = some σ` → `walRead Hs = some σ` (replaced: the reader
is what Go computes); (2) post, `walIdxLe (2^61-1) Hs` and `walCommitLeFrom walFresh Hs` **dropped**
(weaker; neither is checked by `bootstrap`, so neither belongs in its post); (3) post's history is the
pre's `Hs`, not an existential (stronger, but it is what the proved `WAL.ReadAll.spec` says: "the history
is not changed"; `walHistH` already fixes `Hs = walSrvHist d.H`). Because the history passes through,
every fact the caller proved of `Hs` before the restart (index bound, commit-le, the reads at later
commits) holds after it with no trusted claim. The pre admits the same files as before.

## The Go counterexample to the old text

A follower receives `MsgSnap` at `S` above its saved commit; `raftNode` runs `SaveSnap` (synced,
`wal.go:1423`) before `Save(hs{commit S})` (`raft.go:266-291`); a kill in between. The files' reader drops
the record (`ValidSnapshotEntries` keeps records ≤ commit, `wal.go:974`; `walKeep`), the eager fold applies
it. No `σ` meets both the pre and the old post, and `bootstrap` returns `nil`.

## Evidence that the new text is true of Go

`examples/axiomcx/row3reader/row3reader_test.go` (`cd examples && go test ./axiomcx/row3reader/ -v`, at
the examples' etcd pin; passes). The writer is a child process that dies by `os.Exit`, no `Close`.

- `TestSnapBeforeSaveCrash`: `Save(commit 5, 1..5)`, `SaveSnapshot(3)`, `SaveSnapshot(10)`, killed.
  bootstrap's read (`ValidSnapshotEntries` + `Open` + `ReadAll`): base 3, commit 5, entries `[4 5]` =
  `walRead Hs` (by the definition: filter at commit 5, fold). Eager fold: base 10, no entries.
- `TestDanglingSnapRevived`: the restarted member (opened as `bootstrap` does) appends `Save(commit 12,
  6..12)` and is killed again. The read now **keeps** the record at 10: base 10, commit 12, entries
  `[11 12]`; `walRead` of the extended history gives the same (`walSaveSnap` at 10 > commit 5 empties the
  entries; `readEnt` skips 6..10). So a dangling record is not gone: a later commit revives it. This is
  true of Go and harmless (10 was a committed snapshot), but the restart proof must model it (below).

## The index bound

Claim (`walIdxLe (2^61-1) Hs`, `WalHistLemmas.lean:779`): every entry and snapshot record of the history,
overwritten and dropped ones included, has index ≤ `2^61-1`. Why it holds: every record of the history
was appended by a `Save` whose batch fits raft's room (`rnFits`/`rnFits_idx`, `InvRaftNode.lean:326`: from
the node API's `readyFits`, the receipts bound `ReceiptBoundLe (2^60)` past the boot log, `receipt_lt`) or a
`SaveSnap` whose index is ≤ raft's last (`raftState_lastFits`, `DurableLastFits.lean`, same receipts). The
lifetime argument is the receipts': fewer than `2^60` receipts cluster-wide bound every index ever assigned.

**It is already proved**, not trusted, everywhere but the restart's post: the crash invariant carries it
(`HistReadOk`'s first conjunct, kept by `walIdxLe_snoc_save`/`_snap` at each `Save`/`SaveSnap` law, whose
premises `rnDurK_save.law` gets from `rnFits_idx`). The old post asserted it of the files afresh; the new
text drops it, and the restart's allocation takes it from the image (`walIdxLe_take` of `HistReadOk`), as a
fact of the same `Hs`. Nothing about it stays in the trust base. Same for `walCommitLeFrom walFresh Hs`
(B2's `histReadsK_commitLe` proves it of the invariant's history; `walCommitLeFrom_take` of a crash prefix).

## What downstream needs

What raft's restart needs is unchanged: `σ` with I1-I4 (`walReadFacts`, a premise as today),
`StorageHolds S σ`, `ViewOk ⟨S, σ.hs, none, l₀⟩ σ` (`viewOk_restart`, from `walReadFacts` only). The
restart's **durability invariant** is what changes: `rnRestartWal` asks `HistReads σ Hs` (`InvWalCrash.lean`:
at every commit `c` ≥ the last saved, `walReadAt Hs c = some σ`), which is **false** with a dangling record
(at `c ≥ 10` the read is base 10). Today it is derived from the eager fold (`histReads_of_fold`); under any
true post it cannot be. Changes, estimated:

1. Trusted text (above): `WalApi.lean` (`wal.restartOk`, a reader form `walOpenedR` beside `walOpenedH`,
   which the first start keeps: at `walFresh` the folds agree), `InvRestart.lean` (`srvFilesC` +`Hs`,
   `bootOkR` +`Hs`, the contract), `InvCrashImage.lean` (`bootstrapCrashContract`), `WalRecsCrash.lean`
   (`walFilesC` +`Hs`). ~60 lines.
2. Plumbing: `restartOk_startK`/`_startRK` give `walRead` and take the index bound and reads from the
   image; `wal.stopImage`/the crash image gain the history's facts (`walIdxLe Hs`, the reads above the
   commit); `walFilesC_crash`, `srvFiles_srvFilesC`; `wal.restartOk_start` (lean's non-crash allocation via
   `walRecs`) is deleted or takes the eager fold from its caller. ~150 lines, one session.
3. The invariant: generalize the one pending received snapshot (`recsAt`, `HistReadsK`, `CertBaseK`) to the
   history's **dangling snapshot records** (above its last saved commit): the reads at `c` revive those
   ≤ `c`. Needs (a) their certificates (`walOpCert`: `snapshotValid`, the `.snap.db` durable `sd`) carried
   across the restart in the image (P5-RESTART option (B) dropped exactly these, `walHistCerts`); (b)
   `ImgOk` of a read whose base is a revived snapshot, from its certificate (committed, so the restarted
   log agrees at its index); (c) the graceful stop's take (`rnDurK_take.law`) in the reader form, since a
   restarted generation may stop with a dangling record. ~400-700 lines, 2-4 sessions; the riskiest is
   (b). Open (to check, not assumed): `ReleaseSnapDBs` never removes a dangling record's `.snap.db` while a
   later commit could revive it (`sd` is persistent in the invariant).

## Consistency with B2

B2 (option (c)) keeps `walCommitLeFrom walFresh Hs` in `wal.restartOk` for `wal.restartOk_start`'s
conversion `walHistH → walRecs`. The new text drops it and that conversion (no `walRecs` at a restart: the
eager fold is not `σ`); B2's `walHistH`, `walSaveH`/`walSaveSnapH` laws and WalRecsH lemmas are untouched;
`histReadsK_commitLe` becomes the image's source for the commit-le, if (3) still needs it.

## Status (superseded by R3-3 below)

No Lean changed. Merging lean into this branch conflicts in 8 files (auth's nomode D3 follow-up, and
`WalApi.lean`/`RnNewStorage.lean`, which B2-1's port resolves): the Lean start waits for B2-1's merge.

## ReleaseSnapDBs / revived record (session R3-2, 2026-11-28)

Question: between the restart that drops the dangling record at `S` and the one that revives it, can etcd
lose the files bootstrap then needs? Read at the examples' etcd pin (`upamanyus/etcd` `be2e2542fe89`,
`server/v3`). **Verdict: no.** No path deletes or replaces `S.snap.db` while `S` can be the snapshot
bootstrap picks with the backend's consistent index below `S`; no Go test (nothing to reach), no
`issues/`/`nonissues/` file (no finding).

- **No `.snap` file exists at the pin.** `storage.SaveSnap` writes only the WAL record (`storage/storage.go:58-68`);
  `bootstrapSnapshot` deletes every `*.snap` as legacy v2 (`etcdserver/bootstrap.go:274`). There is no
  `LoadNewestAvailable`: `recoverSnapshot` builds the snapshot from the valid WAL record of the **highest
  index** (`newestSnapshotEntry`, `bootstrap.go:494,517`). So only `S.snap.db` matters, and only when the
  durable consistent index `ci < S` (`RecoverSnapshotBackend` skips it otherwise, `storage/backend.go:118`).
- **What can remove `S.snap.db`**, all paths (grep of `os.Remove`/`Rename`/`RemoveMatchFile` in
  `etcdserver`, `storage`, `embed`):
  1. `OpenSnapshotBackend(S)` renames it to the backend (`backend.go:71`, dir synced): at boot only when `S`
     is picked and `ci < S`; in `applySnapshot` of a received `S` (`server.go:1080`). Either way the new
     backend is the leader's db, whose `ci = S` (the leader makes the index its db's `ci`,
     `snapshot_merge.go:40`), durably: the file is no longer needed.
  2. `ReleaseSnapDBs(X)` deletes only `index < X` (`snapshotter.go:63`), so `S.snap.db` only for `X > S`. Its
     callers: `applySnapshot` (`server.go:1123`), **after** `OpenSnapshotBackend(X)` (so `ci = X > S`
     durably) and after the raft loop's `Save`+`Sync` (`notifyc`, `server.go:1069`, `raft.go:276,296`), so
     record `X` is valid; and `snapshot()` at `T = appliedi` (`server.go:2164`), **after** `KV().Commit()`
     (`server.go:2142`, `ci ≥ T > S` on disk) and after `<-apply.notifyc` (`server.go:1004`, the commit
     covering `T` saved), so record `T` is valid. In both, a newer valid record exists (bootstrap never picks
     `S` again) **and** `ci > S` (it would not need the file anyway). `ci` on disk never decreases afterwards
     (a later rename is of a db at an index above `appliedi`; boot renames only when the record is above `ci`).
  3. No purger: `purgeFile` purges only WAL files (`server.go:604-626`; the fork dropped the `snap.db` count
     purge that upstream main keeps, `maxSnapDBFiles = 5`), and there is no `MaxSnapFiles`.
  4. `SaveDBFrom` never replaces an existing `S.snap.db` (`os.Link`, `db.go:62`): a second `MsgSnap` at `S`
     keeps the first file. Boot removes only `tmp*`, `db.tmp*`, `*.snap` (`bootstrap.go:253-277`).
  5. The `.broken` renamings are of WAL files (`wal/repair.go:68`) and of a WAL directory whose `Create`
     failed (`wal.go:308`); neither touches `snap/`. `Finalize` removes the **backend** only when it is
     missing, and fails the boot (`bootstrap.go:570-573`); `removeBackendDurably` only with an unsaved WAL,
     which is then discarded with its records (`bootstrap.go:89-97`).
- **Step 1 leaves the file in place**: `applySnapshot` waits on `notifyc`, sent after `Save`+`Sync`
  (`raft.go:276-296`), so a kill between `SaveSnap` and `Save` never reaches the rename, and the file was
  synced before raft saw the message (`SaveDBFrom`, `db.go:33-38`).
- **If the file were gone** at step 4 (`S` picked, `ci < S`): no fallback to an older record;
  `OpenSnapshotBackend` returns "failed to find database snapshot file" and `recoverSnapshot` panics
  (`bootstrap.go:536-537`). (Upstream main, which still keeps `.snap.db` by count, has the known related
  bug `issues/etcd-release-snapdb-before-open.md`; not the revived record's.)

For the proof (item 3(a) above): the invariant that holds is "`S.snap.db` exists **or** the durable
`ci ≥ S`", for every record `S` of the history; `sd` need not be persistent, only this disjunction, which
`ReleaseSnapDBs(X)`/the rename keep because each runs only after `ci ≥ X` is durable.

## R3-3 (2026-11-28): the approved text with F1, F2 and the hardening (WIP commit, not built)

Approval: coordinator-E on #50, 2026-11-28T17:16:52Z (approved with F1). Final text (this branch):

    walFilesC a id cid σ Hs sized := ∃ i d, walDiskAtI … d ∗ walNamed ∗ walUnlockedTok ∗ osCallPerm ½ ∗
      ⌜walSrvHist d.H = Hs ∧ walRead Hs = some σ ∧ walCommitLeFrom walFresh Hs ∧ metadata ∧ sized ∧ …⌝
    srvFilesCH dd id σ Hs D := (∃ a cid, ⌜a.dir = srvWalDirOf dd⌝ ∗ walFilesC a id cid σ Hs true) ∗ fileHolds …
    srvFilesC dd id σ D := ∃ Hs, srvFilesCH dd id σ Hs D          -- the images keep this form
    wal.restartOk cfg id cid w σ Hs :=
      (∃ h, ⌜h.w = w⌝ ∗ walOpen h 1 ∗ walHistH h Hs true ∗ ⌜walRead Hs = some σ⌝ ∗ walMetaIs h id cid ∗
         ⌜h.dir = cfg.DedicatedWALDir'⌝ ∗ walPurgeRight h ∗ walSyncedLb h.dir h.γ.inc |Hs|) ∗ ⌜walReadFacts σ⌝
    bootOkR cfg γ id N dir σ Hs i L D M b   -- "Hwal" ∷ wal.restartOk … σ Hs
    bootstrapRestartContract: □ ∀ σ Hs i L D M, (pure premise unchanged) … {{ … srvFilesCH cfg.DataDir' id σ Hs D }}
      bootstrap cfg {{ err ≠ nil ∨ bootOkR … σ Hs i L D M b }}
    bootstrapCrashContract: both cases ∀ Hs, srvFilesCH … Hs in the pre, bootOkR … σ Hs … in the post;
      case 1's premise gains `uint.nat i ≤ σ.commit` (F2)
    bootstrapAtR … σ i L D M := □ ∀ Hs, (the same at Hs)

| Condition | Done | Where |
|---|---|---|
| F1 (required): commit-le in the pre | `walCommitLeFrom walFresh Hs` is a conjunct of `walFilesC` (so of `srvFilesCH`, the contracts' pre); not in the post | `storage/WalRecsCrash.lean` (`walFilesC`) |
| F1 at the crash callers | discharged from `histReadsK_commitLe` (B2's lemma, cherry-picked: its 9 lines) + `walCommitLeFrom_take`: `rnDurK_crash.law`'s callback now receives the prefix's commit-le; `walFilesC_crash`/`walHistH_crash` take it | `InvWalCrashPure.lean`, `InvWalCrash.lean` (law), `InvWalCrashLaws.lean` (proof), `WalRecsH.lean`, `MemberCrash.lean` |
| F1 at the graceful callers | **WIP `sorry`** in `walFiles_walFilesC`: this branch's `walFiles` predates walcommitle and has no commit-le; lean's `walFiles` has it (`4bea9d7a8d`), so merging lean (B2's port, `910aeeb5ed`) discharges it | `WalRecsCrash.lean` |
| F2 | applies: `bootstrapCrashContract`'s post is `bootOkR`, which takes the new slot. Excluded (preferred): case 1 asks `i ≤ σ.commit` (its only use, `bootstrapAtR_of_crash`, already had it). Case 2 (`.snap.db`) needs nothing: its backend is at `j = σ.b ≤ σ.commit`, so `catchUpWithBackend` returns at once | `InvCrashImage.lean` (premise + docstring) |
| Hardening: `bootLen ≤ σ.commit` | already implied, nothing added: the graceful contract has `γ.cl.bootLen ≤ i ≤ σ.commit`; the crash contract has `γ.cl.bootLen ≤ σ.commit` in both cases (C-I2). Non-empty bootstrap log from the deployment premises (`ps ≠ []`) | docstrings of `bootstrapRestartContract` |
| Hardening: purge note | `walFilesC`'s docstring: no constraint on the purge position, fine only while `MaxWALFiles = 0` (`srvMonitorsOff`) | `WalRecsCrash.lean` |
| Go test of the counterexample | `TestReviewCounterexampleF1`: the history, Go's read (ValidSnapshotEntries + Open + ReadAll, `bootstrap`'s read path, not the whole `bootstrap`) gives base 4, commit 4, entries [5 6]; a Go model of `walCommitLeFrom walFresh` (eager `walSaveSnap`) rejects the history, admits the other tests' | `examples/axiomcx/row3reader/row3reader_test.go` (passes) |

Plumbing done: `wal.restartOk_facts`/`_startK` restated over `Hs`; `wal.restartOk_start` (unused, eager fold)
deleted; `NewServerR`, `StopShutdown`, `NewServerRAt`, `MemberCrash` threaded.

**Second WIP `sorry`** (packet items 2-3): `wal.restartOk_startRK` (`InvWalCrashSteps.lean`) needs
`walIdxLe (2^61-1) Hs` (item 2: the image must carry it of the same `Hs`) and `HistReads σ Hs` (item 3: false
with a dangling record; the reader invariant, the next session's).

Axioms/premises whose pre/post text changed vs the held branch (`beaf83ccb8`):
- `bootstrap.wp_proofRestart` (via `bootstrapRestartContract`): pre `srvFilesC σ` → `srvFilesCH σ Hs`, adding
  `walCommitLeFrom walFresh Hs` (stronger pre: F1) and naming the history; post `wal.restartOk`: eager fold
  → `walRead Hs` (replaced), `walIdxLe`/`walCommitLeFrom` dropped (weaker), history = pre's `Hs` (stronger).
- `bootstrapCrashContract` (premise of `NewServer.specC`; the C-I2 statement `bootstrapCrashContract.law`):
  the same; case 1 also `i ≤ σ.commit` (stronger pre: F2).
- No other axiom, statement or premise changed. Internal lemma statements changed: `walFilesC_crash`,
  `walHistH_crash`, `walFiles_walFilesC`, `rnDurK_crash.law` (callback gets commit-le), `memberDur_crash`,
  `crashImage_of`, `wal.restartOk_*`, `bootstrapAtR`.

Build: **not run**. fk-lean2 (28 GB free) and fk-lean1 (37 GB) cannot seed a new worktree (65 GB needed);
this worktree has no `.lake`. `etc/tcb-report.py --check` not run (needs the build). Expected: two new
`sorry`s (the WIP ones above) in the crash/restart roots.

**Handoff** (R3-3 stopped at its context budget): (1) build the cone — targets
`Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerR`, `….StopShutdown`, `….NewServerCrash`,
`….InvWalCrashLaws`, `Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberCrash` — on a host
with a crash-line worktree or room to seed; fix what breaks (unchecked: `StopShutdown`'s `Hfc`, the
`ihave … $$ %Hs` in `NewServerR`, `iframe` of `∃ Hs` goals); (2) merge lean (B2's resolutions) to
discharge the `walFiles_walFilesC` sorry; (3) items 2-3 for `restartOk_startRK`.

## R3-4 (2026-11-28): integration on int-b2-fix

Branch `row3-integ/2026-11-28`, off `int-b2-fix/2026-11-28` @ `3ce80bc0c6`, merging `row3-reader/2026-11-28` @
`8c61990f29`. The merge base is the held line itself (`beaf83ccb8`), so git saw int-b2-fix's hold commit
`6012b741b4` ("land without the crash restart part": `srvFilesC` back to `srvFiles`, the crash files deleted)
as int-b2-fix's change and would have kept it wherever row 3 did not touch a file. Row 3's approval is the
condition the hold waited for, so the hold is undone; every later int-b2-fix change is kept.

### Conflicts and how they were resolved

| File | Conflict | Resolution |
|---|---|---|
| 16 files `6012b741b4` deleted or edited that row 3 left as on the held line (`NewServerCrash` Spec/Proof, `CrashInterim`, `SrvKeep`, `SrvCrash`, dist `NewServerCDist` Spec/Proof, `ServeDistR`, `dist/crash/{BackendImage,MemberBoot,MemberCrashBoot,MemberGen}`, `etc/{bounds-allow,mode-allow,mode-baseline}.txt`) | none (git kept the hold) | `6012b741b4` reverse-applied: the held line's text back. No later int-b2-fix commit touched them |
| `etc/dist-axiom-diff-allow.txt` | hold removed the `NewServerC_dist`/`Serve_distR` entries; int-b2-fix later appended lines | both: the held entries restored after int-b2-fix's |
| `dist/crash/MemberCrash.lean`, `InvCrashImage.lean` | modify (row 3) / delete (hold) | row 3's version |
| `StopShutdown.lean` | hold's `srvFiles` vs row 3's `srvFilesCH` | row 3's (no int-b2-fix change after the hold) |
| `InvRestart.lean` | hold's `srvFiles` contract vs row 3's `srvFilesCH`/`srvFilesC` | row 3's file, plus int-b2-fix's later changes (walcommitle's docstring of `srvFiles`; `kvFold` in an unfold, nomode N1b-2) |
| `NewServerR.lean` | the same | row 3's file plus int-b2-fix's later change (`kvModel_offM`, nomode N1b-2) |
| `NewServerRAt.lean` | the hold's removal of the crash parts | row 3's file plus INT-2's `walReadFacts σ` premise of `bootstrapAtR` (`8ca88f0eac`); INT-1's removal of `bootstrapCrashContract_persistent` (`5a3f3695fb`, dead after the hold) **not** taken: the contract is back |
| `WalApi.lean` | int-b2-fix's B2 edit of `wal.restartOk_start` (commit-le from the slot) vs row 3's deletion of it | row 3's: deleted (no user; row 3's post has no eager fold) |
| `WalRecsCrash.lean` | `walFiles_walFilesC`'s pure step: B2's (no `Hs`) vs row 3's (`Hs`, F1 `sorry`) | row 3's statement; **F1 discharged** from `walFiles`' `walCommitLeFrom walFresh (walSrvHist d.H)` (walcommitle): `⟨rfl, hf.1, hf.2.2.2.2.2, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1⟩`; the WIP note dropped |

### Later fixes on the branch (commit `60eb1a172b`, WIP)

- **The dist crash line stays held.** Its modules (`dist/NewServerCDist` Spec/Proof, `dist/ServeDistR`,
  `dist/crash/*`) import modules int-b2-fix's `f231e96e7a` dropped with their unreached interim axioms
  (backend `CrashInterim` C-I1 `dbCrash*`, the `Serve_distR` spec) and carry the axiom `NewServerC_dist`
  that `6012b741b4` dropped. None is in row 3's approved text, so they are not restored (the server-level
  crash part is: `NewServerCrash`, `CrashInterim`, `InvCrashImage`, `SrvKeep`, `SrvCrash`). The etc lists keep
  `NewServerCrash`'s entries only; `etc/dist-axiom-diff-allow.txt` is int-b2-fix's. The row-3 `MemberCrash.lean`
  (the F1 crash-caller discharge in the dist file) is still on `row3-reader/2026-11-28`.
- `NewServerRAt`: `bootstrapAtR_of_crash`'s premise tuple (INT-2's `walReadFacts σ` in `bootstrapAtR`);
  `wal.stopImage_intro`'s `walReadFacts` argument in `srvCrashImageAt_disk`.
- Patch `.orig` files committed by mistake in the merge commit, removed.

### A-1 (the int2 joint review's A4, coordinator 2026-11-28): applied, one WIP `sorry`

Premise `uint.nat i = 0 ∨ σ.hs.Term' ≠ W64 0` added to `bootstrapRestartContract` (`InvRestart.lean`, so the
axiom `bootstrap.wp_proofRestart`'s pre: stronger, claims less), `bootstrapAtR` (`NewServerRAt.lean`), and both
cases of `bootstrapCrashContract` (`InvCrashImage.lean`; case 2 at its index `j`; the same `bootOkR` post, so the
same unsoundness). `bootstrapAtR_of_restart`/`_of_crash` pass it through. **WIP `sorry`** at the caller,
`NewServerR.lean` (`Hterm`, in `NewServer.wp_proofR`'s use of `bootstrapAtR`). Missing: the stop image
(`wal.stopImage`, and the crash image's `wal.crashImageR`) does not carry raft's `TermPos` of the saved hard
state (`1 ≤ σ.hs.Commit' → 1 ≤ σ.hs.Term'`: `ownRaftGhost_termPos`, `rnHsC`'s F2' at the last `Save`), nor
`σ.commit = uint.nat σ.hs.Commit'` with it. With both, `i ≤ σ.commit` gives the premise. To do: add the fact to
the two sealed images (internal, no trusted text) and prove it at `StopShutdown` and at the crash image.

### Other conditions

- `bootLen ≤ σ.commit`: nothing added (already implied, R3-3's table). Purge note and F2: as in R3-3's table, in the
  merged text unchanged.

### Build and tcb

- Full build (all default targets) on fk-lean2, `60eb1a172b`: **green** (exit 0, 6171 s). Project `sorry`s
  warned: `InvWalCrashSteps.lean:677` (`restartOk_startRK`, items 2-3, R3-3's WIP), `NewServerR.lean:105`
  (A-1's WIP), `NewServerCrash.lean:54` (the held line's labeled WIP, not linked), and `MemstorageApi` (main and
  RaftNoAx, pre-existing).
- `etc/tcb-report.py --check` (+ the etcd collections, `/shared/tmp/r3-4/rtcb.sh`): queued on fk-lean2's
  build lock behind another session's build; the job was killed (exit 144) before it got the lock: **no result**. Expected differences:
  the two WIP `sorry`s above in the restart roots; `bootstrap.wp_proofRestart`'s text.
- Not done: the axiom-text list and the TopLevel vocab diff vs int-b2-fix (`etc/theorem-tcb.py`, method
  `/shared/tmp/int-2/delta/`). Known axiom text changes vs int-b2-fix: `bootstrap.wp_proofRestart`
  (via `bootstrapRestartContract`): pre `srvFiles σ` → `srvFilesCH σ Hs` (+F1 commit-le, history named) and
  +A-1 (stronger pre); post `wal.restartOk` eager fold → `walRead Hs`, idxLe/commit-le dropped, history = pre's.

### Handoff (R3-4 stopped at its context budget)

1. Rerun `/shared/tmp/r3-4/rtcb.sh` on fk-lean2 (the worktree `wt/row3-integ/2026-11-28` is built at
   `60eb1a172b`), update the baselines only if the coordinator approves the two WIP `sorry`s.
2. A-1's `sorry`: the stop/crash images carry `TermPos` of `σ.hs` (above).
3. Items 2-3 (`restartOk_startRK`): item 2 needs `walIdxLe` of the images' `Hs` (from `HistOkK`, through
   `rnWalClosedW`/`srvFilesC`, internal); item 3 is the invariant generalization (several sessions).
4. The axiom and vocab lists (step 6 of R3-4's brief) and `/shared/tmp/r3-4/post.md`.

## R3-5 (2026-11-28): A-1 discharged; build green; tcb

- **A-1's `sorry` discharged** (`83ac40e4fd`) at `NewServer.wp_proofR`, with no image or trusted-text change.
  - New raft lemma `raftState_termPos` (`raft/v3/DurableLogView.lean`; it rode in R3-4's notes commit `99d60a1cd4`, because this worktree is shared): `raftState γ id S ⊢ raftState γ id S ∗ ⌜1 ≤ uint.Z S.commit → 1 ≤ uint.Z S.term⌝`, given `0 < γ.bootLen`, from `durPers` and `termPos_of_full`.
  - The caller adds `StorageHolds` (`σ.hs.Term' = S.term`, `σ.commit ≤ S.commit`), `i ≤ σ.commit` and `srvRaftLogInv_bootLen_pos`.
  - The crash contract's A-1 cases have no linked caller (`NewServerCrash` is not linked).
- **Build** of `83ac40e4fd` on fk-lean2 (all default targets): green.
- **`etc/tcb-report.py --check`**: one difference, `sorry wal.restartOk_startRK` (items 2–3).
  - `etcd-dist`, `etcd-dist-lease` and `putget-dist` pass. `etcd-all-single-process` and `server` fail on that `sorry`.
  - Baselines are not updated.
- **Axiom and vocabulary lists**: `/shared/tmp/r3-4/post.md`. In short, only `bootstrap.wp_proofRestart` (via the contract) and `srvDiskImageAt` (`srvFiles` becomes `srvFilesC`) change. No TopLevel statement's premise vocabulary changes; the axiom vocabulary of `etcd_safe_nocrash`, `etcd_kv_safe_nocrash` and `putget_safe` changes. Method: `/shared/tmp/r3-5/delta/` (the base tree is a detached worktree, `/shared/tmp/r3-5/base-wt`).
- **Handoff:**
  1. Items 2–3 (`wal.restartOk_startRK`) are open, not started:
     - item 2: `walIdxLe` of `Hs` carried by `walFilesC`/the images from `HistOkK`;
     - item 3: the `HistReads` generalization.
  2. The tcb baselines need the coordinator's approval of that `sorry`.
  3. The post for coordinator-E is `/shared/tmp/r3-4/post.md`, not posted.
  4. Remove `/shared/tmp/r3-5/base-wt` (`git worktree remove`) when the lists are accepted.

## R3-6 (2026-11-28): stopped; items 2–3 need trusted-text changes

No Lean changed and no build was run: the head's Lean is R3-5's `83ac40e4fd`, built green, with tcb showing one
difference, `sorry wal.restartOk_startRK`. The `sorry` stays. Both items it covers need text the
trust base reads, so this needs the coordinator's decision (the brief's stop rule).

- **Item 2 (`walIdxLe (2^61-1) Hs`) cannot be derived from what the restart holds.** `wal.restartOk`'s
  post (row 3's text) gives `walRead Hs = some σ`, every record synced, and `walCommitLeFrom walFresh Hs` (F1), with
  no index bound. `walFilesC` (`WalRecsCrash.lean:79`) and `walFiles` (`WalRecs.lean:243`) carry none either.
  The overwritten and dangling records of `Hs` are known only through these files predicates. **Needed:** an
  F1-like conjunct `walIdxLe (2 ^ 61 - 1) Hs` in `walFilesC`'s pure row. It is trusted text: `srvFilesCH`, so
  `bootstrap.wp_proofRestart`'s pre and `srvDiskImageAt`. The pre gets stronger and the axiom weaker; the vocabulary
  is the same as F1's. The discharges are internal:
  - crash: `walFilesC_crash` takes it as a premise, from the invariant's `HistReadOk` (its first conjunct) with
    `walIdxLe_take` at the prefix `j`. Callers in `SrvCrash.lean`, `WalRecsH.lean`.
  - stop: `walFiles_walFilesC` takes it. The stop gets it either from `walFiles` (another conjunct, also trusted
    text, since `walFiles` is lean's) or from `rnWalClosedW` (internal, `InvRaftNode.lean:2404`), with the history
    named, from the durability invariant at `Close`.
  - `wal.restartOk_startRK` then reads it before the call (`NewServerR.lean:380`: extract the pure fact from
    `srvFilesCH` before `bootstrap` consumes it, and pass it in). Estimate: one session, ~100 lines.
- **Item 3 (`HistReads σ Hs`) is false** with a dangling snapshot record (packet, "What downstream needs").
  The fix is the invariant's generalization (`recsAt`/`HistReadsK`/`CertBaseK` over every dangling record;
  2-4 sessions, as estimated there). Its part (a), the dangling records' certificates (`walOpCert`:
  `snapshotValid`, the `.snap.db` durable in `sd`) carried across the restart, is also trusted text: the image
  (`srvDiskImageAt`/`srvFilesC`, or `bootstrapCrashContract`) must carry them, since only the old generation's
  invariant holds them. Part (b), `ImgOk` of a read revived from a dangling snapshot, is the risk.
  - Alternative to decide first: a weaker handover. Keep `HistReads` only up to the first dangling record's
    index, and make the invariant's next `Save` past it impossible to observe. This is not checked; it needs
    the same certificates.
- **Asks for the coordinator:** (1) approve item 2's `walFilesC` conjunct, and say whether `walFiles` also gets
  it or the stop takes it from `rnWalClosedW`; (2) approve the tcb baselines with the one `sorry` meanwhile, or
  hold; (3) staff item 3, with (a)'s image change.
- `/shared/tmp/r3-5/base-wt` is kept: the vocabulary lists in `/shared/tmp/r3-4/post.md` change if (1) lands.

## R3-7 (2026-11-28): item 2 in Lean; item 3 designed

### Coordinator decisions (etcd-grove-03, 2026-11-28)

- **Item 2 approved on the branch:** the conjunct `walIdxLe (2 ^ 61 - 1) Hs` in `walFilesC`'s pure row. It
  strengthens `bootstrap.wp_proofRestart`'s pre (the axiom assumes less) and adds no vocabulary. The stop
  side goes through `rnWalClosedW` (internal), **not** `walFiles`; the crash side from the invariant. It goes
  to coordinator-E in the row-3 confirmation as a change to the approved text (the table below).
- **Baselines held:** no baseline update with the `sorry`; row 3 is not queued for landing until item 3 closes.
- **Item 3:** design only in this session (below).

### The conditions, with item 2

| Condition | Where | Text | Direction | State |
|---|---|---|---|---|
| F1 (commit-le) | `walFilesC` (`storage/WalRecsCrash.lean`), so `srvFilesCH`, the restart contract's pre, `srvDiskImageAt` | `walCommitLeFrom walFresh Hs` | pre stronger | discharged (stop: `walFilesAt`'s; crash: premise of `walFilesC_crash`) |
| A-1 | `bootstrapRestartContract`, `bootstrapAtR`, `bootstrapCrashContract` | `uint.nat i = 0 ∨ σ.hs.Term' ≠ W64 0` | pre stronger | discharged (R3-5) |
| **Item 2 (new)** | `walFilesC`'s pure row, beside F1 (same places as F1) | `walIdxLe (2 ^ 61 - 1) Hs` | pre stronger (axiom claims less); no new vocabulary (`walIdxLe` was already in `rnRestartWal`) | discharged: stop via `rnWalClosedW`; crash as a premise of `walFilesC_crash`/`walHistH_crash` (no linked caller: the crash image is not linked); used by `wal.restartOk_startRK` |

### Item 2: what changed (internal unless said)

- `walFilesC` (trusted text): `… ∧ walCommitLeFrom walFresh Hs ∧ walIdxLe (2 ^ 61 - 1) Hs ∧ d.metadata = …`.
- New `walFilesAt a id cid σ Hs sized` (`WalRecsCrash.lean`, sealed): `walFiles` with its history named
  (`walSrvHist d.H = Hs`, the reader's `walRead Hs = some σ`, commit-le). Lemmas `walFilesAt_readShape`,
  `walFilesAt_walFilesC` (takes `walIdxLe … Hs`), `walFilesC_idxLe`; `walFiles_walFilesC` and
  `srvFiles_srvFilesC` (unused) are gone (`walFiles` does not name its history).
- `Close`'s clause of `isWalStorage` (`WalApi.lean`, internal: proved by `walClose_law`): pre
  `walHistH h Hs sized ∗ ⌜walFoldChkFrom walFresh Hs = some σ ∧ walCommitLeFrom walFresh Hs ∧ σ.b ≤ σ.commit⌝`
  (was `walRecs h σ sized ∗ ⌜σ.b ≤ σ.commit⌝`), post `walFilesAt … σ Hs sized` (was `walFiles`); new
  `walHistH_closeAU` (`WalRecsH.lean`, `walRecs_closeAU` at the history).
- `rnDurK_take.law` gives `walHistH h Hs true` with the fold, the commit-le and `walIdxLe` (the invariant's
  `HistReadOk`), in place of `walRecs h σ true`.
- `rnWalClosedW γ σ := ∃ cid Hs, walFilesAt … σ Hs true ∗ ⌜walIdxLe (2 ^ 61 - 1) Hs⌝` (`InvRaftNode.lean`);
  `raftNode.onStop` builds it, `StopShutdown` turns it into the image's `walFilesC`.
- `wal.restartOk_startRK` takes `hidx` (its `sorry` for it is gone); `NewServer.wp_proofR` reads it off the
  image's files (`srvFilesCH_idxLe`) before `bootstrap` consumes them.
- `walFilesC_crash`/`walHistH_crash`: the crash prefix's `walIdxLe` is a premise, which the invariant's
  `HistReadOk` gives with `walIdxLe_take`.

The `sorry` of `wal.restartOk_startRK` is now item 3's alone (`hrd : HistReads σ Hs`).

### Item 3 design (for coordinator-E)

**(a) Why `HistReads σ Hs` is false.** `HistReads σ Hs` says: at every commit `c` at or above the history's last
saved commit, the restart's read `walReadAt Hs c` (the snapshot records above `c` dropped, `walKeep c`, the rest
folded) is `σ`. Concrete Go run (`examples/axiomcx/row3reader/`, `TestSnapBeforeSaveCrash` then
`TestDanglingSnapRevived`, passing at the examples' pin):

1. A follower saves `Save(hs{T1, commit 5}, entries 1..5)` and `SaveSnapshot(3)` (its own snapshot).
2. It receives `MsgSnap` at index 10. `raftNode` writes `SaveSnap(10)`: the `.snap.db`, then the WAL record, synced
   (`wal.go:1423`). This comes before `Save(hs{commit 10}, …)` (`raft.go:266-291`).
3. It is killed (`kill -9`; in the test, `os.Exit` of the writer child) between the two. The crash prefix is
   `Hs = [save(C5, 1..5), snap 3, snap 10]`.
4. The restart reads at the last saved commit, 5. `ValidSnapshotEntries` drops record 10, so
   `σ = walRead Hs` = base 3, entries `[4 5]`, commit 5 (what `bootstrap` returns, by the test).
5. `HistReads σ Hs` fails at `c = 10`: `walReadAt Hs 10` keeps record 10, giving base 10 and no entries, `≠ σ`.
6. This is real behavior, not only a fact about the model. The restarted member appends
   `Save(hs{commit 12}, 6..12)`, and its next restart reads base 10, entries `[11 12]`: the dangling record is
   revived. The invariant the restart allocates (`rnDurBodyK`'s `HistReadsK (v, none) σ Hs`) predicts base 3,
   entries `4..12`, which is wrong.

   The state is not reachable on lean's graceful-only line: `rnDurK_take.law` needs `v.pend = none`, so a stop
   never closes between `SaveSnap` and `Save`. A restarted generation does inherit a dangling record from a
   crash, though, and can then stop gracefully with it. So the stop image needs the same treatment as the crash
   image.

**What the proof needs.** The invariant generalizes its one pending received snapshot (`recsAt`, `HistReadsK`,
`CertBaseK`) to the history's dangling snapshot records, those above its last saved commit: the read at `c`
revives those `≤ c`. Each revived read must be an image raft accepts (`ImgOk`). That needs the record's snapshot
to be committed in the cluster: `snapshotValid cl (SnapshotM.mk [] m)`, the certificate `walOpCert` carries. The
old generation's invariant holds the certificate (`walHistCertsK`); a restart allocates a new invariant from the
image alone, and since P5-RESTART option (B) the image carries no certificate of the history it restarts from.
So the certificates of the **dangling** records (only those: records at or below the last saved commit are
folded into `σ` or superseded, and `walSnapCert cl σ` covers `σ`'s base) must cross the restart in the image.

**(b) The trusted-text change (proposed).** One new definition, and one conjunct in each of the two image
predicates, next to the files and outside the axiom's pre:

```lean
/-- **The history's dangling snapshot records are committed snapshots** (persistent): every snapshot record
of `Hs` above its last saved commit, which a restart's read drops now and a later commit's read revives
(`walKeep`), is a valid snapshot of the cluster `cl` (`walOpCert`'s `snapshotValid`). -/
def walDanglingValid (cl : Cluster) (Hs : WalHist) : IProp GF :=
  iprop(□ ∀ (m : SnapshotMetadataM) (al : Bool),
    ⌜WalOpG.snap m al ∈ Hs ∧ uint.nat (walLastHS Hs).Commit' < uint.nat m.Index'⌝ -∗
      snapshotValid cl (SnapshotM.mk [] m))
```

- `srvDiskImageAt` (`InvRestart.lean`): `srvFilesC dd id σ D` becomes
  `(∃ Hs, srvFilesCH dd id σ Hs D ∗ walDanglingValid γ.cl Hs)`.
- The crash image, at its `srvFilesCH … Hs …` (`InvCrashImage.lean`, `bootstrapCrashContract`'s callers and
  the crash image predicate): `∗ walDanglingValid γ.cl Hs` at the same `Hs`.
- **Directions.**
  - No axiom's own text changes. `bootstrap.wp_proofRestart`'s pre stays `srvFilesCH …` (`bootstrap` reads
    no certificate), and `bootstrapCrashContract`'s triple is unchanged.
  - `srvDiskImageAt` and the crash image get **stronger**. The stop and the crash must prove more: the take
    law gives the certificates from the invariant. The restart may use more.
  - In the TopLevel TCBs this is a vocabulary change of `srvDiskImageAt`. It adds `walDanglingValid`, built
    from `snapshotValid`, `walLastHS` and `walKeep`'s threshold, all already in the trust base's vocabulary.
- **`.snap.db` durability (`sd`).** The linked restart has `sd = fun _ => True` (T6 open), so the conjunct
  needs no `sd`. Once T6 lands, the fact is R3-2's: "`S.snap.db` exists or the durable `ci ≥ S`", per dangling
  record. It joins the same conjunct, over the snapshot directory's invariant that the image already names
  (`snapDirInvH`).

**(c) Alternatives that avoid trusted text: none found.**
- *Weaken the consumer* (keep `HistReads` only up to the first dangling index, and make a `Save` past it
  unobservable): fails. Raft does commit past it (step 6 above, which Go does). The invariant then has to show
  the revived read's base `m` committed, and only the certificate gives that.
- *Re-derive the certificate after the restart* (from raft's cluster invariant, persistent across the
  member's crash): raft knows index 10 is committed, but not that the WAL's record `m` (its term, its
  conf state) is that snapshot. The link between `Hs`'s records and cluster facts is a ghost fact of the
  dead generation. Only the image crosses the restart, so the link must be stated there.
- *Put it inside an existing image component instead of a new conjunct:*
  - In `srvFilesCH`: that changes the axiom's pre (stronger, so the axiom claims less) for a fact `bootstrap`
    does not use. Rejected: it puts a cluster-level ghost fact in a file predicate.
  - In `snapDirInvH`'s body: still trusted vocabulary, and it would need `Hs`.

  The new conjunct is the smallest form.
- *Discharge the certificates from the invariant without generalizing it*: possible only for the stop/crash
  producers. The restart's allocation still needs `HistReadsK` over dangling records, so the generalization is
  needed either way.

**Internal work (no further trusted text).**
1. The invariant body gains `walDanglingValid cl Hs` and generalizes `recsAt`/`HistReadsK`/`CertBaseK` from one
   pending snapshot to the history's dangling records (`HistReads σ Hs` becomes "the read at `c` is `σ` with the
   dangling records `≤ c` applied in history order"). This means re-proving each law: save, saveSnap,
   commit-only enter, crash, take, alloc.
2. `ImgOk` of a revived read, from its record's `snapshotValid` and the restarted committed log (the base's term
   agrees at its index). This is the risk, as R3-6 said; it is the same argument as the pending-snapshot case
   (`recsAt`'s `walSaveSnap`), iterated.
3. Plumbing:
   - the take law and the crash law produce `walDanglingValid` (from the body);
   - `StopShutdown` and the crash image put it in the image;
   - `NewServer.wp_proofR` reads it and passes it to `rnRestartWal`'s allocation;
   - `rnRestartWal`'s `HistReads` becomes the generalized form;
   - `wal.restartOk_startRK`'s `hrd` is discharged, and the last `sorry` goes.

**(d) Estimate.** 3–4 sessions:
- (1) 1–2 sessions;
- (2) 1 session (the risk);
- (3) 0.5 session, plus a full build and tcb.

The trusted text in (b) can be confirmed first, independently: it is about 15 lines.

### Build and handoff (R3-7 stopped at the coordinator's context stop)

- **Targeted build** on fk-lean2 of `752908e053` (the Lean of item 2): `etcdserver.NewServerR`, `StopShutdown`, `raftNode__onStop`,
  `InvWalCrashSteps`, `RnNewStorage`, `storage.WalRecsH` and their cones: **green** (exit 0, 246 s; log
  `/shared/tmp/r3-7-b3.log`). **No full build and no tcb run** (the coordinator stopped the session first).
- Handoff:
  1. Run the full build (all default targets) on fk-lean2 (`wt/row3-integ/2026-11-28`), then `/shared/tmp/r3-4/rtcb.sh`.
     Expect the one `sorry wal.restartOk_startRK`, now item 3's only. Baselines stay held.
  2. Untouched modules that might break: anything else that unfolds `rnWalClosedW` or calls `walClose_spec`
     (grep found none) or `walFilesC_crash`/`walHistH_crash` (no proof callers).
  3. Item 3 waits on coordinator-E's answer to the "Item 3 design" text (b). The post is
     `/shared/tmp/r3-4/post.md` (updated, not posted).
  4. `/shared/tmp/r3-5/base-wt` is still kept. The vocabulary lists in the post do not yet include item 2:
     no new names, and `walFilesC`'s text changes.

## R3-8 (2026-11-28): item 3, the conjunct and its producers

### Approval (coordinator-E, #50 22:57:17Z)

Item 3's persistent `walDanglingValid cl Hs` conjunct in `srvDiskImageAt` and the crash image
(`srvCrashImageAt`) is **approved**, on three conditions:

1. one short definition whose docstring says exactly: "every snapshot record above the last saved commit is a
   valid snapshot of the cluster";
2. row 3's fresh re-review checks that every producer (graceful stop, crash from the invariant) can supply it
   in Go terms: the producer argument is below;
3. it goes on Upamanyu's list for the final low-level crash review (the trust list below).

### Trust list for the final low-level crash review (Upamanyu)

- `walDanglingValid` (`InvWalCrash.lean`), new vocabulary of `srvDiskImageAt` and `srvCrashImageAt` (their
  conjunct `∃ Hs, srvFilesCH dd id σ Hs D ∗ walDanglingValid γ.cl Hs`, in place of `srvFilesC dd id σ D`).
  No axiom's text changes; `bootstrap`'s contracts still take `srvFilesCH` alone.

### The producer argument, in Go terms

A snapshot record is written to the WAL only by `SaveSnap` (`wal.go:1423`), which `raftNode` calls for a
snapshot raft handed it in a `Ready`: a received `MsgSnap` (`raft.go:266-291`) or its own snapshot
(`SaveSnapshot` after `CreateSnapshot`). Either is a snapshot of committed state: raft hands a snapshot it
accepted from a leader whose snapshot is of its committed log, and a member's own snapshot is of its applied
(so committed) index. In the proof this is `walOpCert`'s `snapshotValid`, which the `SaveSnap` laws require
(`rnDurK_saveSnap.law`, `rnDurK_ownSnap.law`) and the invariant keeps for every record it appended
(`walHistCertsK`'s `walHistCerts (Hs.drop k)`). A restarted generation did not append the records of the
history it restarted from (`Hs.take k`); for those the invariant keeps `walDanglingValid` of that history,
from the image it restarted from (`rnRestartWal`, given by `NewServerR` from `srvDiskImageAt`). So the
invariant knows every record of the history is a valid snapshot, except the restarted history's records at
or below its last saved commit, which are not dangling there, nor in any later prefix (the last saved commit
never decreases: `CertBaseK`'s third conjunct).

- **Graceful stop.** `raftNode.onStop` takes the history from the invariant (`rnDurK_take.law`, which now
  also gives `walDanglingValid γn.cl Hs`, by `walHistCertsK_dangling_all`), closes the WAL at that history
  and keeps both in `rnWalClosedW`; `StopShutdown` puts them in the image.
- **Crash.** The WAL's crash leaves a complete prefix `Hs.take j`, `n ≤ j ≤ |Hs|`; its dangling records are
  either in `Hs.take k` (dangling there too, since `k ≤ n ≤ j` and the commit is monotone) or appended after
  `k` (certified): `walHistCertsK_dangling`. `rnDurK_crash.law`'s post now carries
  `walDanglingValid γn.cl Hc` at the crashed prefix `Hc`. (No linked producer of `srvCrashImageAt` yet: the
  crash image is not linked, as before.)

### Build and handoff (R3-8 stopped at the coordinator's context stop)

- Done (commit `808036b3de`, plus the docstring commit after it): `walDanglingValid` (`InvWalCrash.lean`; its
  docstring is exactly the approved sentence, provenance in a `--` comment above it), the conjunct in
  `srvDiskImageAt` and `srvCrashImageAt`, `walHistCertsK` keeping `walDanglingValid cl (Hs.take k)`,
  `walHistCertsK_dangling`/`_dangling_all`/`walDanglingValid_nil` (`InvWalCrashLaws.lean`), the take and
  crash laws' posts, `rnWalClosedW`, `rnRestartWal cl h σ` (a new `cl` argument, carrying it),
  `wal.restartOk_startRK` taking it, and the plumbing (`raftNode.onStop`, `StopShutdown`, `NewServerR`,
  `srvFilesCH_dataDir_len` in place of `srvFilesC_dataDir_len`, `NodeStart`, `InvNodeStart`, `newRaftNode`).
  No new `sorry`; the one `sorry` is still `wal.restartOk_startRK`'s `hrd` (step 3).
- **Targeted build of `808036b3de` on fk-lean2: FAILED** (log `/shared/tmp/r3-8-b1.log`), at the first module
  of the cone, unfixed:
  `InvWalCrashLaws.lean:143:2: iframe: cannot frame iprop(walHistCerts cl sd (List.drop k Hs) ∗ walDanglingValid cl (List.take k Hs))`.
  The fix: in `walHistCertsK_snapCert` (line 140) the pattern `⟨%σ0, %k, %Hb, #Hc0, #Hd0, #Hc⟩` needs the new
  component, `⟨%σ0, %k, %Hb, #Hc0, #Hd0, #Hc, -⟩`. Nothing after `InvWalCrashLaws` was built, so the rest of the
  cone is unchecked: next, fix that line and rebuild the same targets (`NewServerR`, `StopShutdown`,
  `raftNode__onStop`, `InvWalCrashSteps`, `InvWalCrashLaws`, `bootstrappedRaft__newRaftNode`, `NodeStart`,
  `NewServerRAt`, `NewServerCrash`), then the Link and a full build.
- **The branch does not build at this hand-off** (the coordinator's stop came before the fix).
- Step 3 (the consumer: generalize `recsAt`/`HistReadsK`/`CertBaseK` to the dangling records and close
  `hrd`) is not started. Note for it: `walHistCertsK` now also gives `walDanglingValid` of the base history,
  and `rnRestartWal` carries it into `rnRestartAllocK_law_holds`.

## R3-9 (2026-11-28): R3-8's fix built; step 3 refined, not started in Lean

### Build

- R3-8's fix applied (`InvWalCrashLaws.lean:140`, `walHistCertsK_snapCert`'s pattern takes the new component,
  `#Hc, -⟩`): commit `e75fffdb06`, pushed.
- fk-lean2, `wt/row3-integ/2026-11-28`: R3-8's nine targets built (exit 0, log `/shared/tmp/r3-9-b1.log`), then
  every leaf importer of `InvWalCrash`/`InvRestart`/`InvCrashImage` (`etc/importers.py --leaves`, the `notes.*`
  modules left out: 48 targets, every `Link`/`Results`/`TopLevelRobustness` above the change; exit 0, 14569
  jobs, log `/shared/tmp/r3-9-b2.log`). **The branch builds at `e75fffdb06`.** No full `lake build`, gates or
  tcb run yet; the one item-3 `sorry` is still `wal.restartOk_startRK`'s `hrd`.

### Step 3: the design's formula is too strong; what the invariant should say instead

The design (above, "Internal work" 1) says the generalized `HistReads σ Hs` is "the read at `c` is `σ` with the
dangling records `≤ c` applied in history order". Read as `walReadAt Hs c = some (foldl walSaveSnap σ (dangling
records ≤ c))`, it is **false** of reachable histories. Example (a restarted generation, last saved commit 7):

`Hs = [save(C5, 1..5), snap 3, snap 10, save(C7, 6..12)]` (the restart read commit 5 with `snap 10` dangling;
then a new leader whose own commit index still lags, 7, sends `MsgApp 6..12` with commit 7: a leader's commit
can be below an index committed in the cluster until it commits an entry of its term).
- `walReadAt Hs 12` (keeps `snap 10`): base 10, entries `[11 12]`, commit 7 (the snapshot comes before the
  entries; `readEnt` skips those `≤ 10`).
- `walRead Hs` = σ = base 3, entries `4..12`, commit 7; `walSaveSnap σ 10` = base 10, **no entries** (10 is
  above σ's commit 7).

So the read at `c` is not a function of `σ` and the dangling records alone: the order of the later `Save`s
matters. The same goes for the live invariant's exact form: `rnDurK_save.law`'s post takes the new records to
be `walSave (recsOf v σ) hs es`, but after the restart above the next commit-raising `Save` reads
`walSave (walReadAt Hs c') hs es`, which has the revived base. Proposed shape (for the next session to
check before Lean):

1. `HistReadsK` keeps a read per commit instead of `recsAt v σ`:
   `∀ c ≥ last, ∃ τ, walReadAt Hs c = some τ ∧ walCommitLeAt Hs c ∧ RdOk c τ`, where `RdOk` is what a crash
   image and the next `Save` need of a read (its snapshot is `σ0`'s or a record's with `snapshotValid`,
   `SnapFrom`; its entries agree with the committed log; `τ.hs = σ.hs`), not its exact value. At `c = last`
   it is still `walRead Hs = some σ` (`histReadsK_read`).
2. The `Save` law's post records become `walSave τ hs es` for the `τ` of the `Save`'s commit, and `ViewOk v' ·`
   of it is the risk item (2): `StorageHolds v'.S` of a read whose base (10) is above raft's own durable
   snapshot (3). Check `StorageHolds` first: if it ties the records' base to raft's snapshot index, the
   restarted member's records and raft's state genuinely differ and `ViewOk` itself must be loosened (an
   internal predicate, not trusted text).
3. `recsAt`/`pend` stay for the live generation's own pending snapshot (one at a time), now one of the
   records `RdOk` allows.

None of this is in Lean. Effort as R3-7 estimated (1–2 sessions for the laws, 1 for the risk item).

**`StorageHolds` checked (R3-9, for item 2 above).** It is base-loose (`NodeApiVocab.lean:144`): the records'
base may be above raft's (`S.base.index' ≤ σ.base.index'`, with `σ.snap.isSome` when they differ), provided
raft's log has the record's term at the base (`plogTermAt S.base S.ents σ.base.index'`) and the entries are
raft's from there. So `ViewOk` need not be loosened: the revived base needs the term agreement, from the
record's `snapshotValid` and raft's committed log. But a read *before* the `Save` can break
`σ.b ≤ σ.commit` (base 10, commit 7 in the example), so `RdOk` must be stated of the records after the
`Save` that makes the read real (`walSave τ hs es`, commit `≥` the base), not of `τ` itself.

## Item 3 step 3 design (R3-10, 2026-11-28): stopped before Lean, a reachable read failure

### The definitions R3-9's plan leads to

What a `Save` needs is fixed by its producer: `WalSaveStep v v' hs es` (`InvWal.lean:576`) gives, for **every**
`σ` with `ViewOk v σ`, `WalSaveOk (recsOf v σ) es`, `WalSaveCommitLe` and `ViewOk v' (walSave (recsOf v σ) hs es)`.
A revived read `τ` (base `m`, a dangling record) is not `ViewOk v`: before the commit-raising `Save`, raft's durable
log `v.S` need not have `m`'s term at `m.Index` (a restarted member has the log it had before it received `m`,
and a log divergent at `m` is exactly why raft took the snapshot). So `RdOk` has to be stated against raft's
durable state, conditionally:

```lean
-- the dangling records at or below c, where raft's durable log has their term
def MatchDangling (S : RaftState) (Hs : WalHist) (c : Nat) : Prop :=
  ∀ m al, WalOpG.snap m al ∈ Hs → uint.nat (walLastHS Hs).Commit' < uint.nat m.Index' → uint.nat m.Index' ≤ c →
    plogTermAt S.base S.ents m.Index' = some m.Term'
-- a read τ at c, as the next Save needs it (StorageHolds v.S τ without τ.b ≤ τ.commit, its hard state σ's)
def RdOk (S : RaftState) (σ τ : StorContents) : Prop := τ.hs = σ.hs ∧ σ.b ≤ τ.b ∧ StorageHoldsNoCommit S τ
def HistReadsK (v : WalView) (σ : StorContents) (Hs : WalHist) : Prop :=
  ∀ c, uint.nat (walLastHS Hs).Commit' ≤ c →
    ∃ τ, walReadAt Hs c = some τ ∧ walCommitLeAt Hs c ∧ (MatchDangling v.S Hs c → RdOk v.S σ (recsAt' v τ c))
```

and `WalSaveStep` restated over `RdOk`-reads at the `Save`'s commit, with raft's facts giving `MatchDangling v'.S`
at that commit (the record's `snapshotValid` and raft's committed log up to `hs.Commit`). Checked by hand against
R3-9's histories: `[save(C5,1..5), snap 3, snap 10]` (restart; `v.S` = base 3, `[4 5]`, does not match 10: no claim
at `c ≥ 10`, `τ = σ` below; at the `Save(C12, 6..12)` `v'.S` matches 10, read `base 10, []`, `walSave` gives
`base 10, [11 12]` = `v'.S.entsFrom 10`) and `[…, save(C7, 6..12)]` (`τ_12` = `base 10, [11 12]`, `RdOk` holds once
`v.S` matches 10). Both fine.

### Why it stops: the unconditional part (`∃ τ, walReadAt Hs c = some τ`) is false of a reachable history

`HistReadsK` must still say every read above the last commit **succeeds** (`HistOkK`'s crash reads and the next
`Save` need it, and a failed fold never recovers: the fold is sequential). It does not, on this run (terms `t1 < t2`):

1. Follower F, leader L_old (term t1): `Save(hs{t1, C5}, 1..12)`.
2. A majority elects L_new (t2), which commits `10@t2` (F's `10@t1` is divergent) and sends F `MsgSnap(10)`.
   F's `raftNode` writes `SaveSnap(10)` (`.snap`, then the WAL record, synced) and is killed before
   `Save(hs{t2, C10})`. `Hs = [save(C5, 1..12), snap 10]`.
3. F restarts at commit 5 (record 10 dangling): log `1..12@t1`, **term t1** (t2 was never durable).
4. L_old, partitioned from the majority but not from F, is still leader of t1; F accepts its `MsgApp(prev 12)`
   and saves `Save(hs{t1, C5}, 13..14)` (L_old cannot commit past 5).
5. L_new reaches F: conflict at or below 10, `Save(hs{t2, C≥10}, j..15)`, `j ≤ 10`.
6. F restarts. The last commit is `≥ 10`, so record 10 is valid and is the start. The fork's `ReadAll`
   (`server/storage/wal/wal.go:559-560, 637-639` at the fork pin, `.lake/go-src/etcd` `df6af0c36a`): entries
   `1..10` truncate to `[]` (at or below the start), `11 12` → `[11 12]`; record 10, above the commit (5) saved
   before it, clears to `[]`; entry 13: offset `2 > 0` → **`ErrSliceOutOfRange`** (`match` is set, so no fallback).
   `bootstrap` fails (`lg.Fatal`). The model agrees: `walReadAt Hs c` (`c ≥ 10`) is `none` from step 4 on
   (`walSaveSnap` empties the entries, `readEnt` past the end is `none`), so `walRead` of step 5's history is `none`.

Upstream `ReadAll` (no truncation at or below the start, no clear at the start record) reads this history correctly
(`[11'..15']`). The failure comes from the fork's own WAL change that clears the entries at the start snapshot's
record above the commit (the fork's comment at `wal.go:550-554`); it is not an etcd bug, so it goes here, not in `issues/`.

Consequence: no invariant can give `HistOkK` (every crash prefix readable) after step 5, so `rnDurK_save.law` is
unprovable for that `Save`, whatever `RdOk` is. Closing `hrd` needs one of (coordinator's decision, none started):

- **(a) Fork fix** (Go code, then the trusted model `walSaveSnap`/`readEnt` to match, re-checked against Go): e.g.
  `ReadAll` drops an entry past the end instead of failing when the entries were cleared at the start record (those
  entries belong to a log without the snapshot; a commit `≥` the start means a later `Save` overwrote from `≤` the
  start, which truncates). Needs its Go example (step 1–6 as a test, beside `examples/axiomcx/row3reader/`).
- **(b) Accept the restart failure**: the stop/crash images and `HistOkK` allow an unreadable WAL (`walRead = none`,
  the restart exits). Changes trusted text (`srvDiskImageAt`/`srvCrashImageAt` and `bootstrap`'s contract).
- **(c)** keep the dangling record from surviving: `raftNode` order or a WAL-side rule (Go change).

Separately, under (a) or (c) the conditional `RdOk` above is the plan; it needs `WalSaveStep`'s producer re-proved
over `RdOk` reads (the raft side: `MatchDangling v'.S` at the `Save`'s commit from `snapshotValid` and the
committed log), which R3-9's "risk item" estimated at one session.

## R3-10 (2026-11-28): handoff

- Branch `row3-item3-wip/2026-11-28` (off `row3-integ/2026-11-28` @ `422b6c83c1`), worktree
  `/shared/etcd-grove-row3-item3`: this section only, notes. No Lean changed, nothing built (the 48 leaves stand as
  R3-9 built them at `e75fffdb06`); `row3-integ` untouched.
- Stopped by the brief's rule: the step-3 design needs a change beyond the approved `walDanglingValid` conjunct
  (a Go/fork change and its model, or trusted image text), see "Why it stops". `wal.restartOk_startRK`'s `hrd`
  `sorry` stays.

## Fork ReadAll regression (R3-11, 2026-11-28): reproduced; cause `6293455e0`, not 0001–0006

**Reproduced.** `examples/axiomcx/walreadallgap/` (`cd examples && go test ./axiomcx/walreadallgap/ -v`) builds
R3-10's history through the WAL's public API with real crashes (a child process per phase, `os.Exit` without
`Close` after its last synced call), terms t1 = 1, t2 = 2, t3 = 3:

1. `Create`; `Save(hs{t1, C5}, 1..12@t1)`; `SaveSnapshot(10@t2)` (raftNode's `SaveSnap` of L_new's snapshot,
   `raft.go:266-272`); killed before `Save(hs{t2, C5})` (`raft.go:276`; the apply thread is still waiting on
   `notifyc`, so the backend is not replaced and keepfix's boot step does not move the WAL).
2. Restart as `bootstrap` reads (`ValidSnapshotEntries` newest: 0, since 10 > commit 5; `Open`; `ReadAll`: term
   t1, `1..12`); `Save(hs{t1, C5}, 13..14@t1)` (L_old).
3. Restart (`1..14`); `Save(hs{t3, C10}, 10@t2, 11..15@t3)` (the overwrite from 10).
4. `bootstrap`'s read: newest valid snapshot 10@t2, `Open`, `ReadAll`.

`TestReadAllGapAfterReceivedSnapshot` asserts the correct read (commit 10, `11..15@t3`). Results (scratch module
with the etcd modules replaced by checkouts of each revision; raft v3.7.0):

| etcd | `ReadAll` at 10 |
|---|---|
| fork `be2e2542f` (this branch's pin), `df6af0c36` (`lean`'s pin), `8c28a4296` (walfs2 head), `6293455e0` | `ErrSliceOutOfRange` at entry 13@1, `len(ents)` 0: FAIL |
| fork `ab3c28d9a` (parent of `6293455e0`), upstream `f061acd09` (the fork's upstream base), upstream `main` `84a45138f` | term 3, commit 10, `11..15@3`: PASS |

Variant `TestReadAllGapSnapshotResent` (step 3 replaced by L_new sending `MsgSnap(10)` again: `SaveSnapshot(10@t2)`,
`Save(hs{t2, C10})`, no entries; raft's log is the snapshot alone): the fork fails the same way (at entry 13,
before the second record); upstream returns `11..14@t1` above the snapshot at 10@t2, the stale tail of
`nonissues/etcd-wal-stale-entries-above-snapshot.md` that the fork's change was made to fix.

**Raft allows the run.** Step 1: F's log conflicts with `MsgSnap(10@t2)` at 10 and its commit is 5, so raft
restores (`raftLog.restore`) and the Ready carries the snapshot with `hs{t2}`; raftNode saves the snapshot
first. Step 2: the term t2 was only in the unsaved hard state, so F restarts at t1; a `MsgApp` of term t1 equal
to F's term is accepted (`raft.Step`, `m.Term == r.Term`), `prev 12@t1` matches, and L_old cannot commit past 5
(10@t2 is committed, so no t1 entry at 10 can be). Step 3: a leader of t3 whose log still holds 10@t2 (it
compacted less: etcd compacts each member's storage on its own, `SnapshotCatchUpEntries` behind its own
snapshot) gets F's reject with hint `(14, t1)`, `findConflictByTerm` walks down to the last index whose term is
at most t1 (9), and appends `10..15` after `prev 9`; F's `maybeAppend` truncates at the conflict 10, and its
commit is `min(leader commit, 15) ≥ 10`. (L_new itself, its log compacted past 10, would send the snapshot
again: the variant.)

**Cause.** The fork commit `6293455e0` (with `ce3dbc097`, "walsnap", 2026-11-02, branch `goose-lean-walsnap`;
`nonissues/etcd-wal-stale-entries-above-snapshot.md`), on the fork since before the WAL fixes: none of 0001–0006
(`notes/wal-fsext-fork/README.md`) touches `ReadAll`'s fold, and `8c28a4296` fails only because it contains
`6293455e0`. Its clear at the start record (`snap.Index > state.Commit` → `ents = ents[:0]`) is right for raft's
log, but the entry records that follow, until a write at or below the start, belong to the log raft rebuilt
without the snapshot (the restart did not see it), and they continue past the end of the cleared entries. Upstream
has no clear, so it never sees the gap. Recorded as `nonissues/etcd-fork-wal-readall-gap-after-received-snapshot.md`
(fork-only, as `etcd-fork-bootstrap-nil-snapshot-metadata.md`; `blocks-proof: yes`).

**Proposed fork fix** (minimal; keeps `6293455e0`'s purpose: the read is still raft's log, stale entries above a
received snapshot still go). Local commit `fff4e9f06` on `be2e2542f` in `/shared/tmp/r3-11/etcd` (branch
`r3-11-readall-gap`, **not pushed**: the user pushes forks), saved as
`notes/axiom-review/row3-readall-gap-fork-fix.patch`:

```diff
 	var match bool
+	// discarded: the entries were cleared at the start snapshot's record (a received snapshot, above
+	// the commit). Until an entry at or below the start index truncates the log, the entry records
+	// belong to a log without the snapshot (a restart before the hard state after the snapshot was
+	// saved rebuilds raft's log without it), and one past the end of ents is dropped, not an error.
+	var discarded bool
@@
 			if e.GetIndex() <= w.start.GetIndex() {
 				ents = ents[:0]
+				discarded = false
 			}
@@
 				offset := e.GetIndex() - w.start.GetIndex() - 1
+				if offset > uint64(len(ents)) && discarded {
+					w.enti = e.GetIndex()
+					continue
+				}
 				if offset > uint64(len(ents)) {
@@
 				if snap.GetIndex() > state.GetCommit() {
 					ents = ents[:0]
+					discarded = true
 				}
```

With it both tests pass, and so does the WAL package's `-run 'ReadAll|Snapshot|Open|Repair|Torn|Save|Cut|Recover|Release'`
(go1.27, `GOWORK=off`); the full WAL suite (~35 min, `TestWALByteMix` failing by design) not run. A gap with no
clear still fails (and still takes `f6ef28518`'s legacy-name fallback before the match). Why dropping is sound for
raft's histories: a read at start `s` needs a commit `≥ s` saved after the record; the dangling period's log has a
different entry at `s` (or ends below it) from the committed one, so that commit comes only after a write at or
below `s` (the truncation, which ends the period) or another record at `s` above the commit (which clears again);
the entries dropped are all overwritten or cleared by then. Contiguous entries after the clear (the old log ended
at `s`) are appended as before and go the same way. Not upstream-relevant: upstream has no clear.

**Lean impact** (none started):

- Translation: pin bump (`etc/goose.py` `rev`, examples' `go.mod` via `notes/wal-fsext-fork/bump-go-mod.sh`),
  `etc/goose.py --project etcd`; `Code/…/storage/wal.lean`'s `readAll` gains the local and the branch.
- The Go-level fold (`WalEncFold.lean`: `RAState`, `raStep`, `goOp`, `readAllFold`; `WalEncFoldPend.lean`, the
  pending entries) gains the flag; the `ReadAll` proof (`Proof/…/storage/wal/WAL__ReadAll.lean`, 2288 lines, its loop
  invariant; `ReadAllLoopP.lean`, `ReadAllPure.lean`; `WalReadAllPost.lean`) re-proved for the new branch.
- **Trusted text changes**: `readEnt`/`walFoldChkFrom` (`WalHist.lean`, "[trusted meaning]", under `walRead`,
  `walReadFrom`, `walReadAt` and so the restart contract `bootstrapRestartContract`/`wal.restartOk`) must carry the
  flag (set by `walSaveSnap`'s clear, `WalRecsCore.lean`, reset by a truncation at or below the base) so that the
  reader is `some` on these histories. The WAL tester's Go reference (`examples/etcd/wal/ref.go`, `:144`) changes the
  same way and its differential runs are redone. No axiom is added or removed; the statements' names stay. This is
  a change to the reader text Upamanyu reviews (the row 3 trust list).
- Lemma churn: `walFoldChkFrom` in 22 files (157 lines), `readEnt` in 21, `walSaveSnap` in 29, mostly
  `WalHistLemmas`, `WalNorm`, `WalLinkPure` and the restart invariants (`InvWalCrash`, `InvRestart`,
  `InvCrashImage`).
- Then row 3's step 3 resumes with R3-10's conditional `RdOk` (R3-9's risk item, ~1 session).

**Estimate:** fork push + pin bump + retranslation and `ReadAll`'s proof: 1 session; the trusted reader's flag,
`ref.go` and the lemma churn: 1–2 sessions; row 3's step 3 after it: 1. About 3–4 sessions in all.

## R3-12 (2026-11-29): pin bump, retranslation, the reader's flag (stopped at the context budget)

Branch `row3-item3-wip/2026-11-28`, worktree `/shared/etcd-grove-row3-item3`; fk-lean2 worktree
`/home/ubuntu/eg/wt/row3-item3-wip/2026-11-28` (its `.lake/build` seeded with `cp -a --parents` from the row3-integ
worktree's artifacts of only the 1718 modules in the import cone of the files mentioning `walFoldChkFrom`/`readEnt`:
3.2 GB; a full seed, 67 GB, did not fit in the 33 GB free).

**Done.**
1. Pin: `etc/goose.py` etcd `rev` = `fff4e9f0605621bf4e02c53e2c9ae66107c46ace` (R3-11's fix, not yet pushed;
   translated with `--src etcd=/shared/tmp/r3-12/etcd`, a clone checked out at it). `examples/**/go.mod` replace lines
   moved to `v3.0.0-20261128235034-fff4e9f06056`; **go.sum not updated** (needs the pushed branch:
   `notes/wal-fsext-fork/bump-go-mod.sh` with OLD/NEW set), so `etc/goose.py --check` fails until then.
   Retranslation (`--project etcd`): only `Code/.../storage/wal.lean` changes, only `WAL.readAll.impl` (the
   `discarded` local, its two stores, the drop branch) plus one `go:` line-number comment. Commit `a2bc156ad3`.
2. The reader's trusted text (`WalHist.lean`; built: it compiles) and the Go fold's state (`WalEncFold.lean`,
   `RAState.disc`, `raStep`, `goOp`, `raStep_entries`, `raStep_opDs`, `goOp_sim_ok`, new `walSnapDisc_at`/`_below`;
   not yet compiled, the build stopped before it).

### Reader trusted text: before/after

Before (`WalHist.lean`):
```lean
def readEnt (b : Nat) (ents : List EntryM) (e : EntryM) : Option (List EntryM) :=
  if uint.nat e.Index' ≤ b then some []
  else if uint.nat e.Index' - b - 1 ≤ ents.length then some (ents.take (uint.nat e.Index' - b - 1) ++ [e])
  else none
def walFoldChkFrom (σ : StorContents) : WalHist → Option StorContents
  | [] => some σ
  | .snap m _ :: H => walFoldChkFrom (walSaveSnap σ m) H
  | .save h es :: H => do
      let ents ← es.foldlM (fun ents e => readEnt σ.b ents e) σ.ents
      walFoldChkFrom { σ with hs := phsNext σ.hs h, ents := ents } H
```
After:
```lean
def readEnt (b : Nat) (st : List EntryM × Bool) (e : EntryM) : Option (List EntryM × Bool) :=
  if uint.nat e.Index' ≤ b then some ([], false)
  else if uint.nat e.Index' - b - 1 ≤ st.1.length then
    some (st.1.take (uint.nat e.Index' - b - 1) ++ [e], st.2)
  else if st.2 then some st
  else none
def walSnapDisc (σ : StorContents) (d : Bool) (m : SnapshotMetadataM) : Bool :=
  if uint.nat m.Index' < σ.b then d
  else decide (σ.commit < uint.nat m.Index') || (decide (uint.nat m.Index' = σ.b) && d)
def walFoldChkFrom (σ : StorContents) (H : WalHist) (d : Bool := false) : Option StorContents :=
  match H with
  | [] => some σ
  | .snap m _ :: H => walFoldChkFrom (walSaveSnap σ m) H (walSnapDisc σ d m)
  | .save h es :: H => do
      let st ← es.foldlM (readEnt σ.b) (σ.ents, d)
      walFoldChkFrom { σ with hs := phsNext σ.hs h, ents := st.1 } H st.2
```
`walRead`, `walReadFrom`, `walReadAt` unchanged in text (the flag defaults to `false`, `ReadAll`'s initial value).
Against the Go: `readEnt` is the fixed loop's entry case (`<= start`: clear, `discarded = false`; offset past the end:
`continue` while `discarded`, else `ErrSliceOutOfRange`). `walSnapDisc` at a record of the base's index is the Go
exactly (`snap.Index > state.Commit` sets it, else it is kept); below the base it is a no-op (the Go ignores records
other than the start's). The one case with no Go counterpart is the fresh fold's (`walRead`'s) base moving up
without a clear (a record above the base, within the commit): the flag goes off, because the Go reader whose start
is that record begins with `discarded = false` and the entries above it are the old ones; this is what
`walFoldChk_sim` (fresh fold = fixed-base fold once the newest record is reached) needs. Choice to review: the
optional trailing argument keeps every `walFoldChkFrom σ L` in statements as is (meaning flag `false`); lemmas that
compose folds (`walCommitLeFrom_append`, the `take n` prefixes) need the flag after the prefix and are false at
`false` in general, so they must take it explicitly.

Go citations (`server/storage/wal/wal.go` at `fff4e9f06`, merged from R3-13's task 0): `discarded` starts
`false` (`:558`); set only at a snapshot record of the start's index above the commit read so far (`:667`,
`:673-675`, with `ents = ents[:0]`); reset by a pending entry at or below the start (`:586-588`, with
`ents = ents[:0]`); while set, a pending entry past the end of `ents` is dropped, `w.enti` still set (`:594-597`),
else `ErrSliceOutOfRange` (`:598-612`); records of other indexes are ignored. `readEnt` is `:586-612` point for
point; `walSnapDisc` at `m = b` is `:673-675`, below the base a no-op. The case "above the base within the commit"
(flag off) has no Go step: it is the fresh fold's (`walRead`'s) device before the start's first record, where the
Go's flag is `false` and `walSnapDisc` gives `commit < M` on both folds; from that record on the two flags agree.
Decision (coordinator, 2026-11-29): this text stays; before the start's first record faithfulness rests on
`walCommitLe`, as the entries' already did, and the axiom review checks `walCommitLe` on every admitted history.

### Build (fk-lean2, target `…storage.WalEncFold`)

`WalHist` and everything up to `WalNorm` build; 7 errors in `WalNorm.lean:206-221` (the `readEnt` fold's
new pair state), unfixed; `WalEncFold` and the rest of the cone not reached. Not started: `WalNorm` onward (the
lemma port: `WalHistLemmas` 66 mentions, `WalLinkPure` 51, `InvWalCrashPure` 27, `WalReadAllPost`, `ReadAllPure`,
`WalRecs*`, `WalDisk`, `WalApi`, `InvWalCrash*`, WalTester's `SimFold`/`MemberSim`/`ReadsBack`/`RefLemmas` and its
`readEnt`/`walFoldChk` specs, about 36 files), `goOp_sim_complete` (its conclusion needs `∃ d'` for the final
flag), `WAL__ReadAll.lean`'s loop invariant (the new local), `ref.go` and the differential runs, and the
`axiom`-skill review of condition 2. No `sorry` added; no axiom changed.

### Next session

Fix `WalNorm`, then build `WalEncFold` with `etc/lean-check.py` on the host worktree (incremental), then the
lemma files in import order; generalize the induction lemmas over `d`. Same host and worktree (`FKLEAN_HOST=fk-lean2`).

## R3-13 (2026-11-29): the flag against the Go; WalNorm onward

### The flag's set and reset points, against `ReadAll` at `fff4e9f06` (task 0)

The Go (`server/storage/wal/wal.go` at `fff4e9f06`): `discarded` starts `false` (`:558`); it is set at a snapshot
record of the start's index above the commit read so far (`:667`, `:673-675`, with `ents = ents[:0]`); it is reset
by an entry at or below the start (`:586-588`, with `ents = ents[:0]`); while it is set, an entry past the end of
`ents` is dropped (`:594-597`), else that is `ErrSliceOutOfRange` (`:598-612`). Records of other indexes are ignored.

The Lean: `readEnt` is `:586-612` point for point (reset at `≤ b`; drop while set; `none` else). `walSnapDisc` at a
record of the base's index (`m = b`) is `:673-675` exactly (`commit < m` sets it, else it is kept); below the base
it is a no-op, as the Go ignores such a record. The flagged case, a record above the base within the commit
(the fresh fold, `walRead`, moving its base up without a clear, flag `false`), **is the Go's**, at the record where
it matters: `walRead`'s start is the newest kept record `M` (no kept record is above it: `walKeep`, and bootstrap
picks the newest valid record), and `walFoldChk_sim` relates the fresh fold to the Go's fixed-base fold from the
first record of index `M` on. At that record the fresh fold's base is below `M` (only a record at `M` puts it at
`M`; when `M = 0` the base starts there and no record sets the flag, `commit < 0` being false), so `walSnapDisc`
gives `commit < M`, ignoring the flag before it. The Go's flag at that record is `commit < M` too: before the first
record of the start's index nothing sets it (`:675` is the only `discarded = true`, and it is under `:667`), so it
is `false` there, and `:673-675` leaves `commit < M`. From then on both folds see only records at `M` (both: keep
or set, `:673-675`) and below it (both: no-op), and the same entry steps. So the flag agrees with the Go's from the
start's first record on, which is all `walRead`'s faithfulness rests on (`walReadAt_zero_eq`: the fixed-base read
equals `walRead` when both succeed). Before that record the fresh fold's flag, like its entries (since before the
fix: it clears at a received snapshot record below `M` that the Go ignores), is not the Go's; it is a device of
the fold, related to the Go by the simulation's premises (`walPairSt`, `walCommitLe`), not trusted meaning. The
case "above the base" is therefore kept as is; no simpler text gives the Go's value at `M` while also defining
the intermediate records. For the reviewer (condition 2): the fresh fold now succeeds on some histories where it
failed (a past-the-end entry after an intermediate received record); `walCommitLe` (every successful prefix fold
has `commit ≤ last`) is what excludes the ones where the result would differ from the Go's, so the review should
check that `walCommitLe` still holds of every admitted history, and the alternative is `walRead` as the literal
fixed-base fold from `walNewest` (the Go's own structure), which would move the proofs off the fresh fold.

### Done (R3-13)

- Fork pin `fff4e9f06` now pushed (`upamanyus/etcd` `goose-lean-walsnap-gap/2026-11-28`): `examples/**/go.sum` updated
  (additions only, `go mod download` per replaced module); `etc/goose.py --check` passes without `--src`. Note: run it
  with `GOPROXY=direct GONOSUMDB=github.com/upamanyus/etcd` until proxy.golang.org forgets its cached "not found" for
  the new pseudo-version (it answered "not found" on 2026-11-29).
- `WalNorm.walFoldChkFrom_normFrom`, `WalDisk.walFoldChkFrom_phantom`: over any flag `d` (both check).
- `WalHistLemmas` to line ~1475 checks: the invariant lemmas (`walFoldChkFrom_hs`/`_base`/`_snapInv`/`_wf`/
  `_ents_sub`/`_b_le`/`_last`) take `{d}`; `readEnt_wf`/`_sub`/`_last` and their folds are over the pair state (the drop
  case keeps the state; `readEnt_last`'s bound holds in it since a drop has `b + len < index`). New (proof-side, not
  trusted): `walFoldChkD` (the fold returning its final flag), `walFoldChkFrom_eq_D`, and `walFoldChkFrom_append`
  now `= (walFoldChkD τ A d).bind (fun p => walFoldChkFrom p.1 B p.2)`; `walCommitLeFrom τ L (d := false)` and
  `walCommitLeFrom_append` takes `walFoldChkD τ A d = some (τ1, d1)`.

### Not done; the next step's design (`readEnt_pair` onward, `WalHistLemmas.lean:1482`)

`readEnt_pair`/`readEnts_sync` (fresh fold at base `b ≤ M` vs the fixed-base fold at `M`) are false with the flag: a
fresh fold whose flag is on (an intermediate received record `R < M`) drops an entry `M+1` that the fixed fold, its
`ents'` empty, appends. Restate them as preservation of `walEntsPre` with the fixed fold's flag `false`:
`walEntsPre M b st.1 st'.1 → st'.2 = false → readEnt b st e = some x → readEnt M st' e = some x' →
walEntsPre M b x.1 x'.1 ∧ x'.2 = false` (the drop case leaves the fresh entries, `b + len < index`, so case 3 of
`walEntsPre`, `b + len < M`, holds when `index ≤ M+…`; an entry `≤ M` clears the fixed fold: case 2). Before `M` the
fixed fold's flag is `false` (packet, task 0: only a record at `M` sets it); `walPairSt` gains `τ'`-flag `= false`.
At the first record of `M`, `walCommitLe` (commit ≥ M > fresh last) excludes case 3 with a nonempty `ents'`, as
today; from there both folds are the same fold (same base, same flag: `walSnapDisc` gives `commit < M` on both). So
`walFoldChk_sim` should go through with the flag in `walPairSt`; `walCommitLeFrom` is at `d = false` for `walRead`
(fresh from `walFresh`). The rest of the file's errors (1484-1770) are this and `walFoldChkFrom_append`'s new form.
Then `WalEncFold` (`goOp_sim_ok`, `goOp_sim_complete` with `∃ d'`), `WAL__ReadAll`'s loop invariant, and the other
~34 files (`etc/importers.py --uses walFoldChkFrom`/`readEnt`). No `sorry` added; no axiom or trusted text changed by
R3-13. Edit loop: `/shared/tmp/claude-0/-shared-etcd-grove/7b886a2f-34a1-4069-98ad-c4f614dc605c/scratchpad/r13lc.sh FILE -q -a`
(rsyncs FILE and `$SYNC` to the fk-lean2 worktree and runs `etc/lean-check.py` there).

## R3-14 (2026-11-29): the proof port through the pure layer; `WAL__ReadAll` started

Commits `18ea873a52`, `7befdca77d` and the WIP after them (pushed). No axiom, no trusted text changed; no `sorry` added.

**Done (each file `etc/lean-check.py -a --fast` clean on fk-lean2).**
- `WalHistLemmas`: `readEnt_pair` restated (fresh at `b`, fixed at `M` flag `false`: `walEntsPre` in, `x'.1 = x.1.drop (M-b) ∨
  b + |x.1| < M` and `x'.2 = false` out; the drop case lands in the second disjunct); `readEnts_sync` its fold;
  `readEnt_false`/`readEnts_false` (a fold from flag `false` stays `false`); `walPairSt M τ τ' L d d'` = the old
  disjunction `∧ d' = false ∧ (τ.b = M → d = false)`; `walSaveSnap_pairSt`, `walFoldChk_sim` over `d d'` (at the
  first record of `M` the flags agree by `walSnapDisc`); `walReadFrom_eq` (prefix via `walFoldChkD`).
  New: `walFoldChkD_append`, `walFoldChkD_from`, `walFoldChkD_of_from`.
- `WalEncFold`: `goOp_sim_ok` concludes `walFoldChkD σ (L.filter _) st.disc = some (σ', st'.disc)` (the loop's
  `discarded` is the fold's flag exactly); `goOp_sim_complete` takes `walFoldChkD … = some (σ', d')` and gives the
  loop's state with `disc := d'`; `raStep_segs_ok`/`_complete`, `readAllFold_from(_complete)`, `readAllFold_zero`,
  `walFoldChkFrom_nosnap` (over `d`), `walReadAt_zero_eq`, `walSaveSnap_at` fixed.
- `WalLinkPure` (`readEnt_map`/`foldlM_readEnt_map` over the pair, `walFoldChkFrom_map`/`_b_ge`/`_prefix`/
  `_filter_keep` over `d`; `_prefix` now gives `∃ d'` for the rest, its 3 callers adjusted), `WalReadAllPost`
  (`walFoldChkFrom_congr` over `d`; `walReadsBack_save`'s `hent` now for every flag: no caller),
  `WalEncFoldPend` (`flushP` over `(ents, disc)`), `wal/ReadAllPure`, `ReadAllOk`, `ReadAllLoopP`
  (`rdLoopP_flushStep` with the pair), `WalRecs`, `WalRecsH`, `ReadAllLoop` check.

**`WAL__ReadAll` (in progress).** The outer invariant has `"Hdisc" ∷ discarded_ptr ↦ st.disc`; the flush loop's
`HF` has `(dsc : Bool)`, `"Hdisc" ∷ discarded_ptr ↦ dsc` and the fold at `{ st with ents := ents, disc := dsc }`.
The "at or below the start" case checks (to line ~1550). Next error: `:1552` (`simp` made no progress), the
offset branch: the Go now tests `offset > len(ents) && discarded` first (`:594-597`: `w.enti = e.Index`,
`continue`). Add a `wp_if_destruct` for it before the `ErrSliceOutOfRange` one: in the drop case `readEnt` gives
`some (ents, true)` (`hre` with `dsc = true`), `rdLoopP_flushStep` gives the step, `iexists jf + 1, el, ents, entsv,
esL, e.Index', true`; in the other case `dsc = false` or `offset ≤ len`, then the old proof (its `hre` with `dsc`).
Then the snapshot arm (set `disc` with `ents`), the rest of the file, and the remaining importers:
`etcdserver/{InvRestart,InvWalCrash,InvWalCrashLaws,InvWalCrashPure,RnNewStorage,SrvCrash,WalApi}` and WalTester's
`Defs`, `MemberSim`, `ReadsBack`, `RefLemmas`, `SimFold`, `readEnt`, `walFoldChk`, `walReadFrom` (spec and proof
files `readEnt`/`walFoldChk` are WalTester's ref model: its `readEnt` must take the pair state, a `ref.go` change).
Edit loop as before (`r13lc.sh FILE -q -a --fast`, `SYNC=` for changed imports).


## R3-15 (2026-11-29): `WAL__ReadAll` done; etcdserver importers; the tester's reference

Commits `f84a0661ad`, `1c8b625317` and the WIP after them (pushed). No axiom, no trusted text beyond the approved
reader text; no `sorry` added.

**Done (`etc/lean-check.py -a` on fk-lean2).**
- `WAL__ReadAll` (`-a`, kernel included, 0 errors): the drop branch (`offset > len(ents) && discarded`, Go
  `wal.go:594-597`): `cases dsc`, at `true` `readEnt` gives `some (ents, true)` and the loop goes on with `w.enti`
  set; at `false` the old `ErrSliceOutOfRange` proof, after the now-separate second `offset > len` test (reduced
  with `Hif` in both branches). The snapshot arm (`:673-675`): the `wp_join` carries `discarded_ptr ↦ (if commit <
  M then true else st1.disc)`, `raStep`'s fact and the next state set `disc` the same way. After the flush loop
  `dsc` is rewritten to `st1.disc`.
- `WalCrashRead`, `ReadAllIdx`, `ReadAllWFPure` (`-a --fast`): clean.
- etcdserver (`-a --fast`, all 7 clean): `InvWalCrashPure`: new `readEnt_mono`, `readEnts_mono`,
  `walSnapDisc_mono`, `walFoldChkFrom_mono` (a fold that succeeds from the flag off succeeds from it on, same
  contents); `walReadAt_snoc_save` restated as an implication (`walReadAt I c = some τ → walFoldChkFrom τ [save] =
  some σ → walReadAt (I ++ [save]) c = some σ`; the old equation is false when the prefix ends with the flag on),
  its one caller adjusted; `walRead_snoc_snap`, `walReadAt_snoc_snap`, `walRead_ext_snapFrom` through
  `walFoldChkFrom_eq_D`/`walFoldChkD_of_from`; `walFold_snapFrom` and `InvWalCrashLaws`' `walFold_snapSrc`
  over an implicit flag `{d}`.
- **`ref.go` needed the change** (its `readEnt` failed on every entry past the end): `readEnt(b, ents, d, e)
  (ents, d, ok)` and a new `walSnapDisc(s, d, idx)`, the approved Lean text point for point (`≤ b`: cleared,
  flag off; past the end: kept with the flag while it is set, else `false`; `walSnapDisc` below the base keeps the
  flag, else `commit < idx || (idx == base && d)`); `walFoldChk` and `walReadFrom` thread `d` from `false`, with
  `walSnapDisc` computed from the contents before `walSaveSnap`. Retranslated (`etc/goose.py --project etcd-wal`
  on fk-lean2: `WalTester/Code/.../examples/etcd/wal.lean` only). The tester's Lean model
  (`WalTester/.../wal/Defs.lean`: `tReadEnt` over the pair, `tSnapDisc`, `tFoldChkFrom … (d := false)`) changed the
  same way, NOT yet checked (it imports `SimFold`, which does not build).

**Differential runs (coordinator-E's condition 3).** Against the pinned fixed fork (`fff4e9f06`, `examples/go.mod`),
`ref.go` changed: `TestDirOk`, `TestMainCheck`, `TestDebugImage` pass. `TestRobust` (`/shared/tmp/r315runs.sh`), all PASS, harness errors 0, violations 0: posix -fz -fn -purgeok (50
chains), the same with -target (50), kill -purgeok -target (50), ordered -fz -fn -purgeok -seed 1001 (50), posix
-fz -fn -purgeok -killpl 0.3 -killtarget -seed 2001 (30).

### Next session (R3-16)

1. WalTester's Lean port, in import order: `SimFold` (first errors `:102`, `:121-139`: main-tree `readEnt` now
   takes `(ents, d)`; port as R3-14 did `WalHistLemmas`/`WalLinkPure`, the fold lemmas over `d`; `walFoldChkFrom_mono`
   is in `InvWalCrashPure` if needed, move it down to `WalHistLemmas` rather than importing), then `Defs` (changed,
   unchecked), `MemberSim`, `ReadsBack`, `RefLemmas` (45 mentions of `tReadEnt`/`tFoldChkFrom`/`tSaveSnap`),
   `RestartPure`/`RestartOk`/`RestartLive`, `walFold`, `walSaveSnap`; specs and proofs `readEnt` (Go now returns
   `(ents, d, ok)`: `entsRes` over `Option (List TEnt × Bool)`), `walFoldChk`, `walReadFrom`, and a NEW
   `walSnapDisc` spec+proof (then `etc/gen-link.py --durable`).
2. Task 5: `etc/importers.py --leaves` lake build on fk-lean2 (build lock, `systemd-run --scope -p MemoryMax=55G`,
   `--packages`). The host worktree is not a git checkout of HEAD: sync with `git diff --name-only 2062e832de HEAD`
   plus the working changes (R3-15 did, through `3b1e5d54ae`); a truncated
   `.lake/build/ir/.../apply/AuthDerive.setup.json` (from a disk-full) was removed there.

**For the axiom reviewer: one place the reader text is stricter than the Go (R3-17's finding; R3-18).**
The function is `readEnt` (through `walFoldChkFrom`, so `walRead`, `walReadFrom`, `walReadAt`, `walReadCut`):
on an entry past the end of the entries while the flag is off it returns `none`. The fixed Go never reaches its
`ErrSliceOutOfRange` on such an entry when it is the last record of the WAL: since `2bd3048d7` `ReadAll` holds
entry records in `pending` and applies them only when a later record arrives, so the entry records of a `Save`
a crash interrupted (no state record after them) are dropped, whatever their indexes. Concrete image: a fresh
WAL, `Save(hs{term 1, commit 3}, ents 1..3)`, `SaveSnapshot(10)` (a received snapshot: 10 > last 3), then a
torn `Save` of which only entry 11's record reached the disk; bootstrap reads from snapshot 0 (10 > commit 3).
The Go: `err = nil`, commit 3, ents `[1 2 3]` (the record at 10 is not the start's, 11 is pending and dropped).
The Lean reader on the history `[save hs 1..3, snap 10, save ⟨0,0,0⟩ [11]]`: the record at 10 is filtered
(10 > commit 3), the flag stays off, `readEnt` at 11 (`11 - 0 - 1 = 10 > 3`) gives `none`, so `walRead = none`.
(With the flag on, as in `examples/axiomcx/walreadallgap/tornsave_test.go`'s history, they agree: both drop 11.)

`WAL__ReadAll`'s proved post relates the Go's result to the reader in one direction only: error, or success with
exactly the reader's result. The error arm (`err ≠ nil ∗ walReadFailedF …`) has no pure fact, so a Go failure is
always allowed; the success arm is `walReadAllOk H cut s σ`, i.e. `walReadAt H k s = some σ` with `σ.hs`/`σ.ents`
the state and entries the Go returned, equal. So where the reader says `none`, the post says the Go FAILED: it
would be false of the image above if that image could be `ReadAll`'s history. It cannot, at the WAL layer: since
the torn-`Save` fix the WAL's crash images are `walImgS` (`WalNorm.lean`: the first `j` operations, the interrupted
`Save` not in the history, its entry records bytes past the history's encoding that `readAllFoldP_append`,
`WalEncFoldPend.lean`, proves `ReadAll` drops). The WAL-layer image here is `[save hs 1..3, snap 10]`, and
`walRead` of it is `⟨commit 3, ents 1..3⟩`, the Go's result exactly. The torn history appears only in the trusted
`walImg` (`GooseLang/Ext/AbsDisk/Impl.lean`, which still admits a torn `Save`, `walImgS_walImg`: `walImgS ⊆ walImg`),
over which the WAL tester's proof (`tSim_img`) quantifies, and in the tester's Go reference `ref.go`, where a
reference failure on a candidate image is not a violation. Judgement asked: that the stricter `readEnt` is sound
because no history `WAL__ReadAll`'s post is instantiated at ends in entry records (the `walImgS` images and every
`Save` ends in a state record: the fork's `Save`, `wal.go:1369-1379`, writes the current hard state after its
entries when `st` is empty). For a completed history the two agree: `[save hs 1..3, snap 10, save ⟨0,0,0⟩ [11]]`
with the `Save` complete (entry 11, then the state record) fails in the Go too (`ErrSliceOutOfRange` at 11, flag
off). The tester's proof must cover the
stricter case (R3-17's `tSim` design: the guide's dropped-torn-`Save` step).

## R3-16 (2026-11-29): SimFold ported; the tester's torn-`Save` argument is false under the fixed reader

Commit `17bcd2290a` (pushed). No axiom, no trusted text changed; two `sorry`s added, on false statements
(marked in the files, the pre-fix proofs kept in comments).

**Differential runs.** `TestRobust`, `ref.go` changed, against the fixed fork `fff4e9f06` (`/shared/tmp/r315runs.out`): posix -fz -fn -purgeok (50 chains, 345 incarnations), the same -target (50, 341), kill -purgeok -target (50, 350), ordered -fz -fn -purgeok seed 1001 (50, 350), posix -fz -fn -purgeok -killpl 0.3 -killtarget seed 2001 (30, 201): harness errors 0, violations 0 in all five; all PASS. With R3-15's `TestDirOk`/`TestMainCheck`/`TestDebugImage`, coordinator-E's condition 3 is met.

**Done.** `SimFold` (`-a --fast`, 0 errors but the `sorry`): `readEnt_rel`/`readEnts_rel` over the pair (the
guide's `Save` starts from the flag off, `gStep`'s `walFoldChkFrom G [save]`, so it never runs past the end and
the related fold `R`'s flag is irrelevant: any `dR`, and the guide's flag stays `false`), `save_rel` (any `dR`),
new `save_any`, `gFold_remask_filter` and `fold_bound` over any flag, `readEnt_last_ge`/`readEnts_last_ge` from
the flag off, `save_fail` (flag off). `ReadsBack.tDSave_torn` ported. `ReadsBack` and `Defs` check (`--fast -a`).
`Defs`' model against `ref.go` point for point: `tReadEnt` = `readEnt` (at or below the base: `([], false)`;
past the end: kept with the flag while set, else fail; else take `off` and append, flag kept; `e - b - 1` does not
wrap since `e > b`), `tSnapDisc` = `walSnapDisc` (computed before `tSaveSnap`, as `walFoldChk`/`walReadFrom` do),
`tFoldChkFrom`/`tReadFrom` thread the flag from `false` as `walFoldChk`/`walReadFrom` do. The `Save`'s hard state
is updated before its entries in Go, after in Lean: no difference (`readEnt` reads only the base). Matches.

**STOP: `SimFold.readAll_bad` and `ReadsBack.walRead_bad` are false** (so `ReadsBack.tSim_img`'s left disjunct is
too). They say: after a guide history `L` (to `σ1`), a received snapshot's record `m` above `σ1`'s commit and last
index, then a torn `Save` (zero hard state, entries above `m`), `ReadAll` fails (and `walRead = none`). With the
flag, it succeeds whenever the fold's flag is on at the torn `Save`. Counterexample, computed from the approved
definitions (`readEnt`, `walSnapDisc`, `walSaveSnap`): `L` = `Save(commit 0, ents 1..3)`, `(snap 3, true)` (a
received snapshot: `3 ≥ last 3`), `Save(commit 3, ents 4,5)`; then `snap 10`, torn `Save(⟨0,0,0⟩, [11])`. `walRead`
(commit 3): snap 3 is kept, applied at commit 0 < 3, so the entries are cleared, base 3, flag on; entries 4, 5
append (above the base, flag kept); snap 10 is filtered; entry 11 is past the end (`11-3-1 = 7 > 2`) and dropped
under the flag. `walRead = some ⟨hs commit 3, base 3, ents [4,5]⟩`, and `ReadAll` from position 0 the same. The
fixed Go `ReadAll` does this on purpose (entries after a discarded snapshot). Not yet confirmed by a Go run of the
real WAL (next session: one test writing this WAL with the fork's `wal`, `ReadAll` must succeed with ents 4,5).
The guide itself (`gFold`, flag off at every `Save`) fails on the torn entry, so neither of `tSim_img`'s
disjuncts holds: `ReadAll` succeeds and `gFold walFresh (tRestartG I)` is `none`.

**Design needed (before more Lean).** `tSim`'s images now include a third kind: a good guide prefix followed by
the received record and a torn `Save` whose entries the read drops. Options: (a) a third disjunct of `tSim_img`
for it, with `walRead I = walRead (prefix)` (the snap record filtered, the zero hard state a no-op, the entries
dropped), and `tSim_restart` starting the new `tSimAt` from the prefix's guide with the two trailing records as an
ignored tail (the guide would need a "dropped torn `Save`" step: `gStep` on a `Save` marked `false` that succeeds
when its entries are all past the end and the flag is on, which means the guide carries the flag); (b) the guide
carries the flag throughout (`gFold` over `StorContents × Bool`, its `Save` step the flagged fold) and `SRel`
relates the flags (`dG → dR` fails: `R` clears its flag at an entry at or below its higher base while `G` keeps
it, then `R` appends where `G` drops; needs a premise or a weaker `SRel`). (a) looks smaller. Either changes
`tSimAt`/`tSim` (internal definitions of the tester's proof, not trusted text).

**Not done.** `MemberSim`, `RefLemmas`, `RestartPure`/`RestartOk`/`RestartLive`, `walFold`, `walSaveSnap`, the
`readEnt`/`walFoldChk`/`walReadFrom` specs and proofs, the new `walSnapDisc` spec and proof, `gen-link --durable`;
the leaves build (task 3) and `tcb-report --check` (the two new `sorry`s would show; the WalTester roots are not
buildable until the port is done). The host worktree (fk-lean2) is synced to `17bcd2290a`.

## R3-17 (2026-11-29): the counterexample confirmed in Go; the `tSim` redesign

**Go run (task 1).** A test against the real fixed WAL (fork `fff4e9f06`, clone `/shared/tmp/r3-11/etcd-fixtest`,
`server/storage/wal/r317_test.go`, not committed anywhere): `Save(hs{term 1, commit 0}, ents 1..3)`,
`SaveSnapshot(3)`, `Save(hs{commit 3}, ents 4,5)`, `SaveSnapshot(10)`, then entry 11's record alone (mode 0:
`Save(empty hs, [11])`, the state record lost; mode 1: the same with the second half of entry 11's frame zeroed,
a torn frame). `Open`/`OpenForRead` at snapshot 3, `ReadAll`: in all four runs `err = nil`, state term 1 commit 3,
ents `[4 5]`. `ref.go` on the same history (`walRead`, `walReadFrom(h, 1)`, `walReadCut(h, 1)`): `ok`, hs commit 3,
base 3, ents `[4 5]`. They agree.

Note: in the Go, entry 11 goes by the `pending` rule (entry records no record follows are a Save a crash
interrupted), not by the flag; `ref.go` (the approved text) drops it by the flag, the snapshot 10 record being
filtered (10 > commit 3). Same result here; where the flag is off, `ref.go` fails where the Go succeeds (`ref.go`
is the stricter, the direction the tester tolerates: a read failure is not a violation, `tSim_img`'s first disjunct).

**Safe for etcd.** Returned: 4, 5, written by a `Save` that completed (fsync, commit 3): durable. Dropped: 11, from
a `Save` that never returned, so never acknowledged (raft acknowledges after the `Save`). Snapshot 10: its record
is above every saved commit, so etcd's `ValidSnapshotEntries` excludes it and the member opens at 3; the member
restarts as before it received 10, which it had not acknowledged (the `MsgAppResp` follows the `Save` of the hard
state with commit 10). Once a later commit reaches 10, the record is valid and a restart from 10 reads base 10: the
snapshot's data and the log up to 10 agree (committed entries). Dropping 11 is right.

**Design (task 2): the guide drops a torn `Save` past its end; `SRel` gets a junk mode.** R3-16's (a) and (b) both
carry the flag; neither needs to, because an entry past the end never changes the entries: `readEnt` past the end
either fails or keeps `(ents, d)`. So a read through such a `Save` is the read before it, or `none`.
1. `gStep G (.save h es, true)`: as now when `walFoldChkFrom G [.save h es]` succeeds; when it fails, `some G` if
   `h` is the zero hard state, `es ≠ []` and every `e ∈ es` has `G.last + 1 < e.Index` ("a dropped torn `Save`"),
   else `none`. `remask` unchanged (marks only snapshot records). `tRestartG I` of an image ending in a received
   record filtered by `I`'s commit and its torn `Save` then succeeds, at the prefix's state.
2. `gFold_remask_filter`/`gFold_readsBack` weaken to: guide `some σ` ⇒ the read is `none`, or `some R` with the old
   relation. Consumers need the read's success anyway: `tSim_readsBack`/`tSim_restart` from `walReadAllOk` (which
   gives `walRead I ≠ none`, as `readAll_bad`'s old proof used), `tSim_restartRead` from `walRead I = some`.
   `tSim_img` loses its first disjunct (`readAll_bad`, `walRead_bad`, GoodImg's second form all go: the torn image
   is a guide with the drop step).
3. The catch: a later image of `P ++ T ++ B` (`T` = the record `m` and the torn `es`, `B` disciplined from the
   restart's read `σ1`) whose commit reaches `m` keeps the record: the remasked fold `R` applies `walSaveSnap _ m`
   (`m > last`: entries cleared, base `m`) and appends `es` (they fold from base `m`: the torn prefix of a `recv`
   step's `Save`), while the guide (at `σ1`) dropped them. `SRel R G` (`R.ents = G.ents.drop (R.b - G.b)`) fails:
   `R` holds `es` above `G.last`. `SRel` needs a junk mode: `R.hs = G.hs`, `G.last < R.b`, `R.ents` = the junk
   (any list folding from base `R.b`), cleared at the next entry at or below `R.b`. `B`'s first entry is `≤ σ1.last
   + 1 ≤ m` (`tDSave`: entries contiguous from at most `last + 1`), so `R` leaves the junk mode there (`readEnt` at
   or below the base: `([], false)`, then `SRel` with `R.ents = []`, `G.last ≤ R.b`). `save_rel`, `snap_rel`
   (`own`: `≤ commit < m`, below `R.b`: no effect; `recv` above `G.last`: both bases move) and the final read
   (`walReadsBack` only needs `some`) must carry the junk mode. A guide-level alternative (mark the record and its
   `Save` together, the guide applying the record when kept) moves the same problem into `TDisc.img` (`B` is
   disciplined from `σ1`, not from `walSaveSnap σ1 m`).
`tSimAt`'s shape is unchanged (`A` may now end in such a `T`); `TDisc`, `GoodImg` (first form only) as before.

### R3-17 handoff (stopped at the context budget)

**Done** (`etc/lean-check.py -a` on fk-lean2, 0 errors): `Rep.entsRes` over `Option (List TEnt × Bool)` with the
returned flag (`⌜ok = true ∧ d = x.2⌝ ∗ s ↦*□ x.1`); `readEnt.spec` (Go `readEnt(b, ents, d, e) (ents, d, ok)`,
`RET (PairV (PairV #r #d') #ok)`, `entsRes (tReadEnt b (es, d) e)`) and its proof; the new `walSnapDisc.spec`
(`RET #(tSnapDisc c d idx)` from `contentsRep v c`) and `walSnapDisc.wp_proof`. No axiom, no `sorry` added; trusted
text unchanged. fk-lean2's host worktree has these files.

**Not done, in order.** (1) The design above, in Lean: `gStep`'s drop case, `gFold_remask_filter`/`gFold_readsBack`
weakened to `none ∨ related`, `SRel`'s junk mode through `save_rel`/the snapshot steps, `tSim_img` without its first
disjunct, `readAll_bad`/`walRead_bad`/GoodImg's second form deleted (the two `sorry`s go with them). Point 3 (the
junk mode) is the real work; check it on paper against `TDisc.recv` (`es` folding from base `m`) before the Lean.
(2) `walFoldChk`/`walReadFrom` proofs (call `readEnt` with the flag, `walSnapDisc` before `walSaveSnap`; their
loop invariants gain `d_ptr ↦ d` and the fold `tFoldChkFrom … d`), then `MemberSim`, `RefLemmas`, the Restart files,
`walFold`, `walSaveSnap` (check each; most may only need the `(es, d)` pair). (3) `etc/gen-link.py --durable`
(adds `walSnapDisc` to `walFoldChk`'s/`walReadFrom`'s callees), the leaves build, `tcb-report --check`.

## R3-18 (2026-11-29): the evidence kept; the reviewer's note; step 1 checked on paper, not started in Lean

**Done.** `examples/axiomcx/walreadallgap/tornsave_test.go` (`TestReadAllDropsTornSaveAfterReceivedSnapshot`, at the
fork pin `fff4e9f06`, public API, child-process crash as the other variants; PASS): R3-17's history, mode 0 the last
`Save(empty hs, [11])` complete (correction to R3-17's note: the fork's `Save` writes the current hard state after
its entries when `st` is empty, `wal.go:1369-1379`, so mode 0 is not torn; 11 goes by the flag), mode 1 that
`Save`'s records half zeroed (torn; 11 goes by the pending rule); both read `{1, C3}`, `[4 5]` from snapshot 3,
which `ValidSnapshotEntries` picks. The reviewer's note is in "Reader trusted text: before/after" (the stricter
case is `readEnt` with the flag off on a torn `Save`'s entries; `WAL__ReadAll`'s post is "error, or exactly
`walReadAt`'s result"; sound because the WAL layer's images are `walImgS`, where no torn `Save` is in the history;
only the trusted `walImg` the tester quantifies over, and `ref.go`, see the torn history). Commit `ed604f2b20`.

**Step 1 on paper (R3-17's design point 3, against `TDisc`); refinements for the Lean.**
1. `gStep`'s drop case as R3-17 item 1 (`walFoldChkFrom G [.save h es] = none`, `h = ⟨0,0,0⟩`, `es ≠ []`,
   `∀ e ∈ es, G.last + 1 < e.Index'` → `some G`).
2. `gFold_remask_filter` needs no junk mode: after a drop step the read's `walFoldChkFrom … d` on the same `Save`
   either fails (flag off) or returns `G` exactly with the flag kept (`readEnt` past the end keeps `st`; the zero
   hard state is `phsNext_zero`). So its post becomes `walFoldChkFrom G (filter) d = none ∨ (= some G1 ∧
   walCommitLeFrom …)`, and `gFold_readsBack` `walRead I = none ∨ (walReadsBack I ∧ walRead I = some σ)`.
3. The junk mode belongs to `gFold_remask` only (a later restart's `tRestartG` keeps the record `m` that the old
   guide filtered). Proposed: `SRel R G := R.hs = G.hs ∧ G.b ≤ R.b ∧ (G.last ≤ R.b ∨ R.ents = G.ents.drop (R.b -
   G.b))` (the old relation is the right disjunct; when `G.last ≤ R.b` it is the case `R.ents = []`). `SRel_last`
   becomes `max R.b G.last ≤ R.last` (equality only in the right disjunct); `SRel_commit` unchanged. Exit: a
   disciplined `Save` from `G` has its first entry `e ≤ G.last + 1 ≤ R.b + 1`; at `e ≤ R.b` `readEnt` gives
   `([], false)`, at `e = R.b + 1` `take 0 ++ [e]`; either way the right disjunct holds after it. The drop step from
   the right disjunct: if `R.last = G.last` `R` drops too; if `R.b > G.last` `R` may clear or append (junk, left
   disjunct). `own` records (`≤ commit ≤ G.last ≤ R.b`) keep the left disjunct; a `recv` record `m'' ≥ R.last`
   clears both into the right disjunct.
4. **Gap found (not resolved): `gSnapOk_rel` fails in the junk mode.** A `recv` record `m''` with `G.last < m''`
   and `R.b ≤ m'' < R.last` (inside the junk, above the commit) is admissible for `G` (`G.last ≤ m''`) but not for
   `R` (`gSnapOk m'' R` is false), so the remasked fold stops. Example: `G.last = 5`, the dropped `T` = record 10
   and `Save(0, [11, 12])`, the later image's commit ≥ 10 keeps record 10 (`R` base 10, junk `[11, 12]`), then `B`
   receives snapshot 11. Options for R3-19: (a) the guide's `gSnapOk` admits `commit < m` records within the log
   when they apply as `walSaveSnap` does (check what `gSnapOk`'s third disjunct protects: `walSaveSnap` above the
   commit clears the entries, so `R.last` drops to `m''` and the left disjunct still holds); (b) let `gFold_remask`
   relate `R` by `walFoldChkFrom` directly instead of `gFold` (the read never needs `gSnapOk`). Decide (a)/(b) on
   paper first; then the Lean as R3-17's "Not done" list.

**Not done.** All of step 1 in Lean and step 2 (no Lean edited this session; fk-lean2's host worktree is at R3-17's
files, unchanged).

## R3-19 (2026-11-29): R3-18's gap decided on paper: neither (a) nor (b) works; a third option, stopped for a decision

No Lean edited. Checked against `SimFold.lean` (`gStep`, `snap_rel_right`, `gFold_remask`) and `ReadsBack.lean`
(`TDisc`, `tSimAt`, `tSim_restart`, `good_restart`).
- **(b) fails.** The read never needs `gSnapOk`, but `tSimAt` starts the next round from the restart's *guide*
  (`gFold walFresh (tRestartG I) = some σR`; `tSim_restart`/`tSim_restartRead`, and every later restart builds on it
  by `gFold_append`). In R3-18's example that guide itself is `none` (its own `gSnapOk 11 R` check), so relating the
  read by `walFoldChkFrom` does not give `tSimAt`; making `tSimAt` start from `walRead` is a redesign of `tSim`.
- **(a) as stated fails.** `gSnapOk`'s third disjunct is load-bearing in `snap_rel_right` (a record unmarked in `G`,
  marked in `R`, above the commit: `R` clears to base `m`, and `G`'s next disciplined `Save` (flag off in the guide)
  is contiguous for `R` only if `G.last ≤ m`). So it cannot be dropped for unmarked records.
- **What does hold.** (i) Marked records need no check: under R3-18's junk `SRel`, `snap_rel_both` goes through for
  any `m` (above the commit both clear to `m`, or `R.b > m` and `G'.last = m ≤ R.b`, the left disjunct). In R3-18's
  example, `B`'s record 11 is marked whenever the image's commit `c ≥ 10` (the junk exists only then):
  `TDisc.recv`'s `Save` carries commit `≥ 11`, and a commit `≥ 10` before it needs `B` entries up to `≥ 10`, which
  exit the junk first. (ii) The left case, an unmarked record `R.b ≤ c < m'' < R.last` in the junk, is unreachable by
  that argument, but the argument is global (`TDisc`'s commit monotonicity and `recv`'s `m ≤ σ2.commit`), not local to
  `gFold_remask`; and if reached, the next round loses an acknowledged entry under `ref.go` (`R` as guide, last 12;
  the member appends 13; a restart with commit `≥ 11` applies 11 above the commit, sets the flag, drops 13).
- **Third option (c), proposed:** `gStep (.snap m _, true) := some (walSaveSnap G m)` (no check on marked records);
  keep `gSnapOk` on unmarked ones; give `gFold_remask` a hypothesis `hJ`: no record of `L` above `c` occurs while some
  earlier `Save` of `L` has not yet raised the commit to its index (stated over `L`, discharged in `tSim_img`'s `key`
  from `TDisc` by a new lemma over `TDisc.recv`/`tDSave`'s commit monotonicity), and add `R.commit < R.b` to the junk
  disjunct. Estimated: `SRel`+5 lemmas in `SimFold`, one new `TDisc` lemma (~80 lines) in `ReadsBack`, `gStep_snap`'s
  callers (3) adjusted. Needs a decision (it changes the guide's definition and adds a `TDisc` obligation) before Lean.

**Next (R3-20):** decide (c) or a variant; then R3-17's "Not done" list from item (1).

## R3-20 (2026-11-29): option (c)'s `TDisc` lemma is false; stopped before any Lean

Coordinator's decision: (c) approved provided the new obligation is a lemma from the existing `TDisc`. It is not
provable: a history `TDisc` reaches has a skipped record inside the junk, and on it the restart's guide
`tRestartG I` fails (`gSnapOk` on that record) though `walRead I` succeeds. So `tSim_restart`'s conclusion fails
for any guide that checks `gSnapOk` on unmarked records. No Lean was edited (fk-lean2's worktree matches HEAD's
`.lean` files).

**The history** (every step checked by hand against `TDisc`, `tDSave`, `GoodImg`'s torn form and `walRead`):
- Round 1 from `walFresh`: `recv` snapshot 5 + `Save(hs c5, [6,7])` (last 0 < 5; commit 5 ≤ 7), then `recv` 10 +
  `Save(hs c10, [11,12])` (last 7 < 10), the last `Save` torn: image `I1 = [snap 5, save(c5,[6,7]), snap 10,
  save(0,[11,12])]`. `walRead I1` (c = 5): snap 5 applied above commit 0 (flag on), `[6,7]`, snap 10 filtered,
  11 and 12 past the end and dropped by the flag: base 5, `[6,7]`, commit 5. Guide: the same (10 unmarked, `gSnapOk`
  at last 7; the drop step on `[11,12]`).
- Round 2 from it: `recv` 11 (7 < 11) + `Save(hs c11, [12])`, torn: `A = I1 ++ [snap 11, save(0,[12])]`. `walRead A`
  is the same σ (11 filtered, 12 dropped by the flag); guide the same.
- Round 3: `Save(hs c10, [8,9,10])` (contiguous from 8, commit 10 ≤ 10). `I = A ++ [that]`, c = 10.
- `walRead I` (c = 10): 5 applied, `[6,7]`; 10 applied above commit 5 (base 10, `[]`, flag on); `[11,12]` in range,
  appended (the junk); 11 filtered; 12 → `[11,12]`; then 8, 9, 10 ≤ base clear it: **base 10, `[]`, commit 10:
  succeeds** (and it is right for etcd).
- `tRestartG I` (remask 10): R after `[11,12]` is base 10, commit 5, last 12; record 11 is unmarked (11 > 10) and
  `gSnapOk 11 R` = (11 < 10 ∨ 11 ≤ 5 ∨ 12 ≤ 11) = false: **`none`**.
`hJ`'s "`recv`'s `Save` carries a commit ≥ the record" fails here because record 11's `Save` was torn. Only its
entries reached the WAL, and the junk came from another torn `Save`, record 10's.

**What this means for the design.** The read never checks records. The guide's check on unmarked records is what
fails, and `snap_rel_right` needs that check whenever the guide itself holds junk. A guide that has applied a
record above its commit is exactly the state `commit < b`. Candidates for R3-21, decide on paper first:
(d) relax the unmarked check to `gSnapOk m G ∨ G.commit < G.b` (or drop it), and give `SRel` a symmetric junk mode
(either side may hold entries above `max` base while `commit < b`). The open point is whether a guide `Save`
can append at the end of the guide's own junk where `R` has cleared it (`R` then fails: a nonzero-hs `Save` past
its end). The argument that it can't: a final restart read is never junk-moded (`c ≥` every applied record ≥ its
base), so `LB`'s `Save`s start from a junk-free σA. A junk-moded G inside `A`, though, comes from an older round's
`Save`s, disciplined against an older guide. (e) make `tSimAt` start from `walRead` instead of a guide (R3-19's
(b), the `tSim` redesign).
Also for whichever design: the drop step needs the dropped `es` contiguous among themselves (e.g. `es` folds from
`(e₁ - 1, [])` with every index above `e₁ - 1`): then a related `R` either applies the `Save` (`R.last + 1 ≥ e₁`)
or meets the drop condition itself (lemma on paper: the invariant `R.b + |R.ents| ≥ b₀ + |g|` through the fold).

## R3-21 (2026-11-29): design (e), `tSimAt` from `walRead`

**Statement.** `Reach A σA` (inductive): `nil : Reach [] walFresh`; `restart`: `Reach A σA`, `A.length ≤ n`,
`TDisc σA B σ` (or `B ++ [.snap m al]` with `σ.last < m`), `walImg (A ++ B…) n I`, `walReadsBack I`,
`walRead I = some σI` give `Reach I σI`. `tSimAt H n σ := ∃ A B σA, H = A ++ B ∧ A.length ≤ n ∧ Reach A σA ∧
TDisc σA B σ`; `tSim` as before. No guide in `tSimAt`; `TDisc`, `GoodImg`, `TopLevelDefs`, the statement unchanged.
**What the chain needs from `tSim`** (`tSim_readsBack`, `tSim_restart`, `tSim_restartRead`, `MemberSim`'s
`tSimAt_commitLe`/`_last_lt`): (N1) every image `I` at the mark with `walRead I = some` has `walCommitLe I`;
(N2) every image the model's `ReadAll` succeeds on has `walRead I ≠ none` (`walReadAllOk_read0` takes
`walReadsBack` as a premise; `readAllFold_zero_dev`: ReadAll's success alone does not give it); (N3) the restart
state is `walRead I` with `commit ≤ last` and the index bound. Under (e) N3 and the steps are immediate (`Reach`
carries `walRead`/`walReadsBack`; `commit ≤ last` is `walCommitLe` at the full prefix); `tSim_restart`'s new
`tSimAt` is `⟨I, [], σI, …, .restart …, .nil⟩`. N1, N2 are the core (two lemmas, `tSim_commitLe`, `tSim_readOk`).
**The three histories** (`walRead` computed with the flag, `c` = the image's commit):
- R3-16: `I = L ++ [snap 10, save(0,[11])]`, `c = 3`: `walRead I = some ⟨c3, base 3, [4,5]⟩`, commit ≤ last at every
  prefix (3 ≤ 3, 5); N1, N2 hold, `Reach I` with that σ. (The guide's failure there is gone with the guide.)
- R3-19 (R3-18's example, `G.last = 5`, junk record 10 + `[11,12]`, `B` receives 11): no guide to check `gSnapOk 11`;
  the read at `c ≥ 11` applies 10 (base 10, `[11,12]`), 11 (inside the log, above the commit: base 11, `[]`, flag
  on), then `B`'s `Save` (entries from 12): succeeds, commit ≤ last at every prefix. Holds.
- R3-20: `walRead I = some ⟨c10, base 10, []⟩` (computed there), prefixes 0≤0.., 5≤7, 5≤10, 5≤12, 10≤10. Holds;
  `Reach I` at that σ, which is junk-free (`c ≥` every applied record).
**What is still open (why N1/N2 are not one-liners).** The images of round `k+1` are `A ++ B'` where `I`'s commit
`c ≥ c_A` keeps records of `A` that `walRead A` filtered, so `walRead I`'s fold over `A` is not `σA`'s. The proof is
an induction over `Reach` with a statement about the folds of `A` at every commit `c ≥ c_A`: `Dom R σA :=
R.hs = σA.hs ∧ σA.b ≤ R.b ∧ σA.last ≤ R.last` at the end of `A` (then a `TDisc` `Save` contiguous for `σA` is never
past `R`'s end: N1 by `R.commit = G.commit ≤ G.last ≤ R.last`, checked on paper for `Save`s; records kept by both
or by `R` only keep `Dom` since `walSaveSnap` above the commit clears to base `m`), and N2's failure side: where
`R`'s fold fails, so does every `walReadAt I k s`. The risky case found on paper: `R`'s flag cleared by an entry
in `(σA.b, R.b]` while `σA`'s stays on, then a torn received `Save` past the end: `R` fails. Example:
`[snap5, save(c5,[6,7]), snap10, save(0,[11,12])] ++ [save(c10,[8,9,10]), snap20, save(0,[21])]`, `c = 10`:
`walRead = none`, and every `walReadAt` (from 0 at base 10, from snap 10) fails the same way, so N2 holds there.
N2 in general needs "fold fails from fresh ⇒ fails from base `s` at `k`" for these histories (the generalized
`readAll_bad`), not yet proved.

### R3-21 handoff

**Done** (`735e2fd5ca`): (e) in `ReadsBack.lean` (`etc/lean-check.py --fast -a` on fk-lean2: 0 errors): `Reach`,
`Reach.read`, the new `tSimAt`, `tSimAt_nil`; `tSim_restartRead`/`tSim_restart`/`tSim_readsBack` proved from two
marked `sorry`s, `tSim_commitLe` (N1) and `tSim_readOk` (N2), which replace the two false ones; `readAll_bad`
(`SimFold`), `walRead_bad`, the old `tSim_img`/`good_restart` uses removed (`GoodImg`, `TDisc.img`, `gFold_*` kept for
the N1/N2 proof). No `TDisc`, `TopLevelDefs`, statement, axiom or trusted-text change. fk-lean2 has the two files.
**Next.** (1) N1 and N2 on paper, then Lean: the induction over `Reach`, generalized to the folds of `A` at every
commit `≥` its own with `Dom` (above); N2's failure side (fold fails from fresh ⇒ every `walReadAt` fails) is the
riskier one: check the flag-divergence case first. (2) `MemberSim`: `tSimAt_commitLe` from `Reach.read` (the full
prefix of `walCommitLe`), `tSimAt_last_lt` needs a flagged `walFoldChkFrom` version of `gFold_last_lt`; then
R3-17's list (`walFoldChk`/`walReadFrom` proofs, `RefLemmas`, Restart files, `walFold`, `walSaveSnap`),
`etc/gen-link.py --durable`, the leaves build. Not done this session: (2), gen-link, the build (the port is not
complete, the leaves cannot build).

## R3-22 (2026-11-29): N2 on paper, reduced to one junk lemma; no Lean

No Lean edited, no counterexample found. Notation: `c` the image's commit, `F` the records `walRead I` folds,
`R` its fold from `walFresh` (flag `dR`), `(k, s)` from `walReadAllOk` (`cut ≤ k ≤ walOpenPos I s.1`, `s` the
newest valid pair from `k`), `G` the fold of `walReadAt I k s` (base `s.1` from position `k`, flag `dG`), `σ` the
discipline's state (`TDisc` from the round's read `σA`). N2 = "`G` succeeds ⇒ `R` succeeds".

**Proved on paper.**
1. *(Lemma A, from `walOpenPos`, needs `¬ walHasMaxIdx I`.)* `k ≤ walNameBound I s.1 false`, so
   `walLastIdx (I.take k) + 1 ≤ s.1`: every snapshot record before `k` has index `< s.1 ≤ c` (kept), the last
   entry before `k` is `< s.1`, so `R.last < s.1 = G.b` at `k`; every record filtered at `c` is at or after `k`.
   `¬ walHasMaxIdx` is available (`RefLemmas.tHistWf_noMax`); it becomes an internal premise of `tSim_readOk`/
   `tSim_readsBack`, discharged by their callers (check `tCandOk_readsBack` has `tHistWf`). Without it N2 is
   false in principle (`walOpenPos = |I|`, `k` past a failure).
2. *(Fact S.)* At a kept record of index `s.1` above the then-commit, `R` and `G` become equal (base `s.1`, `[]`,
   flag on, same hard state: `hs` agree from `k` on since the filter drops only records); afterwards every kept
   record has index `≤ s.1` (no-ops for both): failures coincide. This is how R3-21's example works.
3. *(J\*, `R` against the discipline.)* `J* R dR σ := R.hs = σ.hs ∧ σ.b ≤ R.b ∧ (σ.last ≤ R.last ∨ dR)`. From
   `J*`: a `tDSave` entry (σ in range or at/below its base, flag off) never fails on `R`, and keeps `J*` (cases
   `e ≤ R.b`; `e > R.b` with `σ.last ≤ R.last`: in range; `dR`: append or drop); a kept own record (`≤ σ.commit`)
   and a kept received record keep it, **except** one step: `R` in drop mode (`dR`, `R.last < σ.last`) meets an own
   record `R.b < m ≤ commit`, which turns `dR` off with `R.last = m < σ.last` (next disciplined entry fails on `R`).
   With strong `J` (`σ.last ≤ R.last`) at the round's start, drop mode never arises inside the round (disciplined
   entries are contiguous for `σ`), so: `R` fails only on a torn received `Save` after a record filtered at `c`
   (`m > c`; a full `Save` after it would have commit `≥ m`). Also `P'` ("`fold_c A` succeeds for every
   `c ≥ c_A`") is FALSE: `A = [snap5, save(c5,[6,7]), snap10, save(0,[11,12]), save(c8,[8]), snap20,
   save(0,[21])]` is `Reach` (σA base 5 `[6,7,8]` c8) and fails at `c = 10` on 21; the induction must allow
   "fails after a record filtered at `c`" (then `R`'s failure is at or after `k`, Lemma A).
4. *(H, `R` against `G` from `k`.)* `H := hs equal ∧ R.b ≤ G.b ∧ (R.last ≥ G.b → G.ents = R.ents.drop (G.b-R.b))
   ∧ (R.last < G.b → G.ents = []) ∧ ¬dG` (or `R = G`, Fact S). Holds at `k` (Lemma A). Preserved by entries `R`
   takes in range, by `R` dropping on a torn received `Save` (then `G` is past its end too, flag off: `G` fails, N2
   vacuous), by kept records `< s.1` at or below the commit; a kept record `< s.1` above the commit puts `R` in
   on-mode (`dR`, ents unrelated), harmless until an entry `≤ R.b` restores `H` — **except** the same step as in 3:
   an own record `R.b < m ≤ commit` while in on-mode turns `dR` off with unrelated ents. At `R`'s failure under
   `H` (first torn entry `≥ m+1 ≥ s.1+2`, `R.last ≥ G.last`), `G` is past its end with `dG` off: fails. So N2
   holds wherever that step never occurs.

**The one open lemma (junk).** "An own record `m ≤ commit` is never above `R.b` while `R` is in drop/on mode",
and strong `J` at a round start (`σA.last ≤ (fold_c A).last` for `c ≥ c_A`). Argument sketch: drop/on mode starts at
a kept record `j` above the commit; raising the commit to `≥ m > j` needs a full `Save` with commit `≥ m`, so the
discipline's last `≥ m`; it got there by entries contiguous from `σ.last + 1`; if `σ.last < j` one of them is `≤ j`
and clears `dR` (and restores `J`/`H`). The gap: `σ.last ≥ j` at the mode's start, i.e. the round's read `σA`
holding entries at or above a record it filtered (junk in the read itself). Needs "a read's entries never exceed a
later fold's" (no junk survives into `σA` beyond `fold_c A`), by induction over `Reach`; not done.

### R3-22 handoff

**State.** HEAD = this commit, on `2695dd2a84`. Lean unchanged since R3-21 (two marked `sorry`s, N1 `tSim_commitLe`,
N2 `tSim_readOk`, `ReadsBack.lean`). No build, no lean-check server left.
**Next, in order.**
1. Before more paper: a brute-force search for an N2 (and N1) counterexample. Write a small enumerator (Python or
   Go over `ref.go`'s `walRead`/`walReadFrom`) of `Reach` histories: 2-3 rounds, indices ≤ ~12, ops = `tDSave`,
   own record, received record + `Save`, torn images; check `walReadAt I k s` for every `k ≤ walOpenPos`, valid `s`
   against `walRead I`, and `walCommitLe`. The junk lemma above is the target; a hit is a hard stop (report it).
2. If none: prove the junk lemma on paper (induction over `Reach`, generalizing to `fold_c A` for `c ≥ c_A` with
   "succeeds with strong J, or fails after a record filtered at `c`"), then Lean in this order: Lemma A
   (`walOpenPos`/`walNameBound` ⇒ prefix facts), Fact S, `J*` step lemmas, `H` step lemmas, N2. Add
   `¬ walHasMaxIdx I` as an internal premise of `tSim_readOk`/`tSim_readsBack` (callers: `RestartOk`).
3. N1 by the same induction (`J` gives `R.commit = σ.commit ≤ σ.last ≤ R.last` on every prefix outside drop mode;
   in drop mode `R.last` can be `< commit`: the junk lemma again).
4. Then R3-21's list: `MemberSim`, R3-17's remaining files, `gen-link --durable`, leaves build on fk-lean2.

## R3-23 (2026-11-29): the brute-force search is clean; no Lean

**Coordinator decisions on R3-22's asks** (decided by etcd-grove-03, 2026-11-29).
1. The internal premise `¬ walHasMaxIdx I` on `tSim_readOk`/`tSim_readsBack` is accepted, provided every caller
   in this branch discharges it from `RefLemmas.tHistWf_noMax`. Checked: the only caller outside `ReadsBack.lean`
   is `RestartOk.tCandOk_readsBack` (`tSim_readsBack hc.2.2.2.2.2.2 hc.1`), and `tCandOk` holds `tHistWf
   (tCandHist o c)` (`hc.2.2.2.2.2.1`); the image's `¬ walHasMaxIdx` follows as `tRead_of_readAll` already does
   (RestartOk.lean:144-146: `tImgs_complete`, `tHistWf_of_mem_tImgs`, `tHistWf_noMax`). `tSim_restart` has no
   caller outside the file. Condition met; the premise is not added yet (no Lean this session).
2. Search before more paper: done (below).

**The model** (`/shared/tmp/r3-23/walmodel.py`, every definition cited to its Lean file:line in the header; not
committed): `readEnt`, `walSnapDisc`, `walFoldChkFrom`, `walKeep`, `walRead`, `walLastHS`, `walSaveSnap`,
`walCommitLe`, `walValidSnaps`, `walNewestPair`, `walLastSnapPos`, `walLastIdx`, `walCutPos`, `walRelGuard`,
`walGuardPos`, `walNameBound`, `walOpenPos`, `walReadAt`, `walReadAllOk` (at `cut = 0`, the weakest), `walImg`;
the enumerator (`search.py`) builds `TDisc` (`tDSave`, `own`, `recv`) from each reached `σA`, `tSim`'s trailing
received record, every image at mark `|A|` (all `j`, all torn prefixes), and `Reach` (images with `walReadsBack` and
`walRead = some`). Abstractions: an entry is its index; a hard state is the zero record or a nonzero one by its
commit; a snapshot's term is its index; no index is `2^64-1`. Entry lists of a `Save`: contiguous, length ≤ 3.
**Validated** on the packet's histories (`validate.py`): R3-16 `walRead = ⟨c3, base 3, [4,5]⟩`, `walCommitLe`;
R3-20 `I1`, `A` base 5 `[6,7]`, `I` `⟨c10, base 10, []⟩`; R3-21's risky example `walRead = none` and no
`walReadAllOk`; R3-22's `A` `σA = ⟨c8, base 5, [6,7,8]⟩`, fold at `c = 10` fails. All as computed by hand there.
Chains (`targeted.py`, MAXI 9): R3-20's and R3-22's histories (compressed to indices ≤ 7: `[snap2, save(c2,[3,4]),
snap5, save(0,[6,7])]` then `snap6, save(0,[7])`, resp. `save(c4,[5]), snap6, save(0,[7])`) are reached by the
enumerator round by round, and a round from each is clean. **Mutation check** (`mutant.py`): with `walRead`'s flag
forced off (the pre-fix reader), N2 fires (115 of 7890 round-1 images); the check can fail.

**Coverage and result.** N1 (`walRead I = some ⇒ walCommitLe I`), N2 (some `walReadAllOk I 0 s σ'` ⇒ `walRead I ≠
none`), and the junk lemma's checkable parts, at every image of every enumerated history:
- MAXI 4, 2 rounds, 2 `TDisc` steps per round: 1.44M images (1,395,639 reached states); 0 violations.
- MAXI 7, 2 rounds (exhaustive), 2 steps per round, `Save`s of ≤ 3 entries: 7,742 round-1 restarts, 32.0M
  histories, 33.6M images, of which 382k with `walRead = none` (the N2 cases): **N1 0, N2 0**.
- MAXI 9, 3 rounds, 2 steps per round, rounds 2 and 3 each from a random sample of 3000 restarts (of 16,057 and of
  8,987 collected, at most 3 per start): 34.7M histories, 36.4M images (359k with `walRead = none`): **N1 0, N2 0**.
The junk lemma, as checked: (JL1, "strong J at a round start") for every image of `A ++ B'` at commit `c`, the fold
of `A` at `c` either succeeds with `R.commit = σA.commit ∧ σA.b ≤ R.b ∧ σA.last ≤ R.last`, or fails after a record of
`A` kept at `c` and filtered at `c_A`: 0 violations; also for every `c` in `[c_A, MAXI]` on all 1.4M reached states
of the MAXI 4 run (`invcheck.py`, 4.5M pairs). (JS) along this round's complete disciplined operations, the fold of
the image at `c` keeps that strong `J` against the discipline's `σ` (never needs the flag), and never fails: 0
violations. So R3-22's risky step (an own record turning `dR` off with `R.last < σ.last`) never occurs. My first
literal reading of the junk lemma ("a kept record `R.b < m ≤ R.commit` while the flag is on") is violated, but
harmlessly: the flag stays on after a received record while `R` appends in range (`[snap1, save(c2,[2,3]),
snap2]`); it is not the lemma R3-22 meant.

**What the search says about the proof's invariant.** Round start: `Inv(A, σA)` := for every `c ≥ c_A`, (i) every
succeeding prefix of the fold of `A` at `c` has commit ≤ last (CL), and (ii) the fold of `A` at `c` satisfies strong
`J` against `σA`, or fails after a record in `(c_A, c]`. Both hold on every reached state checked (`invcheck.py`,
`invcheck2.py`: CL 4.5M pairs, 0). Inside a round strong `J` against `σ` is preserved by `tDSave`, `own`, `recv`
(checked on paper this session: entries `e ≤ σ.last + 1 ≤ R.last + 1`; `own` `m ≤ commit` moves both bases or only
`σ`'s below `R.b`; `recv` `m > σ.last ≥ commit` clears both or only `σ` below `R.b`), and gives N1 inside `B`
(`R.commit = σ.commit ≤ σ.last ≤ R.last`; the torn tail's entries are `> commit`). **The induction step's gap**: to
get `Inv(I, σI)` one needs the fold of `I` at `c` against the fold at `c_I` (`σI`), and both are only related to the
discipline's `σ`. The *pairwise* strong form ("for `c_A ≤ c1 ≤ c`, fold at `c` strong-`J` against fold at `c1`") is
**false** (34 hits at MAXI 4: `A = [snap1, save(c1,[]), snap2, save(0,[3,4]), snap3]`, `c1 = 2`: base 2 `[3,4]`; `c = 3`:
base 3 `[]`); its weak form `J*` (`R1.last ≤ R.last ∨ dR`) holds on all 10.6M pairs. So the induction should carry
`J*` pairwise and recover strong `J` at `c1 = c_A` (where the read is junk-free).

### R3-23 handoff

**State.** HEAD = this commit, on `7b583c89d3`. No Lean edited this session (the two marked `sorry`s, N1
`tSim_commitLe` and N2 `tSim_readOk`, unchanged in `ReadsBack.lean`); no build, no lean-check server started.
The search tools live in `/shared/tmp/r3-23/` (`walmodel.py` with file:line citations, `search.py MAXI ROUNDS
BSTEPS ESLEN NONCONTIG FCAP RSAMP`, `validate.py`, `targeted.py`, `mutant.py`, `invcheck.py`, `invcheck2.py`; the
runs' logs `run-7-2-2.log`, `run-9-3-2.log`). Not covered by the search: `Save`s with non-contiguous entries
(`NONCONTIG=1` exists, not run), more than 2 `TDisc` steps per round, indices above 9.
**Next, in order.**
1. The paper proof of the round-start invariant by induction over `Reach`: `Inv(A, σA)` := for every `c ≥ c_A`,
   CL (every succeeding prefix of the fold of `A` at `c` has commit ≤ last) and, for `c_A ≤ c1 ≤ c`, the fold at `c`
   is `J*` against the fold at `c1` (`commit` equal, `b ≤`, `last ≤` or the flag on) or fails after a record in
   `(c1, c]`; strong `J` (no flag) at `c1 = c_A`. The search supports each clause (above); the pairwise strong form
   is false (example above). The step: strong `J` against the discipline's `σ` through `B` (on paper above), the
   torn tail, then from `J*` at `c_I` and at `c` to the new pair. Recover strong `J` at `c_I` from `σI` being
   junk-free (`c_I ≥` every applied record).
2. Then the Lean as R3-22's handoff item 2 (Lemma A from `walOpenPos`/`walNameBound`; Fact S; the `J*` step
   lemmas; `H`; N2), with `¬ walHasMaxIdx I` added to `tSim_readOk`/`tSim_readsBack` and discharged in
   `tCandOk_readsBack` as `tRead_of_readAll` does (decision 1); then N1 from CL and strong `J` along `B`.
3. Then R3-21's list: `MemberSim`, R3-17's remaining files, `gen-link --durable`, the leaves build on fk-lean2.

## R3-24 (2026-11-29): the round-start invariant on paper (one-sided, no pairwise clause)

Notation as R3-22/R3-23: `F_c(H)` = the fold of `walFoldChkFrom walFresh` over `H` filtered at `c`; `c_H` =
`walLastHS H`'s commit; "seen in `(a, c]`" = a snapshot record of index in `(a, c]` occurs (kept at `c`) before the
point considered. `σ` the discipline's state (`TDisc`).

**The invariant** (replaces R3-23's pairwise `J*`): `Inv(A, σA)` := for every `c ≥ c_A`, either `F_c(A)` fails
after a record seen in `(c_A, c]`, or `F_c(A) = R` with
`R.hs = σA.hs ∧ σA.b ≤ R.b ∧ σA.last ≤ R.last ∧ (R.last = σA.last ∨ σA.last < R.b)` (strong `J` plus the
**junk bound JB**: junk beyond `σA`'s end only above a base past it); and CL (every succeeding prefix of `F_c(A)` has
commit ≤ last). Checked on reached states (`/shared/tmp/r3-24/jb.py`, MAXI 4: 4.5M pairs, JB 0 violations; the
rest is R3-23's JL1/CL). JB implies the strong pairwise form for `c1 ≤ σA.last` (`invcheck3.py`, 10.6M pairs,
0): `F_{c1}(A).b ≤ c1 ≤ σA.last` rules out JB's second disjunct.

**Two generic facts.** (G1) `R.b` is the largest applied record index (or 0), so `F_c(H).b ≤ c`, and `F_c ⊇ F_{c1}`'s
records for `c1 ≤ c`: `F_{c1}.b ≤ F_c.b`. (G2) Up to the first record seen in `(c1, c]`, `F_c` and `F_{c1}` apply
the same operations, so they are equal (state and flag) or fail together.

**Step** (`I` an image at the mark of `A ++ B` or `A ++ B ++ [snap m]`, `I = A ++ B'`, `c ≥ c_I ≥ c_A`):
1. *Body (`T`, per disciplined op, `R = F_c` at the op's start, all body records kept: own `m ≤ σ.commit ≤ c_I`,
   received `m ≤` the next `Save`'s commit `≤ c_I`).* `T(R, σ)` := strong `J` ∧ (`R.last = σ.last ∨ σ.last < R.b`).
   Entry `e` (`σ.commit < e ≤ σ.last + 1`): `R` takes it in range or clears (`e ≤ R.b`); cases `e ≤ σ.b`,
   `σ.b < e ≤ R.b`, `e > R.b` give `T` again (if `R.b = e` the first disjunct, if `R.b > e` the second). Hard state:
   both. Own record (`m ≤ σ.commit ≤ σ.last ≤ R.last`): lasts unchanged, bases `max`; JB's second disjunct makes it a
   no-op on `R`. Received record (`m > σ.last`): `m ≥ R.b` resets `R` to `σm`'s shape (base `m`, `[]`); `m < R.b`
   leaves `R` with `R.b > m = σm.last`. `R` never fails (entries in range or `≤ R.b`); the flag is never used.
2. *Torn tail, record kept or none:* the same steps from the torn state (`tDSave_torn`).
3. *Tail record `m > c` (filtered at `c` and at `c_I`) then torn entries from `m + 1`:* by (G2), if nothing is seen in
   `(c_I, c]`, `F_c(I)` = `F_{c_I}(I)` = `σI`. Otherwise `R1 = F_{c_I}`'s pre-tail state has `R1.last = σ.last < m`
   (step 4's argument) so `σI = R1` (its flag ignores the entries); `R` keeps `R.last ≥ σ.last` and either is
   unchanged with `R.last = σ.last` or ends with `R.b > σ.last`: `Inv`'s disjuncts against `σI`. A failure of `R` here
   is after a seen record.
4. *Conclusion at `c_I`:* `T(σI, σ')` and `σI.b ≤ c_I ≤ σ'.last` (G1, discipline `commit ≤ last`; torn: entries
   `> commit`) force `σI.last = σ'.last`. Then for `c ≥ c_I`: `σI.b ≤ R.b` (G1), `σI.last = σ'.last ≤ R.last`, and
   `T(R, σ')`'s disjuncts are JB against `σI`. A failure of `F_c(A)` after a record seen in `(c_A, c]` but none in
   `(c_I, c]` would fail `F_{c_I}(A)` too (G2), contradicting `σI`. CL: along `B'`, `R.commit = σ.commit ≤ σ.last ≤
   R.last`; in `A`, `Inv(A)`'s CL.
Base: `Inv([], walFresh)` (`F_c([]) = walFresh`).
**What this gives.** N1 = CL at `c_I` for every image (step 1-3 do not need `I` reached). N2: R3-22's `H` argument with
strong `J` against the discipline in place of `J*` (the risky own-record step needed `R` in drop mode, which `T` never
uses) plus Lemma A and Fact S. `T` per op along the body checked too (`/shared/tmp/r3-24/searchT.py`, R3-23's search with JB added to
the JSW check: MAXI 5, 2 rounds, 3 steps, non-contiguous `Save`s, 400 round-2 starts, 75.7M images: 0).

**The extra search** (R3-23's recommendation; `/shared/tmp/r3-24/run-6-3-3-nc.log`: `search.py 6 3 3 3 1 800 3`, MAXI 6,
3 rounds, **3** `TDisc` steps per round, **non-contiguous** `Save` entries, round 2 from 800 of 370,541 restarts, round
3 from 800 of the 2,399 collected): 332.9M histories, 345.6M images, **N1 0, N2 0**, JL1 0, JSW/JSS (strong `J` along the body) 0, BFAIL 0; 15 min wall. (JL2 is R3-23's harmless literal reading.)

**Lean** (`09044a183a`, `etc/lean-check.py -a`, kernel included, on fk-lean2: 0 errors, the two marked `sorry`s only):
`tJ` (`T` on bases and lasts) and `tJ_readEnt`/`tJ_readEnts`: an entry (resp. a `Save`'s entries) `σ` folds with the
flag off keeps `T` and never fails on `R`, whatever `R`'s flag (step 1's entry case).

### R3-24 handoff

**State.** HEAD = this commit. `ReadsBack.lean`: the two marked `sorry`s (N1 `tSim_commitLe`, N2 `tSim_readOk`)
unchanged; new `tJ`, `tJ_readEnt`, `tJ_readEnts` above them. No statement, `TDisc`, `TopLevelDefs`, axiom or trusted
change; `¬ walHasMaxIdx I` not added yet (decided, see R3-23). No lean-check server left on fk-lean2.
**The plan changed** (above, "R3-24"): the invariant is one-sided, `Inv(A, σA)` = strong `J` + JB against `σA` at
every `c ≥ c_A` (or a failure after a record seen in `(c_A, c]`), plus CL; no pairwise clause. R3-22's `J*`/drop-mode
case does not arise (`T` never uses the flag). Each clause checked by the tools (jb.py, invcheck3.py, searchT.py).
**Next, in order** (all in `ReadsBack.lean` or a new `ReadsBackInv.lean` beside it):
1. `T` for records: own (`walSaveSnap` with `m ≤ σ.commit`) and received (`m > σ.last`) on `R` and `σ`, then `T`
   through one `TDisc` step (`walFoldChkFrom R [op]` from `tJ_readEnts`, hard state via `phsNext` both sides), then
   through `TDisc` (induction), with `R.hs = σ.hs`.
2. G1 (`F_c(H).b ≤ c`, `F_{c1}.b ≤ F_c.b`: an induction on `walFoldChkFrom` with `walSaveSnap`'s base) and G2 (no
   record in `(c1, c]` ⇒ `H.filter (walKeep c) = H.filter (walKeep c1)`; the prefix form "up to the first seen
   record" as a `List.span`/split lemma).
3. `Inv` as a def; `Reach A σA → Inv A σA` by induction (step 4 of the paper; the torn tail via `tDSave_torn`, the
   filtered tail record by G2).
4. N1 = CL at `c_I` from step 3's body/tail lemmas (images need not be reached). N2: Lemma A, Fact S, `H` (R3-22
   item 4 with `T` for `J*`), the premise `¬ walHasMaxIdx I` on `tSim_readOk`/`tSim_readsBack`, discharged in
   `RestartOk.tCandOk_readsBack` as `tRead_of_readAll` does (RestartOk.lean:144-146).
5. R3-21's list (`MemberSim`, R3-17's files, `gen-link --durable`, leaves build).

## R3-25 (2026-11-29): N1 proved in Lean; the decided premise added; N2 not started

**Lean** (all in `ReadsBack.lean`, above the two theorems; `etc/lean-check.py -a`, kernel included, on fk-lean2:
0 errors, one `sorry` left, the marked N2 `tSim_readOk`). The plan of "R3-24" as written, with two simplifications:
- `tT R σ` := `R.hs = σ.hs ∧ tJ …` (`T` on states). Per operation: `tT_save` (any `R` flag, from `tJ_readEnts`),
  `tT_own`, `tT_hi` (a record above `σ.last`: `R`'s base ends past `σ.last`, and `T` against `σ`'s record); through
  `TDisc`: `tT_disc` (fold succeeds, `T` at the end, commit ≤ last on every prefix, every record ≤ the end's commit).
- `tBody σ0 I'` (steps 1-3 for an image `I'` of the round's body): a discipline state `σ'` (commit ≤ last, its commit
  the image's, `≥ σ0`'s) such that from any `R` with `tT R σ0`, at every `c ≥ σ'.commit`, the kept records have
  commit ≤ last on every prefix and, **where the fold succeeds**, end with `tT _ σ'`. Cases `tBody_full`,
  `tBody_torn` (`tDSave_torn`), `tBody_tail` (a record above `σ1.last`, kept or not, then nothing or torn entries
  above it: `tT_tornHi`, entries `> σ1.last + 1`); `tBody_img` (induction on `TDisc`), `tBody_imgT` (`restartT`).
  Simplification 1: step 3's "filtered tail" case needs no G2 inside the body: the body only claims `T` where the
  fold succeeds, and the step handles failure separately.
- G1 `walFold_b_le_c`, `walFold_b_mono` (from `walFoldChkFrom_b_rec`/`_b_cases`); G2 `filterKeep_congr` (whole list).
- `tInv A σA` (simplification 2): the failure disjunct is "the fold at `c` fails and `A` has a record in `(c_A, c]`"
  (no position). Enough for the step: if `I` has no record in `(c_I, c]`, G2 on all of `I` gives `F_c(I) = σI`;
  otherwise `I`'s failure disjunct is immediate. `tInv_step`, `Reach.inv` (`tInv`, commit ≤ last, `σA.hs = walLastHS A`).
- **N1 `tSim_commitLe` proved** (`tBody_commitLe`: `tBody_at` gives the prefix through `A` with `tT` against `σA`).
- Decided premise added: `¬ walHasMaxIdx I` on `tSim_readOk`, `tSim_readsBack`, `tSim_restart`; discharged in
  `RestartOk.tCandOk_readsBack` as `tRead_of_readAll` does (`tImgs_complete`, `tHistWf_of_mem_tImgs`, `tHistWf_noMax`).
- `RestartOk.lean` is **not checked**: building it (fk-lean2, `lake build …RestartOk`, flock + 55G cap) fails at
  `RefLemmas.lean:96` (`List TEnt` vs `List EntryM`), a pre-existing port gap (R3-17's list), unrelated to this change
  (`RefLemmas` names no `tSim`). The edit is the three lines `tRead_of_readAll` already uses.

### R3-25 handoff

**State.** HEAD = this commit. `ReadsBack.lean`: N1 proved; one marked `sorry`, N2 `tSim_readOk` (now with
`hmax : ¬ walHasMaxIdx I`). No `TDisc`, `TopLevelDefs`, top-level statement, axiom or trusted change; no new
`sorry`. `RestartOk.tCandOk_readsBack` discharges `hmax` (unchecked: `RefLemmas` does not build yet). No lean-check
server left on fk-lean2.
**What N2 can use now.** `Reach.inv` (for `A`): at `c = c_I`, `tBody_at` gives `R1 = F_{c_I}(A)` with `tT R1 σA` and
the rest of the fold; `tBody_img`/`tBody_imgT` give, for the body, `tT` against the discipline's `σ'` wherever the
fold succeeds, and every prefix commit ≤ last. Strong `J` = `tT` (R3-22's `J*` is not needed: `T` never uses the
flag). N2 = "`walReadAt I k s` succeeds ⇒ `F_{c_I}(I)` succeeds".
**Next, in order.**
1. Lemma A (R3-22 item 1): from `k ≤ walOpenPos I s.1` and `¬ walHasMaxIdx I`, `k ≤ walNameBound I s.1 false`, so
   every record before `k` is `< s.1 ≤ c_I`, the last entry before `k` is `< s.1`, and `F_{c_I}(I.take k).last < s.1`.
   Look first at `WalReadAllPost.walReadAllOk_walRead`/`walReadAllOk_read0` (they use the same `walOpenPos` facts).
2. Fact S (item 2) and `H` (item 4) as step lemmas on one operation, `R` (from fresh, at `c_I`) against `G` (from
   base `s.1` at `k`): entries, kept records `< s.1` at/below or above the commit, the record `= s.1` (Fact S).
   The risky own-record step of item 4 needs `R` in on-mode with `R.b < m ≤ commit`: rule it out with `tT` (the
   on-mode starts at a record above the commit; `tT` against the discipline bounds `R.last` below).
3. N2 from 1-2 along `I.drop k` (`walReadAt`'s fold) with `tSim`'s cases as in `tSim_commitLe`.
4. R3-21's list: `RefLemmas` (blocks checking `RestartOk`), `MemberSim`, R3-17's files, `gen-link --durable`,
   the leaves build.

## R3-26 (2026-11-29): Lemma A in its true form; RefLemmas and RestartPure ported; N2 harder than planned

**Lean** (fk-lean2, `etc/lean-check.py -a`, kernel included, 0 errors each):
- `ReadsBack.tLemmaA` (+ `tG0`, `walReadAt`'s start). **R3-22's Lemma A is false as stated**:
  `walLastIdx (I.take k) + 1 ≤ s.1` does not follow from `k ≤ walOpenPos I s.1` (the name bound's witness `b0 ≥ k`
  bounds `walLastIdx (I.take b0)`, and the last entry is not monotone: a `Save` with lower entries between `k` and
  `b0` truncates). The true form is C2's `walPairSt s.1 τ (tG0 I k s) ((I.drop k).filter …) d false`, where `τ, d`
  is the read's fold of the records before `k` **if it succeeds**: synced, or the fixed fold empty with a `Save`
  with entries ahead (`walNEBefore`); hard states equal; `τ.b < s.1` (for `k > 0`). Proof = `walReadFrom_eq`'s.
  Plan statements unchanged (no stop).
- `RefLemmas.lean` ported to the flagged reader: `absSt`, `tReadEnt_abs`/`tReadEnts_abs` over `List TEnt × Bool`,
  `tSnapDisc_agree`, `tFoldChkFrom_abs` (any flag), and the step lemmas now over a new `tFoldChkD` (the tester's
  `walFoldChkD`): `tFoldChkFrom_eq_D`, `tFoldChkD_append`, `tFoldChkFrom_append` (flagged), `tFoldChkD_take_succ`,
  `tFoldChkD_snap`, `tFoldChkD_save`, `tReadEnts_take_succ`, `tFoldChkD_prefix_none`, `tReadEnts_prefix_none`
  (renamed from `tFoldChkFrom_*`; their users `walFoldChk.lean`, `walReadFrom.lean` are R3-17's unported files).
- `RestartPure.lean`: `tReadEnt_sub`, `tReadEnts_sub`, `tFoldChkFrom_ents_sub` over the flagged state.
- `RestartOk.lean` checks (`tFoldChkFrom_hs` over any flag): **R3-25's `hmax` discharge in `tCandOk_readsBack` is
  now checked**. Fact S, `H`, N2 not started in Lean.

**N2: what the plan misses (on paper, for the next session).**
1. `tBody` states `tT` only at the end of a body, where the fold succeeds. The `R`-vs-`G` step (`H`, R3-22 item 4)
   needs `R` against the discipline at every intermediate point (to rule out the own-record step in on/drop mode,
   and to know where `R` can fail): with only `walPairSt` and `walCommitLe`, case 2 of `walPairSt` (`R.last < M`,
   `dR` off after an entry `≤ R.b`) lets an entry `R.last+1 < e ≤ M` fail `R` while `G` resets. So N2 is an
   induction over `TDisc` carrying `(R, G, σ)` jointly (`tBody_img`'s shape, a `tBody2` with `tT R σ ∧ H R G` at each
   step boundary), not a corollary of `tBody`.
2. The read position `k` may lie inside the round's start `A` (`k ≥ cut` only). Over `A` there is no discipline,
   only `tInv`. Then `G` starts inside `A`, and `tInv` must carry the `G`-relation too (for every `k`, `s` of an image
   of `A`'s own round) — or show `k ≥ |A|` does not lose generality. Decide this first; it may be the real gap.
3. Useful and cheap: `walCommitLe` of every `tSim` image at its commit holds without `hr` (`tInv`'s first conjunct
   plus `walCommitLeFrom_appendN` when `A`'s fold fails, `tBody` otherwise): `tBody_commitLe` minus `tBody_at`.

### R3-26 handoff

**State.** Branch `row3-item3-wip/2026-11-28`, HEAD = this commit. `ReadsBack.lean`: N1 proved, `tLemmaA` proved, one
marked `sorry` (N2 `tSim_readOk`). `RefLemmas`, `RestartPure`, `RestartOk` check (`-a`, fk-lean2). No `TDisc`,
`TopLevelDefs`, top-level, axiom or trusted change; no new `sorry`. No lean-check server left on fk-lean2.
**Next, in order.**
1. N2 design (paper, before Lean): points 1-2 above. Search tools in /shared/tmp/r3-23/, r3-24/ can test "N2 with
   `k < |A|`" on 2-round histories quickly; do that first.
2. Then Lean: `H`'s step lemmas against `walPairSt` (`walSaveSnap_pairSt` is the model), Fact S, `tBody2`, N2.
3. Port (R3-17's list): `walFoldChk.lean`, `walReadFrom.lean` (use the new `tFoldChkD_*` lemmas; loop
   invariants gain `d_ptr ↦ d`), `MemberSim`, `walFold`, `walSaveSnap`; `etc/gen-link.py --durable`; leaves build;
   `tcb-report --check`.

## R3-27 (2026-11-29): search clean for `k` inside `A`; N2 designed as a G-invariant (`tGRel`); no Lean

**Search** (`/shared/tmp/r3-27/`: `search27.py` = R3-23's enumerator with every `ReadAll` candidate `(k, s)`,
`k ≤ walOpenPos I s.1`, checked pointwise; `search27g.py` adds the `tGRel` checks below; `qa.py` checks the round-level
invariant `tInvG` on reached states; logs `run-*.log`). Coverage of N2 with **`k < |A|`** (`candNA`: candidates on images
whose read fails): almost every N2 case has `k` inside `A` (MAXI 7: 2,044,372 of 2,044,634), so `k ≥ |A|` would lose
generality. Results, all **0 violations**:
- MAXI 7, 2 rounds, 2 steps, non-contiguous `Save`s (exhaustive): 137.2M images, 237.6M candidates (221.0M with
  `k < |A|`), 2.04M N2 cases: N2 0.
- MAXI 8, 3 rounds, 2 steps, 600 sampled starts per round: 5.7M images, 11.8M candidates, 70,572 N2 cases
  (70,380 with `k < |A|`): N2 0.
- MAXI 6, 3 steps per round, non-contiguous, round 2 from 400 sampled starts: 122.7M images, 220.0M candidates,
  1,645,268 N2 cases (1,639,177 with `k < |A|`): N2 0. Its round 3 was stopped unfinished (coordinator's context stop).
Intermediate claims checked on the same runs: **CF** (where `F_c(I)` fails, `c ≥ c_I`, its first failure is at an entry
`e > c+1` after a record `c < m < e`): 0; **TAUFAIL** (the read's fold of `I.take k` fails while `G` succeeds): 0;
**PTFAIL** (from `k`, `R` fails at an op where `G` does not): 0; **C1** (`dR` off ⇒ `G.last ≤ max(M, R.last)`): 0; G's
flag is never on before the record `M` (`gflag` 0); the record `M` merges them when above the commit (`factS` 0). The
unconditional `G.last ≤ max(M, R.last)` is false (on-mode `R` reset by a received record below `M`: `A = [s1, v(c1,[]),
s2, v(-,[3,4])]`, body `s2, v(c2,[]), s3, v(c3,[])`, `k = 0`, `M = 3`), so is `walPairSt` as a step invariant (its case
3 holds there, but case 2 does not bound `G`), and so is `G.last ≤ max(M, σA.last)` at `A`'s end (same example).

**The invariant** (`M = s.1`, `G` the fixed-base fold from `k`, `R` the read's fold at `c`, `σ` the discipline):
`tGRel M σ R G dR dG` := merged (`hs`, `b`, `ents`, flag equal) ∨ (`dG = false ∧ R.hs = G.hs ∧ R.b ≤ M ∧ G.b = M ∧`
(`G.last ≤ max M R.last` ∨ **risky**: `dR ∧ R.ents = [] ∧ R.b < M ∧ σ.last ≤ R.b`)). Checked: at `A`'s end (EA,
σ = σA) and at every body step (GSIG, σ = the step's), 0 at MAXI 4 (3.7M body points, 1.9M ends); `qa.py` below.
A fresh `G` (`hs` the prefix's, base `M`, `[]`, flag off) is `tGRel M σ R G` for any `σ` once `R.b ≤ M`.

**Per-op argument in the body** (`tT R σ` throughout, so `R` takes every disciplined entry in range, never by its flag;
kept records `≤ M` by `M1`):
1. Entry `e` (σ's range, `e ≤ σ.last+1 ≤ R.last+1`): `e ≤ R.b` resets both (`R.b ≤ M = G.b`): `G.last = M`. `e > R.b`:
   `R.last' = e`; `G` resets (`e ≤ M`), takes `e` (`G.last' = e`) or fails. Non-risky after, from either disjunct.
2. Own record `m ≤ σ.commit`: `R.last` unchanged (`m ≤ R.commit ≤ R.last`), `R.b' ≤ M`; `G` ignores `m < M`, keeps
   ents and flag off at `m = M ≤ G.commit`. Risky: `m ≤ σ.last ≤ R.b`, `R` unchanged or (`m = R.b`) flag kept.
3. Received record `m > σ.last`, kept: `m = M` merges (Fact S: `R.commit < M`, both `(hs, M, [])`, flag on); `m < R.b`
   changes nothing (`σ.last = m < R.b`); `R.b ≤ m < M` gives risky (`R = (hs, m, [])`, on; `σ.last = m`).
4. Tail, record `m > σ1.last` filtered (`m > c ≥ M`), torn entries `e > m`: `R` fails only flag off with `e > R.last+1`;
   non-risky gives `G.last ≤ max(M, R.last) < e-1`, so `G` fails (flag off); risky `R` drops (flag on), stays risky.
   Kept tail record: as 3, then the torn entries as 1 (`R` may drop by flag: then `G` resets or fails, or risky stays).
So: **where `R` fails in a body, `G` fails** (or was merged and fails with it), and at the end `tGRel M σ' R' G'`.

**Round level** `tInvG A σA` := ∀ `c ≥ c_A`, `k ≤ |A|`, `M ≤ c` with (M1) kept-at-`c` records of `A.drop k` `≤ M` and
(M2) records of `A.take k` `< M`, and `G0` (`hs = walLastHS (A.take k)`, base `M`, `[]`): the fold of `G0` over
`(A.drop k).filter c` fails, or `F_c(A)` succeeds with `tGRel M σA R G`. Checked on the MAXI 4 one-round reached states only
(`qa.py`, every `c, k, M` allowed: 37,831 checks, 0); the larger `qa.py`/`search27g.py` runs (`runs2.sh`) were not run. Step `tInvG (A ++ I')`: `k ≤ |A|`: `tInvG A` then the body (j = 0); `k > |A|`:
`tInvG A` at `k = |A|` (`G0` over `[]` survives, so `F_c(A)` succeeds), then the body with a fresh `G` at `j = k - |A|`.
The risky disjunct moves from `σ'` to `σI` by `σI.last = σ'.last` (tInv_step's step 4). `k = |A|` is CF's consequence
for the round (no separate CF lemma). **N2** = the same step for an image (no `Reach I`): `walReadAllOk` gives `M = s.1
≤ c_I`, M1 (`walNewestPair` max), M2 (`walNameBound_witness`, `walMaxSnap_mem`; `k = 0` vacuous); `G` succeeds, so `R`
does. Lemma A (`tLemmaA`) is not needed on this route (it is a consequence for the synced case).

**Lean plan** (statements unchanged; all internal): `tGRel`; per-op lemmas 1-4 (`tGRel_readEnt(s)`, `_own`, `_recv`,
`_tail`); a position split of `TDisc` (`TDisc σ0 B σ → j ≤ |B| →` a split at a step boundary, or inside a `recv` after
its record, with `σj = walSaveSnap σ1 m`) so a fresh `G` can start at any `j`; `tBody2` (shapes full/torn/tail as
`tBody_*`); `tInvG` def, `tInvG_step`, `Reach.invG`; N2.

### R3-27 handoff

**State.** Branch `row3-item3-wip/2026-11-28`, HEAD = this commit (notes only). No Lean edited: `ReadsBack.lean` has N1
proved, `tLemmaA`, one marked `sorry` (N2 `tSim_readOk`). No statement, `TDisc`, `TopLevelDefs`, axiom or trusted change.
No lean-check server started on fk-lean2 this session. Stopped at the coordinator's context stop.
**Search result.** N2 with `k < |A|` clean on every run above (≈4.8M N2 cases, nearly all with `k` inside `A`), and the
intermediate claims CF, TAUFAIL, PTFAIL, C1 clean. `tGRel` checked along bodies and at round ends (MAXI 4) and as the
round-level `tInvG` on MAXI 4 one-round reached states only.
**Next, in order.**
1. Cheap confidence first: `/shared/tmp/r3-27/runs2.sh` (`qa.py` on `reach-4-2-2.pkl`, `reach-7-2-2.pkl`; `search27g.py
   6 2 2 3 1`); a violation of `tInvG`/EA/GSIG changes the design, not N2 (N2 itself is clean).
2. Lean, in `ReadsBack.lean` (internal only): `tGRel` (merged as equal `hs`/`b`/`ents`/flag, not `StorContents`
   equality: `snap` and the base's term differ); per-op lemmas 1-4 of "R3-27" over `tT` (entries via `tJ_readEnt`'s
   cases; own; received with Fact S at `m = M`; the tail as `tBody_tail`); a split of `TDisc` at any position (a step
   boundary, or after a `recv`'s record with `σj = walSaveSnap σ1 m`); `tBody2` (shapes `full`/`torn`/`tail`, `G`
   related at `j = 0` or fresh at any `j`, `R.b ≤ M`); `tInvG`, `tInvG_step` (risky disjunct moved by `σI.last =
   σ'.last`, extract it from `tInv_step`), `Reach.invG`; N2 from M1 (`walNewestPair` max), M2 (`walNameBound_witness`,
   `walMaxSnap_mem`).
3. Then R3-26's port list (`walFoldChk.lean`, `walReadFrom.lean`, `MemberSim`, …, `gen-link --durable`, leaves build).

## R3-28 (2026-11-29): `tGRel` and the four per-operation lemmas proved; two corrections to R3-27's tail step

**Lean** (`ReadsBack.lean`, a new section above N2; fk-lean2 `etc/lean-check.py -a`, kernel included: 0 errors, the
one marked `sorry` N2 `tSim_readOk` unchanged; commit `ab86990202`):
- `tGEn M Rb Rents dR Gb Gents dG` (merged: same base, entries, flag; or non-risky: `dG = false`, `Rb ≤ M`, `Gb = M`,
  `G.last ≤ max M R.last`), `tGE M σl …` (`tGEn` ∨ risky: also `dR`, `Rents = []`, `Rb < M`, `σl ≤ Rb`), `tGRel M σ R G
  dR dG` := `R.hs = G.hs ∧ tGE M σ.last …`. Same content as R3-27's `tGRel`, risky as its own disjunct.
- Entries / `Save` (op 1): `tGE_readEnt` (an entry `σ` takes flag off: where `R` and `G` take it, non-risky after),
  `tGE_readEnts`, `tGRel_save` (any `Save` `σ` folds flag off, so also a torn prefix via `tDSave_torn`'s `τ`; `R`'s
  success comes from `tT_save`).
- Records: `walSaveSnap_congr` (merged survives any record), `_atBase`, `_hi`, `walSnapDisc_noop`; `tGRel_own` (op 2,
  `m ≤ σ.commit`, `m ≤ M`, needs `σ.commit ≤ σ.last`), `tGRel_recv` (op 3, `σ.last < m ≤ M`; Fact S at `m = M`).
- Filtered tail (op 4): `tGE_readEntHi(s)`, `tGRel_tornHi`: torn entries all `> M + 1` and `> σ.last + 1`; where `G`
  folds them `R` does, `tT` and `tGRel` against the same `σ`.

**Corrections to R3-27's op 4** (statements unchanged; internal only):
1. The filtered tail's entries need `e > M + 1`, not `e > M`: with `e = M + 1`, `G` empty at `M` takes it while a
   non-risky `R` with `R.last < M`, flag off, fails. Holds in every image (`e > m > c ≥ M`).
2. The **kept** tail (record `m ≤ c`, so `m ≤ M` by M1, then torn entries) is false with only `tTailOk`'s `e > m`: a
   non-risky `R` with `R.b > m > σ1.last`, flag off, fails at an entry `R.last + 1 < e ≤ M` where `G` resets. The torn
   entries are a prefix of the received snapshot's disciplined `Save` (from `walSaveSnap σ1 m`), so `tBody2` must keep
   `tDSave_torn`'s `τ` there and use `tGRel_recv` then `tGRel_save` ("as 1" in R3-27). So build `tBody2` from
   `TDisc`'s shapes as `tBody_img` does (its `recv`/`i = 1` case has `hd`), not from `tTailOk`.

### R3-28 handoff

**State.** Branch `row3-item3-wip/2026-11-28`, HEAD = this commit. `ReadsBack.lean`: N1, `tLemmaA`, `tGRel` with the
per-op lemmas above; one marked `sorry` (N2). No `TDisc`, `TopLevelDefs`, top-level, axiom or trusted change; no new
`sorry`. No lean-check server left on fk-lean2 (stopped).
**Next, in order** (R3-27's plan, with the corrections above):
1. Split of `TDisc σ0 B σ` at any position `j ≤ |B|`: a step boundary (`B = B1 ++ B2`, `TDisc σ0 B1 σj`, and `B2`
   disciplined from `σj`: likely a `TDisc`-from-`σj` form, or prove `tBody2` by induction carrying the split), or inside
   a `recv` after its record (`σj = walSaveSnap σ1 m`, then the `Save` alone).
2. `tBody2 σ0 I'` (shapes full / torn / tail-filtered / tail-kept): from `tT R σ0` and `tGRel M σ0 R G` (or a fresh `G`
   at any `j`, `R.b ≤ M`), kept records `≤ M`: where `G`'s fold of the kept records succeeds, `R`'s does, ending
   `tT R' σ'` and `tGRel M σ' R' G'`. Ops: `tGRel_save` (+`tT_save`), `tGRel_own` (+`tT_own`), `tGRel_recv`
   (+`tT_hi`), filtered records leave both unchanged (`m > c ≥ M`, `R`/`G` skip it), tails as above.
3. `tInvG`, `tInvG_step` (risky moved from `σ'` to `σI` by `σI.last = σ'.last`), `Reach.invG`, N2 (M1 from
   `walNewestPair` max, M2 from `walNameBound_witness`/`walMaxSnap_mem`).
4. Then R3-26's port list.

## R3-29 (2026-11-29): N2 `tSim_readOk` proved; `ReadsBack.lean` has no `sorry`

**Lean** (`ReadsBack.lean`, three new sections above N2; fk-lean2 `etc/lean-check.py -a`, fresh, kernel included:
0 errors, no `sorry` in the file; `#print axioms tSim_restart` = `propext, Classical.choice, Quot.sound`; commit
`61fd4439a4`). R3-27's plan with R3-28's corrections, in this form (statements unchanged; all internal):
- `tGR M R G dR dG`: `tGRel` with the risky disjunct's `σ.last ≤ R.b` read as `R.last ≤ R.b` (a risky `R` is
  empty, so equivalent under `tT R σ`: `tGR_of_tGRel`, `tGRel_of_tGR`). The invariant and the body's post carry
  no discipline state, so the shape-dependent `σ'` question (τ vs σ1 in the tail) disappears.
- **No split of `TDisc`.** `tPair M c σ0 L σ` states the body from **any position `j` of the unfiltered `L`**:
  if the records before `j` are kept (`≤ c`), `R`'s fold of `(L.take j).filter c` succeeds, and from any `G` with
  `tGR` there, where `G`'s fold of `(L.drop j).filter c` succeeds (its records `≤ M`), `R`'s does with `tT _ σ` and
  `tGR`. Proved by snoc steps: `tStepR`/`tStepG` per operation (`tStep_save`, `_own`, `_recv`, `tStepG_tornHi`),
  `tPair_snoc` (a kept op; past a dropped record only the `G` step is needed, since no later `j` is asked for),
  `tPair_snocDrop`. The "records before `j` kept" premise is what excludes a fresh `G` after a dropped record.
- `tPair_disc`; `tBody2 σ0 I'` (commit ≥ start's, and `∀ c ≥ c_I', ∀ M ≤ c, ∃ σ, tPair M c σ0 I' σ`) for every
  image: `tBody2_full`, `_torn`, `_tail` (received record kept: `tStep_recv`; dropped: `tPair_snocDrop`),
  `_tailTorn` (R3-28's correction 2: kept, `tStep_recv` then `tStep_save` on `tDSave_torn`'s `τ`; dropped,
  `tStepG_tornHi` with `e > M + 1`), `tBody2_img`, `tBody2_imgT`.
- `tInvG A` (R3-27's, as an implication: where `G` from `tG0 A k s` folds, `F_c(A)` does with `tGR`); M2 is
  `≤ s.1` (weaker than R3-27's `<`, enough: only `R.b ≤ M` is used). `tGBody`: `k ≤ |A|` by `tInvG A` then `tPair`
  at 0; `k > |A|` by `tInvG A` at `k = |A|` (so `F_c(A)` succeeds; `tT` from `tInv`), then a fresh `G` at
  `j = k - |A|` (`tGR_fresh`: `R_j.b ≤ M` by `walFoldChkFrom_b_le`, the hard states by `walHsStep_filter`).
  `tInvG_step`, `Reach.invG` (`tInvG_nil`).
- N2: `tReadAt_M1` (`s.1 ≤ c_I`, kept records after `k` `≤ s.1`, from `walNewestPair_mem`/`_max` on
  `walValidSnaps`), `tReadAt_M2` (`tLemmaA`'s first half), then `tGBody` at `c = c_I` with `G = walReadAt`'s fold.
- Unused now: `tLemmaA` (N2 does not go through it). Kept; a cleanup candidate.

### R3-29 handoff

**State.** Branch `row3-item3-wip/2026-11-28`, HEAD = this commit. `ReadsBack.lean`: N1 and N2 proved, no `sorry`;
`tSim_readsBack`, `tSim_restart`, `tSim_restartRead` rest on the standard axioms only (in this file). No `TDisc`,
`TopLevelDefs`, top-level, axiom or trusted change; no new `sorry`/opaque. No lean-check server left on fk-lean2.
Not checked: anything importing `ReadsBack` (`RestartOk.lean` still blocked by `RefLemmas.lean:96`, R3-25's note).
**Next, in order.**
1. R3-26's port list: `RefLemmas` (unblocks checking `RestartOk.tCandOk_readsBack`, which discharges `hmax`),
   `walFoldChk.lean`, `walReadFrom.lean`, `MemberSim`, R3-17's files, `etc/gen-link.py --durable`, the leaves build.
2. Cleanup (optional): `tLemmaA` unused; `tBody` (N1) and `tBody2` overlap (N1 could read `tPair` at `j = 0`).

## R3-30 (2026-11-29): the port finished; the WAL tester's leaves build green, no `sorry`

**Done** (each `etc/lean-check.py -a` fresh on fk-lean2, 0 errors; one commit each): `walFoldChk.lean` and
`walReadFrom.lean` (loop invariants over `tFoldChkD … false = some (cur, dv)` with `d_ptr ↦ dv`; the entry loop over
`foldlM (tReadEnt b) (cur.ents, dv) = some (x, dd)`; `walSnapDisc` called before `walSaveSnap`, a new callee
`wp_walSnapDisc`); `MemberSim` (`tSimAt_commitLe` from `Reach.inv`; `tSimAt_last_lt` from a new
`walFoldChkFrom_last_lt` over the read `Reach.read`; `save_last_lt` and the local `readEnts_consec` over any flag);
`RestartLive` (`tFoldChkFrom_baseTerm` over any flag). `walFold`, `walSaveSnap`, `RestartAu` checked unchanged.
`etc/gen-link.py --wal-tester` (the tester's Link is `--wal-tester`, not `--durable`; `--durable`'s output is
unchanged) regenerated `WalTester/.../etcd/wal/Link.lean`: `walSnapDisc` linked.

**Build** (fk-lean2, flock + MemoryMax=55G, `--packages=.lake/package-overrides.json`): `lake build
WalTester…wal.TopLevelRobustness WalTester…wal.TopLevelWitness`: **Build completed successfully (4426 jobs)**, log
`fk-lean2:~/eg/r330-build1.log`. `etcd_wal_safe`'s `#print axioms` (in that log): exactly the axioms of
`etc/tcb-collections/wal-safe.txt`'s baseline, no `sorryAx`. `etc/tcb-report.py --check` (collection or main) not
run (coordinator's stop); the main `--check` needs the whole tree built.

### R3-30 handoff

**State.** Branch `row3-item3-wip/2026-11-28`, HEAD = this commit. The WAL tester's proof is ported to the fixed
fork reader and its leaves build; no `TDisc`, `TopLevelDefs`, top-level, axiom or trusted change; no new
`sorry`/opaque. No lean-check server left on fk-lean2.
**Next, in order.**
1. `etc/tcb-report.py --collection etc/tcb-collections/wal-tester.txt --check` and `wal-safe.txt --check` on
   fk-lean2 (both need only the WalTester build above; `LAKE_OPTS=--packages=...`). Expected: no diff.
2. The main-tree importers of the R3-12 changes (`WalHist`, `WalLinkPure`, the WAL reader files) beyond the part:
   `etc/importers.py --leaves --git a2bc156ad3^` gives 664 leaves (6538 modules): a full build, with the main
   `tcb-report --check` (expected: only row 3's existing `sorry wal.restartOk_startRK`).
3. Cleanup (optional): `tLemmaA` unused; `gFold_last_lt`, `gFold_commitLe` may now be unused outside `ReadsBack`.

## R3-31 (2026-11-29): F1 fixed, `walFilesC` carries the reader's `walCommitLe Hs`

Approved by coordinator-E on #50 (2026-11-29 05:45Z, item 1). Finding: `/shared/tmp/r3-review/review.md` F1, Go test
`/shared/tmp/r3-review/etcd/server/storage/wal/r3eager_test.go` (`TestR3EagerCommitLe`): with a dangling
`SaveSnapshot(20@2)` inserted into C1's history, the eager `walCommitLeFrom walFresh Hs` holds, the filtered
`walCommitLe Hs` fails, and `walRead Hs` differs from Go's `ReadAll` (`[]` against `[5 6]`).

**How the branch diverged from lean** (coordinator, `/shared/tmp/f1-lean/verdict.md`): lean's `walFiles` asks
`walRead H` and the eager fold to give the same `σ`; with `walReadFacts σ` the filter then drops nothing, so the eager
and filtered commit conditions coincide there and lean is unaffected. Row 3's `walFilesC` dropped the same-σ
requirement (false under the fixed reader when a dangling record is filtered) and kept only the eager condition. The
fix does not restore same-σ; it states the reader's condition.

**Trusted text (direction: a stronger precondition, so the axiom claims less).**
- `walFilesC` (`storage/WalRecsCrash.lean`), pure row: before `walSrvHist d.H = Hs ∧ walRead Hs = some σ ∧
  walCommitLeFrom walFresh Hs ∧ walIdxLe (2 ^ 61 - 1) Hs ∧ …`; after `… ∧ walCommitLe Hs ∧ walIdxLe … ∧ …`. Docstring:
  the reader's fold, the counterexample's failing step, the R3-31 history and lean's difference.
- `srvFilesCH` (`InvRestart.lean`): text unchanged (wraps `walFilesC`); docstring now names `walCommitLe Hs`.
- Docstrings: `bootstrap.wp_proofRestart`'s C1 paragraph (`bootstrapRestart.lean`) no longer says C1 is no longer a
  condition: the pre carries `walCommitLe Hs`, which excludes C1's history and the reviewer's dangling variant
  (citing the test), and every caller discharges it from `HistReadOk`. `InvRestart.lean`'s walcommitle paragraph
  (`srvFiles`) and `bootstrapRestartContract`'s F1 sentence, the contract's inline comment, `InvCrashImage.lean`'s.
- Replace, not both: no consumer reads `walFilesC`'s commit-le (the extraction lemmas are `walFilesC_idxLe`,
  `walFilesAt_readShape`); the eager condition only fed the axiom's pre.

**Not changed (proved, internal):** `Close`'s precondition (`walClose_spec`, `isWalStorage`, `RnNewStorage`'s
`hClose`, WalApi ~145/212/568, RnNewStorage 381) and `walFilesAt` keep the eager `walCommitLeFrom`: it is the open
WAL's `walRecs` invariant (`walHistH_walRecs`, `walOpenedH_walOpened`), not a restart condition. `walFilesAt`'s eager
conjunct now has no consumer (a possible cleanup).

**Callers' discharges.**
- Stop: `rnDurK_take.law` (`InvWalCrash.lean`) gives also `walCommitLe Hs`, proved in `rnDurK_take_law_holds` as
  `HistReadOk` at `j = |Hs|` (`Hhok.2.2.2.1.2 Hs.length Hhok.1 le_refl`, `List.take_length`); `rnWalClosedW`
  (`InvRaftNode.lean`) carries `⌜walIdxLe … Hs ∧ walCommitLe Hs⌝` (onStop's `Hfh.2.2` unchanged); `walFilesAt_walFilesC`
  takes `(hcl : walCommitLe Hs)`, which `StopShutdown.lean` passes from `rnWalClosedW`.
- Crash: `rnDurK_crash.law`'s callback, `walHistH_crash` and `walFilesC_crash` take `walCommitLe (Hs.take j)` in
  place of the eager form; `rnDurK_crash_law_holds` supplies `HistReadOk`'s `Hhr.2 j hnj hjl` (was
  `walCommitLeFrom_take (histReadsK_commitLe Hrk) j`).
- First start: no supplier of `walFilesC` (a first start makes `walOpenedH`/`walRecs`, which keep the eager form);
  nothing to discharge.

**Checks** (fk-lean2, `etc/lean-check.py -a`, 0 errors): WalRecsCrash, WalRecsH, WalRecsHGen, InvWalCrash,
InvWalCrashLaws, InvWalCrashSteps (its `sorry` is row 3's existing `wal.restartOk_startRK`), InvRaftNode,
raftNode__onStop (Spec and Proof), StopShutdown, InvRestart, InvCrashImage, bootstrapRestart, SrvCrash, WalApi,
NewServerRAt, NewServerR. Importers: 2369 modules (`etc/importers.py --count --git HEAD^`), 49 leaves, the whole etcd
cone: the full build.

### R3-31 handoff

**State.** Branch `row3-item3-wip/2026-11-28`, HEAD = this commit. F1 fixed as approved; no new axiom, `sorry` or
opaque; no top-level change. No lean-check server left on fk-lean2.
**Next, in order.**
1. The full build (it covers R3-30's step 2 too: the R3-12 cone and this one), then `etc/tcb-report.py --check`
   (expected: only row 3's existing `sorry wal.restartOk_startRK`) and the WAL tester collections.
2. Possible: `wal.restartOk_startRK`'s `HistReads σ Hs` sorry might use `walCommitLe Hs`, if the axiom's post passed it
   on (it does not today; a trusted-text change, not done).
3. Cleanup (optional): `walFilesAt`'s eager conjunct, and `Close`'s eager premise with it, now feed nothing.

## R3-32 (2026-11-29): `walCommitLe` to the restart (option A); the `sorry` only in the dangling case

(Option B, considered and not taken: put `walCommitLe Hs` into `wal.restartOk`'s body, `⌜walRead Hs = some σ
∧ walCommitLe Hs⌝`, a strengthening of `bootstrap.wp_proofRestart`'s post. Not needed: the restart contract binds
one `Hs` for its pre and post, and the pre's `walFilesC` already carries `walCommitLe Hs` since R3-31, so option
A extracts it on the proof side with no trusted-text change; approved by the etcd_safe lead, #50, 2026-11-29.)

Design `rsk/proposal.md`, option A and its split. **No trusted text changed** (no axiom, `walFilesC`, `bootOkR`,
`wal.restartOk`, `srvFilesCH`).
- `walFilesC_commitLe` (`WalRecsCrash.lean`), `srvFilesCH_commitLe` (`InvRestart.lean`): the pre's `walCommitLe Hs`,
  beside the `_idxLe` twins; `NewServerR` extracts it (`Hcle`) and passes it to `wal.restartOk_startRK` (new argument
  `hcle : walCommitLe Hs`, after `hidx`).
- `rnRestartWal` (defs, `InvWalCrash.lean`; in no axiom: its users are `newRaftNode`'s proved spec and the
  allocation) carries `walIdxLe … Hs ∧ walRead Hs = some σ ∧ walCommitLe Hs` in place of `walIdxLe … ∧ HistReads σ Hs`.
  `wal.restartOk_startRK` is now sorry-free.
- `histOk_restart` takes `walRead Hs = some σ` and `walCommitLe Hs` (the `c0` facts, all it used) for `HistReads`.
- `walNoDangling Hs` (defs): every snapshot record at or below the last saved commit. `histReads_of_noDangling`
  (`InvWalCrashPure.lean`): `walRead`, `walCommitLe`, `walNoDangling` give `HistReads` (the filters agree at every
  `c ≥ c0`).
- `rnRestartAllocK_law_holds` splits on `walNoDangling Hs`: without a dangling record, proved as before (through
  `histReads_of_noDangling`); with one, `rnRestartAllocK_dangling` (`InvWalCrashSteps.lean`), the restart's
  allocation at a dangling history, **the only `sorry` left of row 3**. It states the allocation (not `HistReads`,
  which is false there), so item 3 proves it once `HistReadsK`/`CertBaseK` generalize to the dangling records, and
  deletes it. The C1 caveat of the R3-31 review now concerns only histories with a dangling record.

## R3-33 (2026-11-29): item 3 (`rnRestartAllocK_dangling`) stopped before Lean: it needs more than `HistReadsK`/`CertBaseK`

Brief: generalize `HistReadsK` and `CertBaseK` to histories with dangling snapshot records and delete
`rnRestartAllocK_dangling`'s `sorry`, changing no trusted text. Not done. **No Lean changed; the `sorry` stays.** Generalizing the
two predicates is not enough: no `rnDurInvK` that the allocation can establish is kept by the loop's `Save`
(`rnDurK_save_law_holds`) under the `Save` law's current premises. Reasons, each checked against the code at `6a8d74e095`:

1. **The crash image after a commit-raising `Save` must hold raft's new state with the record revived.** Take a
   dangling record `m` (index `M > c0`) and a later `Save` whose commit `c'` is `≥ M`. That `Save`'s prefix reads with `m`
   revived (base `M`, `walKeep`), and `HistOkK`'s `CrashReadsHold` needs `crashOk`, that is `ImgOk v'.S v'.l` of that
   read (`histOk_save`'s `hr'`/`hok`). `StorageHolds v'.S` at base `M` needs `plogTermAt v'.S.base v'.S.ents M =
   some m.Term'`: raft's durable log after the batch must have the committed term at `M`. The `Save` law gets raft's facts only as
   `WalSaveStep v v' hs es` (`InvWal.lean:576`), which quantifies over records with `ViewOk v σ`. A revived read is not
   `ViewOk v`: its base `M` is above its commit `c0`, and `v.S` need not have `m`'s term at `M`, because the restarted
   log is the one raft had before it received `m`. So the term fact has to come from somewhere else:
   - from `raftState`: `raftState_logView` (`DurableLogView.lean:201`) gives `isCommittedLogLb` of the durable log
     through its commit, which with `m`'s `snapshotValid` (its committed log of length `M`, last term `m.Term'`) gives the
     term. But at the `Save`'s atomic update the invariant holds `raftState (durOf vk) = v.S` (the old state, until
     *enter*), not `v'.S`. On the crashed side it holds no `raftState` at all, and the pure rows must still be
     kept there, because the WAL's updates fire without `notCrashed` (file header of `InvWalCrash.lean`);
   - from raft's `Ready`: `ReadyRestFacts` (`NodeApiVocab.lean:178`) ties the batch's durable log to the committed
     log only on `delivered ++ ce`, whose length can stay below the new commit (`MaxCommittedSizePerReady`), so
     it does not reach `M ≤ c'`.
   So the `Save` law needs a new premise, for example "the batch's durable log through `phsNext … .Commit'` is committed"
   (`isCommittedLogLb` of `(fp ++ v'.S.ents).take c'`, as `raftState_logView` states it of a `raftState`). Raft's loop
   would supply it (`InvRaftNode.lean:522/872`, `rnReadyData`'s `WalSaveStep` row), which needs a fact of raft's
   `Ready` that raft's node API does not export today. That is a change to raft's API, a cross-package spec change and not
   trusted text, but outside "invariant work".
2. **Every read above the last commit must stay readable, which needs the reader's `discarded` flag in the
   invariant.** `HistReadsK` must keep `∃ τ, walReadAt Hs c = some τ` for every `c ≥` the last commit. After `m` is revived,
   `walFoldChkD` leaves `discarded = true` (`walSnapDisc`), and an entry `≤ M` resets it to `false` (`readEnt`). After
   that, a later entry past the end fails the read (`none`). It does not fail in raft, because raft's next entries start at
   most one past its log's last index. Keeping that needs a clause per commit relating the read's final flag to raft's
   log, roughly "`¬ disc → v.S.last ≤ τ.last`" (`walFoldChkD`, not `walReadAt`). That clause must be kept by
   `Save`, by both `SaveSnap`s and by *enter*.
3. **The revived read's entries are raft's once the term matches.** A conditional `RdOk`, as in R3-10, follows from 1 and 2
   plus a `readyDurable` lemma: if the batch's first entry is above `M`, the term at `M` is unchanged. So the
   term flips to `m.Term'` only through a batch whose entries start at or below `M`, and that batch resets the revived
   read's entries (`readEnt`'s `≤ b` case), so everything above `M` is from it. This is pure, and provable once 1 and 2 are
   in place.
4. **`CertBaseK` is the easy part.** `certBaseK_read`'s `SnapFrom` needs a third source, "a dangling record of
   `Hs.take k`". `walHistCertsK` already carries `walDanglingValid cl (Hs.take k)` (`snapshotValid`). The read's
   `walSnapDur sd` also needs `□ sd M` for such a record. `rnRestartAllocK.law` is universal in `sd`, but its only caller
   (`bootstrappedRaft__newRaftNode.lean:224`) passes `fun _ => True`, so the law can take `sd` trivial, or a
   `□ sd` premise for the dangling records. That is an internal change.

**What remains (the plan, in order).** (a) A raft API fact for the `Save`'s premise (item 1), proved in raft's `Ready`
proof, and its row in `rnReadyData` and both `WalSaveStep` producers. (b) `HistReadsK` restated per commit
as `∃ τ d, walFoldChkD … = some (τ, d) ∧ walCommitLeAt … ∧ (¬ d → S.last ≤ τ.last) ∧ (MatchDangling S Hs c →
RdOk …)`, with `recsAt` kept for the live pending snapshot. Then `histReads_save`/`_snapAbove`/`_ownSnap`/`histOk_save`
re-proved, and `histReadsK_read`/`_fold`/`_commitLe` re-derived. (c) `CertBaseK` per item 4.
(d) `rnRestartAllocK_dangling` proved from (b) and (c) at the restart (pure: the fold of `Hs` at each `c`, the flag
clause from `ViewOk`'s `StorageHolds`, `S.last = σ.last`), and `rnRestartAllocK_law_holds` without the split. R3-9
estimated (b)-(d) at 1–2 sessions. (a) is new and as large again, and it changes raft's node API (`etc/api/raft.txt`),
so it needs a decision from the raft owner.

## R3-34 (2026-11-29): option (B) stopped at trusted text: the graceful image cannot hold a revived record

Brief (coordinator-E, #50 7257718570): option (B). Finish (a) from `readyRest_durCommitted` (merged at `975ee7d040`),
then (b)–(d) of R3-33, with no trusted text. Stopped before any Lean. The rule says to stop and report when trusted
text has to change, and it does: some reachable states of the generalized invariant have no graceful stop image.

**The state.** It is R3-10's history with a lagging handed log. (1) F saves `save(C5, 1..12@t1)`, then the received
`SaveSnap(10@t2)` (its `.snap` and `.snap.db` saved first), and crashes before the `Save` of its commit. (2) F restarts
at commit 5 with record 10 dangling: raft's log is `1..12@t1`, the backend index is `≤ 5`. (3) The t2 leader overwrites
from `j ≤ 10`. The `Ready` has `hs.Commit = 15` and `es = j..15`, but its committed entries stop at 6
(`MaxCommittedSizePerReady`; the model allows it, since `ReadyRestFacts` only gives `|delivered ++ ce| ≤ commit`).
F's loop saves `Save(C15, j..15)`, and the apply thread applies 6. (4) F stops gracefully. The WAL now reads with record
10 revived (`walRead`: base 10, entries `11..15`, commit 15), and the backend index is `i = 6`.

Go handles this restart. `ValidSnapshotEntries` keeps 10 (`≤ 15`), the snapshotter loads `.snap` 10, and since
`10 > 6` the bootstrap opens `.snap.db` 10 (`RecoverSnapshotBackend`). The model's graceful image does not allow it:
- `wal.stopImage` (`WalApi.lean:819`) requires `σ.b ≤ uint.nat i`, that is `10 ≤ 6`;
- `rnStopImage` (`InvRaftNode.lean:2427`) and the take law (`rnDurK_take.law`) require `σ.b ≤ |handed log|`, and
  `StopShutdown` turns them into `srvDiskImageAt` (`InvRestart.lean:260`, inside `NewServer.specR`'s pre and the
  `etcdstart` statements).

So no invariant that admits revived records lets `onStop` produce `srvDiskImageAt`. Today the `sorry`'d allocation
claims a `ViewOk` (`σ.b ≤ v.l.length`) that this state violates.

**Trusted text needed (before → after), for a decision:**
1. `wal.stopImage`: `⌜StorageHolds S σ ∧ σ.b ≤ uint.nat i ∧ uint.nat i ≤ σ.commit⌝` →
   `⌜StorageHolds S σ ∧ uint.nat i ≤ σ.commit⌝`. And `srvDiskImageAt`'s directory row
   `⌜γ.snapLoc id = some γd ∧ c ≤ uint.nat i + 1⌝` → `⌜γ.snapLoc id = some γd⌝ ∗ snapRowB2 γ dd σ i γd c`, which is
   `srvCrashImageAt`'s (`InvCrashImage.lean`): the WAL snapshot at or below `i`, or above it with its `.snap.db` saved.
   The graceful restart contract (`bootstrapRestartContract`, axiom `bootstrap.wp_proofRestart`) must then take the
   `.snap.db` case, as `bootstrapCrashContract` already does. Equivalently, retire `specR` for `specC`, as the header of
   `Spec/.../NewServerCrash.lean` proposes (`srvDiskImageAt ⊢ srvCrashImageAt`).
2. To produce that row's second case at the next stop or crash, the image has to carry the `.snap.db` of each dangling
   record. `walDanglingValid cl Hs` gives only `snapshotValid`, and at a restart `sd` is trivial (`newRaftNode` passes
   `fun _ => True`). Proposed: `walDanglingValid` gains `snapSaved γd m.Index'` (and the directory name `γd`). Go:
   etcd saves the `.snap.db` before raft sees `MsgSnap` and the `.snap` before the WAL record, and the fork's purge
   keeps an unopened `.snap.db` (`nonissues/etcd-purge-snapdb-unopened.md`). I have not checked whether the crash
   path (`snapRowB2` after a restarted generation's crash) needs this independently; I expect it does, for the same
   state with a crash in place of the stop.
3. Alternative, a Go change in the fork: the dangling record cannot survive if the received snapshot's `SaveSnap`
   record and its hard state's `Save` go out in one synced write. Then (a)–(d) are moot and so are 1–2, at the price
   of a fork change, its model and its Go example.

**Internal changes, none trusted, that any of 1–2 still needs:** `ViewOk`'s `σ.b ≤ v.l.length`, `ImgOk`'s and the take
law's handed log. The crash law can take its committed log from `raftState_logView`, which covers `σ.b ≤ σ.commit ≤
S.commit`, in place of the handed log. Then (a)–(d) of R3-33.

State: no Lean changed, nothing built. Branch `row3-dangling-i3/2026-11-29` at the coordinator's merge `975ee7d040`
plus this section. The `sorry` stays.

### R3-34 finding: the `sorry` hides a false internal claim

`rnRestartAllocK_dangling` (`InvWalCrashSteps.lean`, `:= sorry`) claims `rnDurInvK` at a history with a dangling
record. Through the invariant's `ViewOk` (`σ.b ≤ v.l.length`) and `rnDurK_take.law`, that claim yields a graceful
stop image (`rnStopImage`, `wal.stopImage`: `σ.b ≤ i`). In the reachable state above, the record is revived
(base 10) and the backend index is 6, so the image is false. So the `sorry` does more than stand for a missing
proof: it hides a false internal claim (`ViewOk` at a revived record). It is unlanded, on row 3's branch line only;
`lean` is unaffected (`lean` has neither the dangling split nor this lemma). The real Go is fine: it restarts from
the `.snap.db`.

### R3-34 decision (coordinator-E #50 7258221404, kaashoek 7258223707)

Options 1 and 2 are taken, option 3 is not. Implementation waits until the before/after texts have been posted, the
go-ahead given, and a fresh axiom review done. Retiring `specR` for `specC` versus patching `specR`: patching is
cheaper. `NewServer.wp_proofC` still has its `sorry` on exactly the `.snap.db` case, plus `σ.commit < i` and
`i < bootLen`, and `bootstrapCrashContract` is an interim `.law` (`CrashInterim.lean`), not an axiom. Retiring
therefore costs the patch's `.snap.db` restart proof, plus the other two crash cases, plus rewiring `etcdstart`'s
restart users. Proposed: patch now, and record the retirement as a follow-up.

## R3-35 (2026-11-29): the four texts implemented (step 1 of option (B)); two labelled `sorry`s, the rest open

Approved by coordinator-E (#50 7258317491). The independent review (`rev-12`) found the texts SOUND WITH FIXES, and
the fixes are applied. `specR` is patched; retiring it in favour of `specC` is a **recorded follow-up**.

**Trusted text (exactly the four):**
1. `wal.stopImage` (`WalApi.lean`) drops `σ.b ≤ uint.nat i`. `_intro` loses its `hb`, and `_elim` gives
   `StorageHolds ∧ i ≤ σ.commit`.
2. `snapRowB2` moves from `InvCrashImage.lean` to `InvRestart.lean`, name and statement unchanged.
   `srvDiskImageAt`'s directory row is now `⌜γ.snapLoc id = some γd⌝ ∗ snapRowB2 γ dd σ i γd c ∗ snapDirInvH …`.
3. `bootstrapRestartContract` is `iprop((□ ∀ case 1) ∗ (□ ∀ case 2))`, with case 2 copied from
   `bootstrapCrashContract`'s second conjunct (`InvCrashImage.lean` 214-241 at `ad02b36fbb`), byte for byte. A
   comment line precedes it.
4. `walDanglingValid (cl) (sl : Option GName) (Hs)` gains `∗ (∀ γd, ⌜sl = some γd⌝ -∗ snapSaved γd m.Index')`
   inside its `□ ∀ m al`. Both images pass `(γ.snapLoc id)`.

**Internal plumbing (not trusted):**
- `walHistCertsK` and `rnRestartWal` take `sl`, and the invariant and its laws use `γn.snapLoc id`.
- `rnBootWal` takes the member id; `newRaftNode`'s spec passes `cv.ID'`, and `NodeStart` passes
  `γr.snapLoc cv.ID'`.
- `wal.restartOk_startRK` takes `sl`.
- `rnWalClosedW` uses `γ.node.snapLoc γ.id`.
- The stop (`StopShutdown`) builds `snapRowB2`'s first case from its old facts.
- `srvCrashImageAt_disk` rebuilds the row's first case.
- `NewServerR` splits the row: the first case goes through as before; the second case is a labelled `sorry`.

**Labelled `sorry`s added (the next steps):**
- (S1) `walHistCertsK_dangling` (`InvWalCrashLaws.lean`): the `snapSaved` of a record saved after the base, which
  is a received snapshot (own snapshots are at or below the commit). To discharge it, the certificates must carry
  `snapSaved` for records saved above the commit, wired from the transport through `rnReadySnap` (`γ.walK.sd`, today
  pinned to `True`).
- (S2) `NewServerR`, the `.snap.db` restart: `bootstrap`'s second case at `(σ, j = σ.b, Ls, Ds)`. **Its post cannot
  be `specR`'s as stated.** `NewServer.specR` fixes the restarted apply state to the pre's `restartKV ρ.rd.kv A` and
  the lease records to `D`'s, but after the `.snap.db` recovery they are the snapshot file's `A'`, `Ds`. Needed (an
  internal spec, not trusted; `etcdstart`'s `memberBuiltR` already quantifies `∃ A`): `specR`'s post becomes
  `∃ (A' : List EntryModel) (D' : backend.Data), ⌜(A', D') = (A, D) ∨ (A.length < A'.length ∧ …)⌝ ∗ srvBuiltR … (restartKV
  ρ.rd.kv A') … ∗ (∃ recs ls mt, ⌜backend.bktEnts ((D'.lookup go!"lease").getD ∅) = …⌝ ∗ …)`, and its callers
  (`etcdstart`'s `Restart`, `StartStop`, `newServerMode`, `NewServerRFacts`, `LeaseApi`, `RestartLeasesOn`) follow.

**Review corrections, recorded:**
- The fork writes and loads **no `.snap` file**: `SaveSnap` writes only the WAL record, and `bootstrap` builds the
  snapshot from it. (R3-34's "loads `.snap` 10" is wrong; the `.snap.db` part stands.)
- **`catchUpWithBackend` caveat.** `bootstrap.go:805-811` writes `SaveSnapshot(ci)` before its `Save`. A crash in
  between leaves a dangling record with no `.snap.db`. That path is outside both contracts, which require
  `i ≤ σ.commit`. When it is covered, `walDanglingValid`'s `snapSaved` must be weakened for such records, as the
  review describes.
- **Trust moves.** `bootstrapCrashContract.law`'s second conjunct becomes derivable from the axiom
  `bootstrap.wp_proofRestart`.
- `nonissues/etcd-purge-snapdb-unopened.md` is updated: the fork's `purgeFile` purges WAL files only, and
  `ReleaseSnapDBs(k)` runs only after a durable record with an index and commit `≥ k`.

**Still open, in order:**
- (S1) and (S2).
- Drop the handed-log condition from `ViewOk`/`ImgOk`/the take law; the crash law takes its log from
  `raftState_logView`.
- R3-33 (a)–(d).

### R3-35 S1 retired (2026-11-29): the generation's received snapshots' `.snap.db`

`walHistCertsK` gains `walRecvSaved sl Hs k` (defs, `InvWalCrash.lean`): every snapshot record at a position
`p ≥ k` that is above the last saved commit of some later prefix has its `.snap.db` saved (`∀ γd, ⌜sl = some γd⌝ -∗
snapSaved γd M`). It is kept by `walHistCertsK_snoc` through `walRecvSaved_snoc`, given what the appended record owes
(`walRecvSavedOp`):
- a `Save` owes nothing;
- the apply thread's own snapshot is at or below the commit, so its obligation is vacuous;
- a received snapshot owes its `.snap.db`, which `rnDurK_saveSnap.law` now takes as a premise. `raftNode.start`
  supplies it from the node API's `nodeSnapLocal` (`readySnap`) and `srvClusterOk`'s `snapLoc` agreement, as
  `ApplyAllSnap` does.

`walHistCertsK_alloc` gets it vacuously, since nothing follows the base. `walHistCertsK_dangling` now proves the
`snapSaved` of a dangling record after the base: the record sits at position `k + i` and is above the prefix `j`'s
commit, which is the witness. Its `sorry` is gone. No trusted text changed.

### R3-35 S2 retired (2026-11-29): the `.snap.db` restart in `NewServer.wp_proofRG`

`NewServer.specR`'s post (and, word for word, `specRAt`'s and `specC`'s) quantifies the restarted state: `∃ A' D',
⌜… ∧ ((A', D') = (A, D) ∨ (A <+: A' ∧ A.length < A'.length))⌝ ∗ srvBuiltR … (restartKV ρ.rd.kv A') … ∗ (lease records of
D')` (ledger entry of 2026-11-29; `newServerMode.wp_proofRestart` takes `A'` as `memberBuiltR`'s log). `bootstrapAtR`
gains the contract's second case at the image (both contracts give it). In `wp_proofRG` the `bootstrap` call is one
non-persistent triple whose post is the restarted image at its witnesses (`i A D mb ct u`; the image's are now
`i₀ A₀ D₀ mb₀ ct₀ u₀`), proved in both cases of `snapRowB2`; the tail is unchanged. The second case: the file from the
directory (`snapDir_take` with the counter raised to `j + 1`, `snapRmM_take`; a later credit from the prologue's
`wp_auto_lc 1`) or from the row (`c = σ.b + 1`); the certificate `srvImage` (auth off, `kvInv_authOn`) at the image's KV
names (`dbImage_kv_congr`); the configuration point by `stop_imageConf`; `A <+: A'` by `srvRLogLb_prefix`; then
`bootstrapAtR`'s second case. New law `storage.snapHeld_restart` (the take's token opened for `bootstrap`; untrusted).
The `sorry` is gone; no trusted text changed.


## R3-36 (2026-11-29): task 1 started: `ImgOk` without the handed log; the crash law's log from raft's

Brief (coordinator-E): drop the handed-log condition from `ViewOk`/`ImgOk`/the take law, then do R3-33 (a)–(d).
**Done (green):** `ImgOk S l σ` is now `StorageHolds S σ`. `l` stays as an argument and constrains nothing. The
crash law's committed log is now raft's durable log through its commit, not the handed log
(`raftState_commitLog`, `InvWalCrashLaws.lean`: `raftState_logViewE` at the crash's mask, then `replayDurAgrees`;
`σ.b ≤ σ.commit ≤ S.commit`). `imgOk_ownSnap`, `imgOk_commitOnly`, `histOk_save` and `histOk_restart` are adjusted
to match. No statement outside the invariant's internals changed. The `sorry` stays.

**Not done: `ViewOk`'s `σ.b ≤ v.l.length` and the take law's.** Dropping them is not local. Only one consumer
needs a fact in their place: the stop. `StopShutdown` builds `snapRowB2`'s first case from `σ.b ≤ |pre ++ A| ≤ i`.
That fact reaches it through `rnDurK_take.law` → `rnStopImage` → `rn_esc_take` → `raftNode.stop.spec` →
`EtcdServer.run` → `stopCleanupImage.spec`. Without it, the stop needs `snapRowB2`'s second case, which needs
`snapSaved γd σ.b` whenever `σ.b` is above the handed log. The certificates alone do not give that: the history
does not mark which snapshot records are own snapshots, and an own snapshot's index is known to be below the
handed log only at the time it was saved.

Proposed fix (internal, not trusted): a persistent row of the body,
`(⌜σ.b ≤ v.l.length⌝ ∨ snapSavedAt sl σ.b) ∗ □ (∀ m, ⌜v.pend = some m⌝ -∗ snapSavedAt sl m.Index')`.
Every step keeps it, and no producer changes:
- a `Save` keeps the base of `recsOf v σ`: either the pending snapshot's base, whose `snapSaved` is a premise of
  `rnDurK_saveSnap.law`, or `σ`'s base, with `v.l <+: v'.l`;
- an own snapshot's index lies in a handed log `l ≤ v.l` (`walCommitLb`);
- the allocation takes `σ.b ≤ |l₀|`, which holds because the restart's `l₀.length = σ.b`;
- a revived record (R3-33 (b)) gets `snapSaved` from `walDanglingValid`.

The take law, `rnStopImage` and the chain above then carry the disjunction in place of `σ.b ≤ |pre ++ A|`.
`StopShutdown` splits on it: the first case as now; otherwise `snapRowB2`'s second case (`i < σ.b`,
`c ≤ i + 1 ≤ σ.b`). `rnStopImage`'s `∃ l'` row then comes from `raftState_commitLog` at the stop (`srvClusterOk`
gives `isCluster`). With the row in place, `ViewOk` can drop the conjunct, because only two proofs use it:
- `walSaveStep_ready`, only for `S.base ≤ |delivered|`. This has to be re-derived, from `ReadyRestFacts` or from
  `DurAgrees`'s premise.
- `histReads_save`, only for `M ≤ commit'`. `StorageHolds`'s `σ'.b ≤ σ'.commit` gives this.

**Then R3-33 (a)–(d)** as planned (R3-33, "What remains"). (a)'s raft fact `readyRest_durCommitted` is on this line.

## R3-37 (2026-11-29): task 1 done: the body's base row; `ViewOk` over raft's base

**Done (green on the VM).** No trusted text, axiom or `sorry` changed; `rnRestartAllocK_dangling` is still the line's
one `sorry`.

- **The base row** (`InvWalCrash.lean`): `snapSavedAt sl i` (`□ ∀ γd, ⌜sl = some γd⌝ -∗ snapSaved γd i`),
  `walBaseIn sl σ k` (`□ (⌜σ.b ≤ k⌝ ∨ snapSavedAt sl σ.base.index')`) and `rnBaseRowK sl v σ` (`walBaseIn sl σ |v.l|`
  and the pending received snapshot's `snapSavedAt`), a new persistent conjunct of `rnDurBodyK` after `rnLogLbsK`.
  Kept by every step through four lemmas: `rnBaseRowK_none` (allocation), `_save` (the base is `σ`'s or the
  pending snapshot's; the handed log grows), `_saveSnap` (the law's `snapSaved` premise), `_ownSnap` (an own
  snapshot's index lies in a handed log `l ≤ v.l`); *enter* keeps `vk.1`.
- **The stop chain** carries `walBaseIn (snapLoc id) σ |pre ++ A|` in place of `σ.b ≤ |pre ++ A|`:
  `rnDurK_take.law` → `rnStopImage` → `rn_esc_take` → `raftNode.stop.spec` → `EtcdServer.run` →
  `stopCleanupImage.spec` (ledger entry 2026-11-29, "the stop's records' base ..."). `StopShutdown` splits: the first
  case as before; otherwise, if `σ.b ≤ i` still `snapRowB2`'s first case, else its second (`j := σ.base.index'`,
  `snapSaved` from the row, `c ≤ i + 1 ≤ σ.b`). `rnStopImage`'s `∃ l'` row now comes from `raftState_commitLog` at the
  stop (`isCluster` from `rnEnvOk`'s `srvRaftLogInv`'s `srvClusterOk`).
- **`ViewOk`**: its third conjunct is now `uint.nat v.S.base.index' ≤ |v.l|` (raft's durable base, not the records':
  same position, so no projection moved). `walSaveStep_ready` uses it directly (`hBn`), and every WAL step keeps it
  (`readyDurable`'s base: unchanged without a snapshot, the snapshot's index `= |l'|` with one). `histReads_save`
  takes `M ≤ commit'` from `StorageHolds`. `ViewOkB v σ := ViewOk v σ ∧ σ.b ≤ |v.l|` is what the allocations take:
  `viewOk_restart` returns it, `rnDurK_alloc.law` takes `σ.b ≤ |v.l|` as a separate premise, and
  `rnRestartAllocK.law`, `rnRestartAllocK_dangling`, `wal.restartOk_startRK`, `NodeStart`'s `Hwvok` and
  `InvNodeStart`'s restart row are over `ViewOkB`. No `TopLevel*` file names any of these.

**Next: R3-33 (a)–(d)**, as in R3-33 "What remains", with the row in place:
(a) `rnReadyData`'s `WalSaveStep` row joined by raft's `readyRest_durCommitted` (`InvNode.lean:1314`: `∃ fp, FullOk
base' fp ∧ commit' ≤ |fp ++ ents'|` and `isCommittedLogLb cl (strip ((fp ++ ents').take commit'))` of the batch's durable
state), supplied at both `WalSaveStep` producers (`InvRaftNode.lean`, the callers of `walSaveStep_ready` and
`walSnapSteps_ready`) and taken by `rnDurK_save.law` as a premise; (b) `HistReadsK` per commit with the reader's flag
clause; (c) `CertBaseK` over the dangling records (a revived record's `snapSaved`, for the row, from
`walDanglingValid`/`walRecvSaved`); (d) `rnRestartAllocK_dangling` from (b), (c), with `σ.b ≤ |l₀|` from `ViewOkB`.

## R3-38 (2026-11-29): (a) done; (b)–(d) stopped: the generalized invariant is false in a reachable state

Brief (coordinator): R3-33 (a)–(d). **(a) done (green, `62899be4bc`)**; (b)–(d) not started in Lean. They cannot be
done as planned, because the state below is reachable and fails the invariant they need. `rnRestartAllocK_dangling` is
still the line's one `sorry`. No trusted text, axiom or `sorry` changed.

**(a).** `durCommitted cl S` (`InvWalCrash.lean`): `∃ fp, ⌜FullOk S.base fp ∧ S.commit ≤ |fp ++ S.ents|⌝ ∗
isCommittedLogLb cl (strip ((fp ++ S.ents).take S.commit))`, which is raft's `readyRest_durCommitted` at the batch's
durable state. It is a row of `rnReadyData` and `rnReadySnap` (at `S'`), supplied by `rn_ready_recv` from `readyRest`'s
last conjunct. `rnDurK_save.law` takes `durCommitted γn.cl v'.S` as a premise, and both `raftNode.start` call sites pass
it. Its proof does not use the premise yet.

**The finding: a dangling record whose term the restarted log already has.** R3-33 item 3 assumed that at the restart
raft's log *mismatches* the dangling record `m` at `M` (R3-10's `t1` vs `t2`), so the term flips to `m.Term'` only
through a batch that starts at or below `M`, which resets the revived read. It can also *match* from the start:
1. F's durable log is `1..12@t1`, commit 5. A leader of term `t_x` overwrites F's *unstable* log at or below 10.
   Before the `Ready` carrying those entries is handed out (raft steps messages while etcd processes the previous
   `Ready`), a leader `t_s > t_x` sends the snapshot `(10, t1)`. Raft lets `M@t1` be committed by `t_s` while `t_x`'s
   overwrite reached only a minority. `raft.restore` checks `matchTerm` over the unstable log (`t_x`'s term at 10), so it
   restores, and the unstable entries never reach the WAL.
2. etcd runs `SaveSnap(10@t1)` and crashes before the `Save`. The restart drops the record (10 > 5): raft is at
   `1..12@t1`, commit 5, and **its term at 10 is `m`'s**.
3. The leader's log agrees through 12, and it commits 11 with no new entry (a commit-only `Save(C11)`).
4. The next restart keeps the record (10 ≤ 11). `ReadAll` clears the entries at the start record (the fork's clearing:
   10 > the commit 5 saved before it). The result is base 10, commit 11, no entries. Raft's `loadState` panics
   ("state.commit 11 is out of range [10, 10]"). Upstream's `ReadAll` does not clear, and reads `11, 12`.

Evidence: `examples/axiomcx/row3reader`, `TestDanglingSnapMatchRevived` (new, passes at the pin). A real crash between
the snapshot's `SaveSnap` and the commit-only `Save` gives `ReadAll` = base 10, commit 11, `[]`. Steps 1–2 (raft
restoring while its durable log matches) are argued from raft's code (`restore`'s `matchTerm`, `unstable.truncateAndAppend`,
the node stepping between `Ready`s), not tested. The model agrees: `walRead` of that history is base 10, commit 11,
no entries, so `walCommitLe` fails at the crash prefix after step 3.

**Consequence.** No invariant that the allocation at step 2 can establish is kept by `rnDurK_save.law` at step 3. The
new prefix's crash read must meet `walCommitLe` and `ImgOk` (`HistOkK`), and it meets neither. So R3-33 (b)'s
"`MatchDangling → RdOk`" is false at the restart itself, where the revived read's entries above `M` are `[]` and raft's
are `11, 12`. The `sorry` therefore hides a reachable failure of the modelled fork, not just a proof gap. This is the
fork's clearing (`wal.go` `ReadAll`, `snap.Index > state.Commit`) meeting a restart that dropped the record. It is a
bug in this project's fork fix, not upstream's, and needs a decision before any more Lean:
- (i) R3-34's option 3: make the received snapshot's `SaveSnap` and the `Save` of its hard state one synced write, so
  that no record dangles. Then (b)–(d) and the dangling machinery are moot.
- (ii) Change the fork's clearing so that the read agrees with the restarted raft. No condition local to the record
  separates step 4 from the case the clearing exists for: a `Save(C10)` right after the `SaveSnap` in the same
  generation, with stale `11@t1, 12@t1` before the record. Both have commit 5 below 10 at the record. So (ii) needs
  the WAL to mark a restart, or bootstrap to drop a record that an earlier restart dropped.
- (iii) Bootstrap refuses (an exit, not a panic) to restart from a read whose commit exceeds its last index. That
  turns the panic into a safe exit, but the Lean invariant would still need a "the read may fail at a revived record"
  case, and the member does not come back.

**Also found (for whoever does (b)):** the take law (`rnDurK_take.law`) and `Close`'s contract (`isWalStorage`'s
`Close`, `walClose_law`, `walHistH_closeAU`) take the *eager* fold (`walFoldChkFrom walFresh Hs = some σ`). With a
record still dangling at the stop (restart, then stop before any commit reaches it), the eager fold revives it and is
not `σ`. `walHistH_closeAU` uses the eager fold only to get `walRead Hs = some σ` (`walRead_of_fold`), so `Close`'s
precondition can take `walRead` directly. This is internal, not trusted.

**Next step:** a decision on (i)–(iii) (coordinator-E / the fork's owner). If (i): a fork change with its Go example,
retranslation, and then `rnRestartAllocK_dangling` becomes vacuous once the restart contract excludes dangling records.
That last part is trusted text, so it needs its own before/after.

**Reproduced end to end (2026-11-29):** [`notes/fork-readall-clearing-panic.md`](../fork-readall-clearing-panic.md).
The setup is a 5-voter scenario with the real raft and SIGKILLed child processes. Steps 1–2 are tested too: raft
restores `10@1` over a conflicting unstable log. A `Save(hs{3,0,13}, [13@3])` revives the record, and the restart
panics with "state.commit 13 is out of range [10, 10]". The test is `examples/axiomcx/readallclearpanic`, which passes
by asserting the panic. Upstream v3.7.2 restarts cleanly from the same sequence. The note also has the fix options:
(ii-a), a durable marker for a dropped record, is proposed in #50.

## R3-39 (2026-11-30): item 3 closed by the drop marker; `rnRestartAllocK_dangling` deleted

With the snapshot-drop marker (R3-38 fix (ii-a), `notes/axiom-review/r3-38-marker-contract.md`) the restart hands
over the history after its drop record (`walRestartHist Hs`), and every read folds the live history (`walLive`). A
restart's history then has **no dangling live snapshot record**, so the case `rnRestartAllocK_dangling` covered is
empty, and the generalization of `recsAt`/`HistReadsK`/`CertBaseK` that R3-33 planned is not needed.

- `walNoDangling Hs` (`InvWalCrash.lean`) now quantifies over `walLive Hs`, the records a read folds (the restart was
  its only user).
- `walNoDangling_restartHist` (`InvWalCrashPure.lean`): `walCommitMono I → walNoDangling (walRestartHist I)`. With the
  drop record written (`walNeedsDrop I`), its commit is `c = (walLastHS I).Commit'` and it drops every earlier record
  above `c`. Without it, no record after the last drop record is above `c` (what `¬ walNeedsDrop I` says), and a
  record before a drop record `d` is live only at or below `d`'s commit, a saved commit (`walCommitMono`), so at most
  `c` (`walCommitMono_take_le`). The drop record keeps `walLastHS`.
- `rnRestartWal` carries `walNoDangling Hs` among its pure facts, proved in `wal.restartOk_startRK` from the files'
  `walCommitMono` (the history before the drop record). `histReads_of_noDangling` takes the live form; its proof
  is unchanged in substance (the reads fold `walLive`).
- `rnRestartAllocK_law_holds` takes `HistReads` from `histReads_of_noDangling` in every case; the `by_cases` and the
  `sorry` lemma `rnRestartAllocK_dangling` are deleted. No trusted text or axiom changed. `walDanglingValid` stays
  as it is (the images' conjunct and its producers are unchanged; the restart no longer needs it for the reads).

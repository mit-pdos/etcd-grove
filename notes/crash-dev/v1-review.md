I couldn't write `/shared/tmp/etcd-grove-d4/crashdesign/REPORT.md`: the Write tool refuses report files from subagents. The summary and the full report are below; to keep the report on disk, paste it there. Nothing was built and nothing in the repository was changed. Go line numbers are at etcd fork `ffcd2bf6` and raft `d2c16c5`, the pins of `d4-hsc-integ`.

## Summary

1. **The developer's argument** comes down to five abstract states per node (`S : RaftState`, `WalAbs`, `DataAbs` with `snaps`, the in-memory consistent index with the batch view, and the recovered `MemberDur`) and nine invariants, I-R … I-N (§1). One correction to the brief: "CI ≤ WAL commit" is false in this code. The apply thread runs before `Save` (`raft.go:251-276`), and `catchUpWithBackend` (`bootstrap.go:751-842`) exists because of that. The actual invariant is "every entry ≤ CI is committed in the cluster".
2. **Developer-shaped today, keep:** raft's `raftState`/`readyEnter`/`rnDurInvK`, `WalAbs` and the torn-tail proofs, `DataAbs`, `phaseOk`, `MemberDur` and the M0 facade, and the body of `brHInv` (that is I-CU).
3. **Overlay:**
   - lent custody and `SrvLent` with its ticket;
   - the keep slot and the S0 slot;
   - `kbRunK`/`SrvCKey`/`γph`/`KBrekey*`/`Rk0`;
   - `γco`/`dataCurOwn`;
   - `dataKBRev`;
   - `brHInv`'s housing (the slot's arm (ii), stages, one-shots);
   - most of `compK`'s contents;
   - the clean flag `γcl`.
   - `KB`/`IC`/`kbIcLaw` is an overlay on the developer's I-B.
   - `DirImage` is mixed: `S, σ, i, A, D` are the developer's, while `ρo` and `M` are run ghost names.
4. **Root cause.** The 12-09 coupling revision did not make "backend = image of the committed log up to its stored CI" an invariant of the data component. It is carried as run-keyed certificates instead, and that forces re-keying at every restart, phase marks and custody routing.
5. **The 12-11 false laws.** A developer-shaped invariant would have made `srvLentIC.law`, `btfIcF.law`, F14 `Rk0`, defect 7 and `dataKBRev` impossible to write. 4d is the developer's own invariant stated at the wrong granularity: per commit point instead of per batch-lock session. Stating it per session (I-L) makes the commit certificate a corollary. None of the six is an etcd bug.
6. **P-HSC's data point (I-N).** "Born" is read off the WAL's abstract state (`w ≠ none ∧ ¬unsaved`), which its invariant holds from allocation on. The persistent fact `walSyncedSnap γw j` is minted at `Sync` and handed through `notifyc` (`raft.go:291-296` → `server.go:1069`). The install update takes it as a premise. The lent ticket, fixed at `NewServer`'s return, is overlay; the Go code is fine.
7. **Proposal:**
   - one predicate `Img cl D`, over cluster-global names only;
   - the data store's invariant says every durable datum (`db`, `pend`, each `snaps[j]`) is `Img`;
   - a batch-lock invariant I-L gives it at every commit;
   - `snapAvail` and `walSyncedSnap` are monotone ghosts, each owned by one component;
   - atomic-update specs over `walAbs`/`dataAbs`, with the crash-aware spec as the only canonical spec, so there is no lent mode;
   - a pure `recover` function and per-component crash laws;
   - per-run state is reallocated from `D` at boot.
8. **First milestone:** `etcd_bootonly_robust` over the new components, about 4-6k lines, about 70% moved. Then restart at an image (I-L, catch-up, replay; 6-9k), then install and release, then theorem A. Total about 15-25k changed or moved.
9. **Not checked:** whether `bkImg`'s per-run `ρ.rd.raft` names can become global without moving `etcd_safe_nocrash`; whether auth and membership writes keep one lock session per entry (`batch_tx.go:114-118`; any that doesn't is a candidate for `issues/`); I-M under live install plus membership change.

---

# Full report

## 1. The developer's argument

### Facts in the Go code

- **R. Raft's Ready contract: persist before send.**
  - raft `doc.go:75-103` states it: persist HardState, entries and snapshot; send nothing until the HardState and earlier batches are persisted; the leader may write in parallel.
  - etcd follows it in `raft.go`: leader sends at `:260-263`; `SaveSnap` at `:267-273` ("Must save … WAL snapshot entry before … other entries or hardstate"); `Save` at `:276`; for a snapshot, `Sync` and then `notifyc` at `:284-297`; a follower sends only after `Save`, `:314-341`.
  - Apply is sent at `:251-255`, before `Save`.
- **W. The WAL reads back raft's state.**
  - Records are CRC-chained.
  - Entry records count only once a later record follows them (`wal.go:1521-1533`), so an interrupted `Save` reads back as no `Save`.
  - `Repair` truncates a torn tail (`repair.go:32`); write mode zeroes it durably first.
  - `Save` syncs whenever `MustSync` holds (`:1513, 1539-1546`); `SaveSnapshot` always syncs or cuts (`:1587-1590`).
- **C. Fresh start or restart.**
  - `wal.Create` (`wal.go:131-287`): writes into `<dir>.tmp`, fsyncs it (`:217`), renames (`:227`), fsyncs the parent (`:269`).
  - `Exist` (`util.go:36-42`); `Unsaved` (`unsaved.go:30-97`).
  - `bootstrap.go:76-101`: an unsaved WAL means "the member sent nothing" (`:86`). The backend is removed durably first (`:302-320`), then the WAL is discarded by rename plus parent fsync (`unsaved.go:105-122`). A crash in between leaves the WAL unsaved, and the next start discards again (`:87-88`).
- **S. Snapshots.**
  - In the fork, `SaveSnap` writes only the WAL record (`storage.go:58-70`); legacy `.snap` files are deleted (`bootstrap.go:271-282`).
  - Received snapshot: `SaveDBFrom` writes tmp, fsync, rename, directory fsync (`snap/db.go:39-80`), at `http.go:279`, before `Process` at `:307`.
  - Own snapshot: `KV().Commit()` first, "Backend's consistent_index is >= index of last snapshot" (`server.go:2134-2142`), then `SaveSnap` (`:2160`).
  - `ValidSnapshotEntries` keeps only records at or below the commit and not dropped (`wal.go:1031-1140`); `RecordSnapshotDrop` (`:973-998`).
  - Restart picks the newest valid record (`bootstrap.go:513-554`). `RecoverSnapshotBackend` (`backend.go:109-125`, comment at `:109-112`) renames `<j>.snap.db` over `db` and fsyncs the directory (`:66-79`).
  - At run time, `applySnapshot` waits on `notifyc` (`server.go:1069`), renames and opens, and only then calls `Release` (`:1119-1124`, whose comment explains the order).
- **B. The backend is a materialized prefix.**
  - Postmortem `v3.5-data-inconsistency.md:18-29`: the db represents one point of the history; CI names that point; a partial failure skips entries or applies them twice.
  - Apply sets the applying index (`server.go:1945-1952`).
  - Taking the batch lock inside apply runs the post-lock hook, which sets CI (`batch_tx.go:111-121`, `server.go:2491-2496`).
  - Every commit runs `OnPreCommitUnsafe` under the lock (`batch_tx.go:381-384`; `hooks.go:45-54`). It saves CI, the entry's term and the raft term atomically (`cindex.go:92-99, 142-150`).
  - bbolt's commit is atomic.
  - No-op entries move CI outside the lock (`server.go:1985-1991`); their image is unchanged.
  - One entry, one lock session: `lessor.go:356-358`.
  - Replay skips entries ≤ CI (`server.go:1945-1952`).
- **M. Membership.**
  - The restart's ConfState is built from the backend (`bootstrap.go:135-147, 160-181`).
  - `SetConfState` (`server.go:2068`) is set dirty before CI moves, so the stored ConfState is the one at CI or CI+1.

### Abstract states

| state | what it is | Lean today |
|---|---|---|
| `S : RaftState` | raft's durable state | `raftState γ.cl id S` |
| `w : WalAbs` | `none` \| `made md H m` (history of `Save` reads, sync mark) | `Abs.lean:47` |
| `d : DataAbs` | `db`, `pend`, `snaps` | `Abs.lean:78`; `snaps` was removed in D26 |
| `ci_mem`, batch view | in-memory CI and buffered data | none: spread over `consInv` and `γcl` |
| `MemberDur` | `fresh` \| `image ⟨σ, D, S⟩` | `Abs.lean:156` |

### Invariants (statement; Go that keeps it → what restart reads from it)

- **I-R:** whatever a peer heard is implied by `S`, and `S` is what the WAL reads back. Kept by `raft.go:260-341`. Read by `RestartNode`.
- **I-W:** every crash prefix `j ∈ [m, |H|]` reads as `S` or `S` with the pending Ready entered, and is committed up to its commit index. Kept by `Save`/`Sync`/`Repair`/`RecordSnapshotDrop`. Read by `openWALFromSnapshot` (`bootstrap.go:847-886`).
- **I-F:** `w ∈ {none, unsaved}` implies `S = init`, and a `db` with no WAL holds only what the constructors wrote before `Create`. Kept by `bootstrap.go:76-101`. Read by the fresh branch.
- **I-B:** every durable `D` (`db`, `pend`, each `snaps[j]`) is `Img`: `D = image(A[..ci D])` for a committed `A`, with the right term, raft term and ConfState. Kept by the hook plus bbolt's atomic commit, and by the leader's merged snapshot. Read by catch-up and replay.
- **I-L:** whenever the batch lock is free, the view equals `image(A[..ci_mem])` apart from the meta keys. Kept by `batch_tx.go:111-121` and `lessor.go:356-358`. Read by every commit; it implies I-B.
- **I-S:** every snapshot record that could be valid at `j` has `ci(db) ≥ j ∨ j ∈ snaps`. Kept by `server.go:2134-2160`, `http.go:279/307` and `server.go:1119-1124`. Read by `RecoverSnapshotBackend`.
- **I-CU:** every crash prefix during catch-up reads as the boot read or its catch-up (`bootstrap.go:765-768`).
- **I-M:** stored members are those at `ci`; the stored ConfState is at `ci` or `ci+1`. Kept by `hooks.go:56-61`. Read by `bootstrap.go:135-147`.
- **I-N:** a snapshot install happens only after its Ready's `SaveSnap`/`Save`/`Sync`, so a fresh member is born by then. `Unsaved` is false once a snapshot record with an index other than 0 exists (`unsaved.go:80-85`). Kept by `raft.go:291-296` and `server.go:1069`.

### Recovery function

```
recover w d S :=
  none | made _ [] _ => fresh                       -- Exist false, or Unsaved: backend removed, WAL discarded
  made md H _ => let σ := H.last; j := newestValidSnap σ
                 D := if ci d.db ≥ j then d.db else d.snaps[j]
                 image ⟨catchUp σ D, D, bootFix S⟩
```

## 2. The current proof mapped

- **Developer-shaped (keep):**
  - `raftState`/`readyEnter`/`rnDurInvK`/`rnDurK_crash` (I-R, I-W);
  - `WalAbs`/`walAbsCrash`/`walDiskAt_crash_keep`/torn-tail laws (I-W internals);
  - `DataAbs` (restore `snaps`);
  - `phaseOk` (I-F);
  - `MemberDur`, the facade, `ThmA`.
- **Partly developer-shaped:**
  - `DirImage`/`DirState`: `S, σ, i, A, D` are the developer's. `ρo`, `M` and the `stopped`/`crashed` split are overlay.
  - `bkImg`/`imageRestAt` (`BackendImage.lean:65`) is I-B and I-M, but keyed at per-run `ρ : ReqNames`. `imageRestAt` is already pure, and `mvccImage` was already made global.
- **Overlay:**
  - On I-B: `KB`/`IC`/`kbIcLaw` (`InvBackend.lean:2217`), `kbStepI`/`kbSyncI`, `bootIcLaw`, `certK_get` (the developer argues via I-L).
  - `srvKB`'s counters: `γm`/`γf` are I-S and belong in the data store; `γq`/`γpf` are lease bookkeeping riding in the crash payload.
  - Run keying (`KBnoneWitness.lean`): `kbRunK`, `SrvCKey`, `γph`, `kbIC`'s arms, `KBrekey*`, `Rk0`/`Pk`.
  - `γco`/`dataCurOwn` (`DataRep.lean:676`) and `SrvLent.Bk`.
  - `dataKBRev`/`dataKBRen` (`BootRestartComp.lean:100`), the overlay statement of `RecoverSnapshotBackend`.
  - `brHInv`/`walHistLaws`/`brSlotAcc`: the body is I-CU (keep); the housing is overlay.
  - The keep slot and the S0 slot (`S0Ph`, `s0Arms`).
  - `compK`: framework-forced keep/code split, but overlay contents (slot, `ρ`, floors).
  - `SrvLent` with `RD, Tk, Mem, Rm, Sv, Bk, Tie`, `startOk`, and every lent/mode spec: they exist to reuse plain specs in crash mode.

## 3. The false laws (would a developer-shaped invariant make them impossible to write?)

- **`srvLentIC.law`** quantified over every lock name. Yes: there is a single `Img D` and the member's one batch invariant.
- **`btfIcF.law`** was false at every client. Yes: there is no client to quantify over.
- **F14 `Rk0`** is a routing defect of a run-key token. Yes: no such token exists.
- **Defect 7** is a lent-mode text defect. Yes: there is no lent mode.
- **`dataKBRev`**: the per-run floor `γq` at `idx D` refutes a revived `Dj` (reachable in Go). Yes: `snaps[j]` is `Img` by I-S, and floors are reallocated from `D` at boot.
- **4d (certificate at every commit).** Partly: it is I-B stated per commit point from inputs that do not include the lock session. Under I-L the commit holds the lock, so the certificate is a corollary, and `γcl`/`Pkh`/`Sv` go. It still needs a lock-invariant change.

None of the six is an etcd bug.

## 4. Proposal

- **Layers:** cluster (`raftState`, committed log) → member (phase, I-F, unborn `raftState`) → components (WAL: I-W, I-CU; data: I-B, I-L, `snaps`) → fs/bbolt. An invariant holds the abstract ghost of the layer below, never its files.
- **Definitions:**
  - `imagePure A D`: `imageRestAtG` ∧ `bkTermRow` ∧ ConfState at `ci` or `ci+1`.
  - `Img cl D := ∃ A, isCommittedLogLb cl A ∗ ⌜imagePure (A.take (ciOf D)) D⌝ ∗ mvccImageG ∗ rkCert`.
  - `isWalStore := inv ((∃ w, walAbs ½ w ∗ walRep w ∗ ⌜WalOk⌝) ∨ crashed ∗ tok)`.
  - `isDataStore := inv ((∃ d, dataAbs ½ d ∗ dataRep d ∗ □ DataOk d) ∨ crashed ∗ tok)`, with `DataOk d := ∀ D ∈ db ∪ pend ∪ snaps, Img D`.
  - I-L inside `dataRep`.
  - `walSyncedSnap γw j` and `snapAvail γd j`, persistent and monotone.
  - `memberInv` holds only the phase and the unborn `raftState`; it is opened only at `Create`, `Discard`, remove, open and the first durable `Save`.
- **One lemma per developer step:** `ready_save`, `wal_sync` (mints `walSyncedSnap`), `wal_crash`, `create`/`discard`/`unsaved`, `remove_backend`, `lock_session`, `commit_img`, `snap_receive`, `own_snap`, `install` (premise `walSyncedSnap j`), `release`, `recover_snapshot_backend`, `catch_up`, `replay`, `conf_restart`, `recover_ok`.
- **Crash laws:** `walStore_crash` (`walAbsCrash`), `dataStore_crash` (`dataAbsCrash`, with `DataOk` persistent), and a pure `member_crash`. The facade's (3) is `recover`; its (2) re-allocates the invariants. Per-run state (mvcc, request names, lease floors, lessor) is reallocated from `D` at boot, as Go does.
- **Perennial's constraints (§1.1):**
  - Component invariants have the `crashed` disjunct from allocation on, so no `wpc` is needed.
  - Every durable operation gets an atomic-update spec over the abstract state, proved inside its component.
  - Nested updates use the open-then-commit pattern (D3's `btfCreUpd`), confined to `create`/`discard`.
  - The crash-aware spec is the only spec; the no-crash results instantiate it in a generation that never crashes. That removes `SrvLent`.
  - Candid cost: I-L is a statement change in `InvBackend`/`InvApply` that moves the fingerprints of `bootstrap.wp_proof_dist` and `Serve_dist.wp_proof`.

## 5. Migration

- **Keep:** raft, the WAL proofs, bbolt, `Abs` (plus `snaps`), the facade/`ThmA`, `etcd_safe_of_boot`, and the image predicates (as `imagePure`/`Img`).
- **Keep as component internals:**
  - WAL store: n4b/H7 WAL steps, `btfCreUpd`, `WalStore*`, `WalFresh*`, `WalRestart*`, and `brHInv`'s body.
  - Data store: n2os `DataRep`/`DataCrash`/`DataLive`/`DataSnapLend`, `dataFloorDur` (as `release`), `snapOk`/`dbIdxLb` (as `snapAvail`).
  - 4d's `hooksSpecH` lemmas, and the proof bodies of `wp_proofLent`/`RLent`.
- **Drop:**
  - `SrvLent` and every lent/mode spec;
  - both slots;
  - `compK` beyond handles and tokens;
  - `kbRunK`, `SrvCKey`, `γph`, `KBrekey*`, `Rk0`, `Pk`;
  - `dataKBRev`, `γco`, `γcl`;
  - `srvLentIC.law`, `btfIcF.law`;
  - `bootstrapContractK`, the F0/F0e/FT/R split;
  - the hSC/hSCF glue texts.

  Keep the freeze, and stop work on overlay rows (F1-F18, P10, P15, D28, defect 7).
- **Milestones:**
  1. `etcd_bootonly_robust` (`NewServer` only, crashing anywhere, closed). It tests I-F, the components and the nesting with no lent mode. 4-6k lines, 1-2 weeks with three helpers.
  2. Restart at an image: `Img`, I-L, catch-up, replay. 6-9k lines.
  3. Install and release, then theorem A's first class.

  Total 15-25k changed or moved, against about 60k lines in `robust/` and `crash/` today.
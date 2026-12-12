# REPORT-v2: a developer-shaped proof of etcd's crash safety (revised 2026-12-11)

This revision supersedes REPORT.md. It takes in the independent check (`crashdesign/CHECK.md`), which I re-verified against the Go code.
- Pins: etcd fork `ffcd2bf6`, raft `d2c16c5`, Lean branch `origin/d4-hsc-integ/2026-12-11`.
- Nothing was built or changed.
- What carries over from v1 unchanged, and what the check upheld: I-R, I-W, I-S, I-N, I-M (with the check's caveats), I-CU, and "CI ≤ WAL commit is false".

## 0. What changed from v1

1. **I-L, as v1 stated it, is false in Go.**
   - `applierV3backend.LeaseCheckpoint` (`apply/backend.go:99-107`) calls `lessor.Checkpoint` once per lease. Each call persists in its own lock session (`lessor.go:367-375` → `persistTo` → `schema/lease.go:50-55`). A commit can land between two of them.
   - This is the filed bug `issues/etcd-lease-checkpoint-entry-half-applied.md` (on integ, commit `04e6791827`). It conflicts with `nonissues/etcd-apply-lease-checkpoint-sections.md`, which must be reconciled.
   - Writers outside apply also change the view while CI stays put.
   - I-L is restated in §2.
2. **The WAL component cannot be "atomic updates over `walAbs`, no lend" in the naive sense.** §3 explains why, and gives a shape that keeps the abstract state current without lending it.
3. **Reuse was overstated.** The data store files embed the overlay and will be re-proved, not moved. The size today is about 70k lines, not 60k. The corrected list is in §6.
4. **Names.** Going cluster-global needs a fold-composition bridge, and the meaning of `srvDiskImage` moves inside the trusted `Serve_dist.wp_proof` (§4).
5. **Missed in v1:**
   - defrag needs a "data unchanged" law;
   - a first start that applies entries before its first `Save`;
   - `shouldPersistCheckpoints` must be a cluster constant.

   All three are in §2.
6. **New in v2:** the trusted statements that move (§5), and milestone 1's exact scope with three tasks ready to hand out (§7).

## 1. The abstract states (unchanged from v1)

`S : RaftState`, `w : WalAbs`, `d : DataAbs` (`db`, `pend`, `snaps`), and `MemberDur`, which `recover w d S` computes. The developer invariants are I-R, I-W, I-F, I-B, I-L, I-A, I-S, I-CU, I-M and I-N. I-F, I-B and I-L are revised below, and I-A (the apply phase) is new.

**What a restart reads back (K1's `RS`, `Data`).** K1 (`skel/Model/Base.lean`) models each durable state by what
the restart reads back from it, and keeps all of it:
- **The WAL** (`RS`, through `rsOf`, `skel/Maps.lean`, B7): the stored hard state (term, vote, commit: `ReadAll`,
  handed to raft by `MemoryStorage.SetHardState`, `bootstrap.go:918-927`, and checked by raft's `loadState`,
  `raft.go:2069-2076`), the snapshot record it is opened at (index, term) and the snapshot's `ConfState`, and the entries
  after it. A vote must survive a crash (I-R), so a model that drops term and vote cannot state it. `rsOf` is injective
  on the WAL's read-backs (`rsOf_inj`, `skel/RaftProto.lean`), so `RecRel`'s image `x` with `CodeR (.image x)` is the
  record `ReadAll` returns (`recRelSkel_pins`).
- **The data directory** (`Data`, through `dataOf`, B8): see §2 Img; milestone 1 keeps only `ci` and the pre-`Create`
  bit, the rest is on the change ledger (2026-12-11, "K1's `Data` drops what the restart reads back from the backend").

**Data shape (S2).** `dataAbs` is frozen at the backend's open; the current data lives in the open's payload, not in `dataAbs`. Tracking (moving `dataAbs` at every commit) is rejected: the batch timer's commits (`backend.go`'s run loop) would move it asynchronously, so no client could hold a share. Three amendments:
- `snaps` is read lazily off the snapshot directory at the crash, not tracked at run time (amended 2026-12-11, M5 design R3; ledger "D10 Q2"). Received snapshots are written by rafthttp's snapshot route inside the trusted `NewPeerHandler_dist.wp_proof` (generic in `snapDirInvH sd γd img Rm`) and installed inside the trusted `Serve_dist.wp_proof`; neither can open `memberInvU`, so no run-time step moves `dataAbs.snaps` at `SaveDBFrom`. At the crash the store reads the durably named `<j>.snap.db` files with their certificates `img` (`RestDB`'s row, one-directional at K1's level: every recorded `j` is durably named with an image `eqD` to it, `snapDirRawM_savedAll`), and the restart's `RecoverSnapshotBackend` reads them after the open (`bootstrap.go:322-370`). The run-time D13/D14 steps (`recv_law`, `renStart_law`) are restricted to the boot path, which our own code walks (D13: the restart's rename, `backend.go:113-124`); the live install (D14, `applySnapshot` → `OpenSnapshotBackend`) runs in the apply thread `Start` starts, which is verified (`etcdserver/SnapApply{Open,Rest,PostCrash,Defs}.lean`, `run.wp_proofG`'s lent `applyAll.specSnapM`, `storage/OpenSnapshotBackend.lean`), so D14's live arm is proved under `applyAll.specSnapM (some ℓ)` and the store's rows, with no axiom involved, and the store body's `.live` arm becomes real in D14. A received image enters through the trusted `NewPeerHandler_dist`/`SaveDBFrom`, both generic in `img`; our instance `srvImageM := srvImageOn` is minted only by verified code.
- `dataAbs` is refrozen at the own snapshot's `ForceCommit` and at `Close` (`server.go:2134-2142`: "Backend's consistent_index is >= index of last snapshot").
- The shares are ½ to the store, ¼ to the member invariant, ¼ to the code. Code's ¼ is deposited into the member invariant at `Create`'s commit. It is the developer fact "`Discard` runs only after `removeBackendDurably` succeeded" (`bootstrap.go:91-96`); without it `Discard`'s nested update cannot close.

## 2. Revised invariants

### Img: what a durable backend image is

`Img cl D` holds when, for some `A` with `isCommittedLogLb cl A`, `D` is equivalent to the image of `A[..ci D]`. The equivalence ("≈") allows three differences:
- **(a) Compaction freedom:** the Key bucket is `mvccImage`'s image with any compaction between the finished and the scheduled revision (`mvccImage`'s `c`/`u`). This covers the compaction goroutine's batched deletes and `finishedCompact` (`kvstore_compaction.go:50-96`, which commits between batches) and `SetScheduledCompact` + `ForceCommit` (`kvstore.go:213-216`).
- **(b) ConfState** is the one at `ci` or at `ci+1` (`server.go:2068`, `hooks.go:56-61`; `nonissues/etcd-confstate-ahead-of-consistent-index.md`).
- **(c) Index 0:** at `ci D = 0`, `D` is a boot-construction stage (`bootStage`): the pre-`Create` stages, and the index-0 boot data that `Finalize` and the constructors write (`bootstrap.go:130, 588`; `mvcc.New`'s `ForceCommit`; the auth store).

Two premises make the lease bucket a function of the log:
- **The checkpoint bug's premise, kept as recorded:** at most one checkpoint per `LeaseCheckpoint` entry, as today's spec `applierV3backend__LeaseCheckpoint.lean` assumes. The alternative is to weaken the lease rows to "remaining TTL ≥ the checkpointed one"; this is the bug's semantic content, since a lost checkpoint only lengthens a lease. Choosing between the two is a statement decision for Frans/E.
- **`shouldPersistCheckpoints` is a cluster constant** (`lessor.go:385-388`: a member flag, or cluster version ≥ 3.6): a deployment premise, uniform across members and generations. Without it the lease bucket depends on member configuration, not on the log.

**What the restart reads back from an image** (the data side of K1's `Data`; `bootstrap.go:302-370`,
`server.go:329-369`): the consistent index **and its term** (`schema/cindex.go:39-51`, `UnsafeReadConsistentIndex`,
which the next save writes back, `:64-94`), the membership (`cl.Recover`, `bootstrap.go:514`: members, removed members,
cluster version), the key-value store with its compaction revisions (`mvcc.New`, kveq's B1), the leases (`lessor`), auth
and alarms. `Data`'s `kv`/`conf` are those, once B1 and the membership row instantiate `KV`/`Conf`; the term needs a
field (`ci` alone loses it). Not read back by the server's restart: the meta bucket's `ConfState`
(`UnsafeConfStateFromBackend`, read only by `etcdutl`), which (b) above lets differ by one.
Coordinator's rulings (2026-12-11): **the term is ignored on purpose**: no decision reads it (apply compares the index
only; its other readers, `verify` under `ETCD_VERIFY` and the storage-version detection without a `storageVersion`
key, `schema/schema.go:92-107`, are outside the deployment), so `Data` has no field for it (its docstring says so).
**The membership is kept**: `Conf` is the three buckets `cl.Recover` reads (`skel/MemConf.lean`, `memConfOf`), and
the membership after a prefix is those buckets of the server's log-derived `restModel` (`memConfAt`); they are exact
at `ci` (every membership write is a `LockInsideApply` session, which moves `ci`), so (b) concerns only the meta
`ConfState`. K1's `confAt` is still documented as raft's ConfState: ledger, "K1's `Data` drops ...", finding (2).

### I-L, restated per session

Let a session be one hold of the batch lock taken by `LockInsideApply` while applying entry `i`; the post-lock hook sets `ci_mem := i` (`batch_tx.go:111-121`, `server.go:2491-2496`).

**I-L:** when the batch lock is free and no session of a multi-session entry is unfinished, the batch view (committed plus buffered, ignoring the meta keys) ≈ the image of `A[..ci_mem]`.

Single-session entries (checked by CHECK §1):
- mvcc txn, put and delete (`kvstore_txn.go:177`);
- lease grant and revoke (`lessor.go:356-361`);
- auth (`schema/auth.go:108-118`);
- alarm (`alarm.go:54, 70`);
- membership (`membership.go:59, 78, 149, 163`);
- `Compact`'s scheduling session.

Entries that write nothing move CI outside the lock: in `applyEntryNormal`'s defer (`server.go:1985-1991`), and for a refused conf change (`:2054-2057`). Their image is unchanged.

Multi-session entries:
- `LeaseCheckpoint` with more than one checkpoint. It is excluded by the premise above, and the exclusion is recorded as the bug's premise.

Writers outside apply. Each has its own law; none moves `ci_mem`.
- **E1, compaction batches:** stay inside ≈ by (a).
- **E2, boot-time writes** (`CreateMetaBucket`, the constructors, storage version): stay inside `bootStage` by (c), before the first apply.
- **E3, `UpdateStorageVersion`** (`adapters.go:76-84`): unreachable while monitors are off. Deployment premise; `monitorStorageVersion.wp_proof` is listed in §5.
- **E4, defrag**, both the blocking and the non-blocking form (`backend.go:497-760`; rename at `:591`; it takes `bemu` with the snapshot swap, `server.go:969-981`): **law: `dataAbs.db` is unchanged as data.** It is a file-level swap inside the data component, its crash cases are the temporary file and the rename. It also runs at bootstrap when `BootstrapDefragThresholdMegabytes ≠ 0` (`bootstrap.go:343-348`): milestone 1 fixes it to 0 by a deployment premise.
- **E5, the live install's old-backend `Close`:** can commit a later ConfState into the nameless old file (known nonissue). It matters only with membership changes and live installs together, which the deployment does not admit.

**Consequence, I-B:** every durable `D ∈ db ∪ pend ∪ snaps` is `Img`. A commit takes the lock, so it sees I-L's view, and the hook writes `ci_mem` in the same bbolt transaction. That is the 4d certificate, at commit points that fall between sessions. 4d's `commitReqD`/`Pkh` problem disappears because the certificate comes from the lock invariant, not from a second opening of `isBackend`'s existential.

### I-F, revised: fresh start and the apply before the first Save

The fork's apply runs before `Save` (`raft.go:240` applies, `:264` saves). Before the first `Save`, the backend can hold an `Img` at any index, not only at `ci ≤ |bootLog|`:
- raft hands out committed entries that are still unstable (`rawnode.go:144`, `:443`; `raft.go:1815`; `log.go:129`), so the apply can run ahead of the WAL;
- the bound `ci ≤ |bootLog|` is therefore false of Go.

Go is safe anyway: the unsaved branch removes the backend whatever its `ci` (`bootstrap.go:82-95`), and a fresh bootstrap then replays from an empty backend.

| WAL state | requirement on the backend | why |
|---|---|---|
| `w = none` | every held backend is `bootStage` (`ci = 0`) | before `Create` nothing is applied; `none ∪ preCreate` is also true of Go (`bootstrap.go:341`) but is not provable from a WAL-blind payload |
| `w = unsaved` | `db` is any `Img`, at any index | recovery removes it whatever its `ci` |
| `w` born | I-B | |

Consequence: no invariant of the fresh path needs I-N.

This relation sits in the member invariant. It changes only at `Create`, `Discard` and `removeBackendDurably`, all boot-time steps that run with `notCrashed`. Birth changes nothing in it, because I-B already holds of the backend before birth.

### I-A, new: the apply phase

**I-A:** etcd writes the consistent index and the ConfState only from apply, and apply starts only after `EtcdServer.Start`.
- The writers: `cindex.go:142-157` (`SetConsistentIndex`/the post-lock hook), `schema/cindex.go:83-86`, `:101-104`; their callers are all in apply (`server.go:1990`, `:2056`, `:2068`, `:2495`).
- Apply runs on the Ready loop that `Start` launches (`server.go:601` `go s.run()` → `raft.go:182`); the boot-only program never calls `Start`.

So before `Start` the in-memory `ci` is 0 and every commit is a boot-stage commit (I-F's `bootStage`, I-L's E2). This is a developer invariant, not an overlay: it records a phase etcd's code has.

Formalized as a phase ghost in `batchLockInv`: `applyPend` before `Start`, `applyOn` from `Start` on; the hook's `ci` write and the ConfState write take `applyOn` (branch `d4-m1-data-applyon`).

## 3. The WAL component's shape (the honest account)

**Why raft's durable invariant must hold the born WAL's history.**
- A `Save` linearizes at an `os` step whose atomic-update commit returns no `notCrashed` (`SharedAuX.lean:31`; D3).
- At that point both the WAL's history and raft's durable state (`readyEnter`) must move.
- So they must share one invariant that can be opened at the `os` step without refuting a crashed side. That invariant is `rnDurInvK`: the history is crash-side-free, and only `raftState` has a crashed side (`InvWalCrash.lean:528-544`).
- This is I-R/I-W literally ("the WAL is raft's durable state"). No separate store can own the history during the run.

**What the history's entries are.** Each `H[j-1]` is the `StorContents` a restart reads at prefix `j` (hard state,
snapshot record and its `ConfState`, entries), and K1 sees it whole (`rsOf`, §1): the live representation's
`walAbs` authority and `raftState S`'s durable part speak of the same records, so the crash law's `raftProtoX w'`
(`skel/RaftProto.lean`) is about the state raft restarts from, vote included.

**What goes is the lend.** Today the store keeps a `walLentAt` arm and a stale `w` (`WalStore.lean:454-499`, finding A), and `walPendLent` lends a half to the data store's removal window (`:272`). The replacement is one abstract state with two representations, inside one component:

- **The unborn representation**, `isWalStoreU γw L`.
  - It is `inv ((∃ w, walAbs γw ½ w ∗ walRepU w) ∨ crashed ∗ tok)`, for `w ∈ {none, made md [] 0}`.
  - `walRepU` is today's `walNoSaveF0I`/`walNoSaveF1`, without the `walLentAt` and `walPendLent` arms.
  - Its specs (`Exist`, `Unsaved`, `Discard`, `Create`) are atomic updates over `walAbs`, with the open-at-start, close-at-commit pattern (`btfCreUpd`).
- **The live representation** is `rnDurInvK`, extended with **the authority of `walAbs γw`**, kept equal to `made md (walReadsOf Hs) n` by every `Save`/`SaveSnap`/`Sync`.
  - It is allocated at the one-way handover at `EtcdServer.Start` (first start: `server.go:531`, before `go s.run()` at `:601` → `raft.go:182`), or at `Open`'s return (restart). The unborn invariant keeps a persistent `walHanded γw h` and nothing else. The data store hands over at the same point.
  - Why `Start` and not `Create`'s return: before `Start` no `Save` and no apply run (I-A), so every crash before `Start` recovers as fresh, I-F literally. `NewServer` (`Create`, `StartNode`, the constructors' `ForceCommit`s at `bootStage`) stays in the unborn representation. A handover at `Create`'s return would make the data store live while the constructors commit, which needs the run-time data crash law.
  - The abstract state is never stale.
  - It exports persistent `walSyncedLb`, `walSyncedSnap γw j` (for I-N) and `walSaved`.
  - `raftState` enters it at the handover: today's fresh flag `f` already does this (`rnDurBodyK`'s `f = true → Hs = []`).
- **The restart's `brHInv`** becomes the live representation from `Open`'s return. Its body (I-CU, the per-prefix tie to `S` or to `bootFixOf S`) becomes a clause of `rnDurBodyK` during catch-up. Slot arm (ii), the `Br` stages and the one-shots go.
- **Crash law:** `walStore_crash` is `walRepU`'s crash in the unborn case and `rnDurK_crash` in the live case, both into `walAbsCrash`.
- **Raft's crashed state after `StartNode`:** `StartNode` lends raft's durable state to the WAL store before `Start`. From that lend on, the WAL store owns raft's crashed state, and its crash is `rnDurK_crash`.

This is not the plan's "every operation is an atomic update over `walAbs` from the outside". The run's operations are specs on `rnDurInvK`, which is already how the raft loop's `Save` is specified. Outside the WAL, nobody opens the history.

## 4. Names: going cluster-global

- Use `srvImageOn γ i D` (`ImageOn.lean:74`: genesis `γk`, `pre = []`, `ai0 = 0`) as `Img`'s carrier.
- The bridge is a pure lemma: `kvModel` folded from a run's `c0/ch0/log0` over `pre ++ A` equals the genesis fold over the whole committed log.
- It is applied once per restart, where the run's names are allocated from `D`. `bkImg ρ` is then a corollary of `Img` at the run, and nothing run-keyed crosses a crash.
- **Review item:** `srvDiskImage γ ρ` appears inside the trusted `Serve_dist.wp_proof`, through `srvStopRight`. Its text stays, but if its definition is restated over `Img`, the axiom's meaning moves. Do it as a definitional bridge (`srvDiskImage γ ρ ⊣⊢ …Img…`) and show it to Frans.

## 5. Trusted statements that move (for Frans)

From `etc/tcb-collections/etcd-dist.txt` on integ, and CHECK §7.

| statement | why it moves | when |
|---|---|---|
| `bootstrap.wp_proof_dist` | the posts of `bootOk`/`bootOkR` hand out `isBolt`, `walHistH`, `srvRestartDirs` and `snapDirOwn` as owned resources; they become store handles (`isDataStore`, `rnDurInvK`'s handle). Its fresh path is to be proved, not restated (milestone 1). Its restart arm moves at milestone 2. | M1 (fresh: replaced by a proof); M2 |
| `Serve_dist.wp_proof` | through `memberUpL` (custody) and `srvDiskImage` (the meaning moves, §4) | M2/M3 |
| `monitorStorageVersion.wp_proof` | a backend writer outside apply (E3); unchanged while monitors are off, but its exception must be stated | M2 (premise) |
| `storage.NewBackendQuota.wp_proof` | names the backend; text not checked yet | check at M1 |
| `snap.Snapshotter.ReleaseSnapDBs.wp_proof` | stated over `snapDirInvH sd γd img Rm`, parametric; expected to survive with `Rm := snapAvail` | M3 (review only) |
| `snap.Snapshotter.DBFilePath.wp_proof` | probably unaffected | — |

Premises, not axioms, that change or are recorded:
- the `LeaseCheckpoint` premise of at most one checkpoint (kept, now named as the bug's), or the weaker lease row instead;
- deployment premises: `shouldPersistCheckpoints` constant, monitors off, `BootstrapDefragThresholdMegabytes = 0` at M1.

**The I-L statement change in `InvBackend`/`InvApply` (4d's work) moves the fingerprints of every axiom that names `isBackend`:** at least `bootstrap.wp_proof_dist`, `Serve_dist.wp_proof` and `NewBackendQuota`. List them with `etc/tcb-report.py --check` before the change.

**The cluster lock's URL map in `bootstrap`'s posts (k0, 2026-12-12; ledger entries b2a910d0157 and the rulings after it).**
`bootOkK`/`bootOkRK`'s `HclBe` is `clusterBeOnU bc.cl' d.be (memUrls (memBoot γ.boot))`: the lock's ghost URL map
pinned to the boot members'. This moves `bootstrap.wp_proofOne`, `wp_proofUnserved`, `wp_proof_dist` (first start:
the members `NewClusterFromURLsMap` builds, exactly) and `wp_proofRestart` (restart: true only under the static-cluster
premise `InvRestart.lean:1133`, every member of the image's committed log with its boot peer URLs). E ruled (C): the
restart stays pinned while `:1133` holds; the three first-start rows go to Frans.

When `:1133` is relaxed (a cluster whose members' URLs change after boot: `MemberAdd`, `MemberUpdate`), the pin becomes
false at a restart, and the form to use is (A):
- `bootOkRK`'s `HclBe` := `∃ U, clusterBeOnU bc.cl' d.be U ∗ ⌜membership.memUrlsOk U memR⌝`, with `memR` the post's
  recovered members (`Hmem`'s `restModelAt … L`): the lock's map covers the members it holds. True in Go without `:1133`:
  `Finalize` (proved) takes any `Ur` with `memUrlsOk Ur mem'`, e.g. `memUrls mem'`.
- `srvEnvOk`'s `E.RO` (in theorem A's type: `Start.law`'s precondition) := `∃ U, H = srvObjsOn al st lp cl be U ∧`
  `U` agrees with the members the server may later hold, in place of the pin; for the snapshot path,
  `applySnapshot.specSnapM`'s `hurl : memUrlsOk U memI` at that `U`, and every `memUrls (memBoot …)` site of the
  snapshot walk (about 178, in 28 files) at that `U`. Plain `∃ U` (no agreement) is not enough: nothing outside the lock
  ties the ghost `U` to any members, and Perennial has no agreement of two `isMutex` at one address, so a consumer
  cannot recover a pin from the image's premises.

## 6. Reuse, corrected, and size

Overlay-name counts are by my grep, which differs from CHECK's (`KBc0|KBrekey|Rk0|KBexcl|KBown|KBnone|γco|γuk|SrvKeep|SrvLent|kbRun|walLentAt|walPendLent|Lent`); the direction agrees.

**Moved, statements kept:**
- `Abs.lean` (add `snaps`);
- raft's `rnDurInvK` and the `rnDurK_*` laws (extended with `walAbs`);
- the WAL's file-level and torn-tail proofs;
- bbolt's crash proofs;
- the facade (`Facade`, `NewServerFacade`, `ThmA`) and the `bootonly` skeleton (`BootOnlyRobust.lean`: the statement `etcd_bootonly_robust.spec` and the program `MainBootOnly` exist);
- the image predicates and `srvImageOn`.

**Moved with light edits:**

| file | lines | overlay references |
|---|---|---|
| `WalFreshOps` | 1956 | 2 |
| `WalCreateOps` | 373 | 3 |
| `WalFreshDiscard` | 512 | 0 |
| `WalReads` | 124 | 0 |
| `WalStoreCrash` | 656 | 2 |

Plus `btfCreUpd`, and the file-level lemmas of `DataSnapLend` (1907 lines, with custody-lend text to strip).

**Re-proved: lemmas mined, statements new:**
- `DataRep` (3672 lines, 105 overlay references; imports `SrvKeep`; `DataCl` embeds `KBc0`/`KBrekey0`/`Rk0`/`KBexcl`/`KBown`/`KBnone`; `DataG` has `γco`/`γuk`);
- `DataCrash` (3659), `DataLive` (1020), `DataRestart` (517), `DataBootF` (813);
- `WalStore` (517; the lend arms);
- `WalRestart` (2134, 17 references; the history lend), `WalRestartOps` (372);
- `WalFreshTorn` (598), `WalBornCrash` (348);
- `BrHist`'s body.

**Dropped:**
- `SrvLent` and every lent or mode spec;
- the keep slot and the S0 slot;
- `compK`'s custody beyond the handles;
- `kbRunK`, `SrvCKey`, `γph`, `KBrekey*`, `Rk0`, `Pk`;
- `dataKBRev`/`dataKBRen`;
- `γco`, `γcl`;
- `srvLentIC.law`, `btfIcF.law`;
- `bootstrapContractK`;
- the F0/F0e/FT/R split;
- the hSC/hSCF glue texts.

**Size.**
- Today: `crash/` 10.8k + dist `robust/` 24.4k + server `robust/` 34.9k ≈ 70k lines.
- New work to theorem A's first class: about 25-35k lines, of which perhaps 30-40% is moved text.
  - M1: 7-10k;
  - M2 (restart, I-L): 10-14k, including 2-4k for the `InvBackend`/`InvApply` statement change;
  - M3 (install, release, theorem A): 6-10k.

## 7. Milestone 1: exact scope and the first three tasks

> **Retired 2026-12-12** (`m1-retired.md`): milestone 1's statement `etcd_bootonly_robust_m1` was vacuous (its
> hypothesis `M1Left.cert`, `bootCert.law` at the m1 realization, is refutable at `γd = 0`), and the user stopped
> special-case boot-only theorems. Its linking modules are gone; the m1 realization stays for theorem A. This section
> is kept as the record of the milestone's scope.

**Statement.** `etcd_bootonly_robust.spec` (`Spec/.../dist/bootonly/TopLevelRobustness.lean`), with no hypotheses. It is proved over a new realization `I_dev` of `MemberDiskI.Laws`, replacing `etcdBootOnly_viaSlot`/`I_slot_laws`. `#print axioms` must show only the trust-boundary axioms of the collection; in particular **not `bootstrap.wp_proof_dist`**, since M1 proves `bootstrap`'s fresh path.

**Program.** `server.MainBootOnly`: `NewServer(cfg)` and return. No `Start`, so no `Save`: every generation is unborn.

**Realization.**
- `disk γm (.image _) := False`. This is sound because `I_dev`'s WAL component has no live representation in M1, and its crash law yields only `none`/`unsaved`.
- The laws (1)-(5) at `.fresh`.

**Go path covered.**
- `bootstrap.go:52-158`, fresh branches:
  - `TouchDirAll` ×2;
  - `bootstrapSnapshot`;
  - `Exist`, `Unsaved` (true/false), `removeBackendDurably`, `Discard`;
  - `bootstrapBackend` (open or create, `syncBackendDir`, `CreateMetaBucket`);
  - `bootstrapNewClusterNoWAL`, `bootstrapStorage` → `wal.Create`, `Finalize`, `bootstrapRaftFromCluster`.
- `newRaftNode` → `StartNode`.
- The rest of `NewServer`'s constructors and their `ForceCommit`s, all at `bootStage`.

**Deployment premises:** defrag threshold 0, monitors off, auth off, lease mode none (theorem A's class).

**Excluded by construction:** the torn-WAL laws (`tornLawF`, `haveErr`). In M1 nothing writes the WAL after `Create`'s synced records: `SaveSnapshot` syncs (`wal.go:1587-1588`) before `syncDir(tmp)` (`:217`) and the rename. The `walPreOk` leftovers of `.tmp` stay inside `walRepU`.

### Task 1: the unborn WAL component, no lend

- **Deliverable:** `robust/WalStoreU.lean`, containing:
  - `walRepU` for `none | made md [] 0` (from `WalStore.walRep`'s first two arms, with the `walLentAt` and `walPendLent` disjuncts deleted);
  - `isWalStoreU`;
  - `walStoreU_crash` into `walAbsCrash` (from `WalStoreCrash`);
  - four specs as atomic updates over `walAbs γw ½`, taking `notCrashed`:
    - `wal.Exist`: read only; returns false at `none`, true at `made`;
    - `wal.Unsaved`: `(true, nil)` at `made md [] 0`;
    - `wal.Discard`: `made md [] 0 → none` at its first rename, `unsaved.go:114`; the state after the rename and before `syncDir` is `none`;
    - `wal.Create`: `none → made md [] 0` at the parent's fsync, `wal.go:269`; a renamed but not yet durable name is still `none`.
- **Sources:** `WalFreshOps`, `WalCreateOps`, `WalFreshDiscard`, `WalStoreCrash`, `btfCreUpd`, `walStore_nest`.
- **Acceptance:** `etc/lean-check.py -a`, no `sorry`. Statements mention only `walAbs`, `isWalStoreU`, `notCrashed`, `walHanded`, and the handle's volatile points-to. No incarnation, `WalRowSt`, `walNamed` or clean token appears in a statement. `Create`'s post gives `walHanded γw h` and the handle (the live representation's allocation is M2's).

### Task 2: the data component at boot stages, no client payload

- **Deliverable:** `robust/DataStoreU.lean`, containing:
  - `DataAbs` (`db`, `pend`, `snaps`; `snaps` read lazily off the snapshot directory at the crash, S2 in §1, amended 2026-12-11);
  - the pure `bootStage : Data → Prop`, the union of `preCreate` and the index-0 boot data (from `bkPreImage`/`bkBootData`, `KBnoneWitness.lean`);
  - `isDataStoreU` with `□ ∀ D ∈ db ∪ pend, bootStage D`;
  - `dataRepU`, re-proved from `DataRep`'s file rows with **no `DataCl`/`KB`/`IC`**: the backend's commit invariant is instantiated at the persistent pure predicate `fun _ S => ⌜bootStage S⌝`, with its step and sync laws proved once;
  - atomic-update specs:
    - `TouchDirAll` ×2 and `bootstrapSnapshot`: no abstract change;
    - `removeBackendDurably`: `db := none` at the directory fsync, `bootstrap.go:314`;
    - `OpenBackend` with `syncBackendDir`: `none → some ∅`, `bootstrap.go:323-340`;
    - boot commits, `ForceCommit`: `pend`/`db` stay within `bootStage`;
    - `Close`;
  - `dataStoreU_crash` into `dataAbsCrash`.
- **Sources:** `DataRep`'s file-level rows, `DataTouchM`, `DataFirstOpen`/`New`, `DataCrash`'s `dataBody_crash_*`, `dataFloor*` (not needed in M1).
- **Acceptance:** as Task 1. No `γco`, `γuk`, `KB*`, `Rk0` or `SrvKeep` import. A one-page note says which of `DataRep`'s lemmas were reused and which were re-proved.

### Task 3: the member invariant and the fresh walk, spec-first

This can start at once, in parallel with Tasks 1 and 2.

- **Deliverable:** `robust/MemberU.lean` (defs tier) and `robust/BootFreshWalk.lean`, containing:
  - `memberInvU`: `inv ((∃ wf d, walFresh ½ wf ∗ dataAbs ½ d ∗ ⌜I-F wf d⌝ ∗ raftState cl id init ∗ ∃ x, nodeCrashTok cl id x) ∨ crashed ∗ tok)`, with I-F from §2;
  - the fresh branches of `bootstrap` proved from Tasks 1 and 2's specs **taken as hypotheses** (`abbrev …spec : Prop` in a defs module), opening `memberInvU` nested at `Create`, `Discard` and `removeBackendDurably` (the `btfCreUpd` pattern; this is the test of risk R1 at depth two);
  - the pure lemma `I-F` preserved by `walAbsCrash × dataAbsCrash`;
  - the facade's laws (1), (2), (3) and (5) at `.fresh`, with `disk (.image _) := False`.
- **Acceptance:** no `sorry`. The only open hypotheses are Task 1's and Task 2's specs, plus the `NewServer` constructor step (Task 4).
- **This task decides the design:** if a nested update at `Create` or `Discard` cannot be closed, stop and report before Tasks 1 and 2 are polished.

**Then:**
- Task 4: `NewServer`'s remaining constructors over the data store, and `newRaftNode`/`StartNode` taking `raftState init` from `memberInvU`.
- Task 5: link the result into `etcd_bootonly_robust`, renaming `BootOnlyRobust.lean` to `TopLevelRobustness.lean` once it has no hypotheses.

**Plan of record after M1.** 2026-12-12, user's direction (E #92 7653011774): no intermediate closed theorem after M1. M1 (`etcd_bootonly_robust_m1`) stays as it is. Work that serves only the boot-only theorem stops. An M1Left field is worked only if theorem A needs it. The per-change `#print axioms etcd_bootonly_robust_m1` check stays. If M1 needs real work to keep building, raise it on #92 (the user decides between a minimal fix and retiring it). M3 = the snapshot install and release plus theorem A.

## 8. Open checks

- Reconcile the checkpoint issue/nonissue pair, and get Frans/E to choose between the one-checkpoint premise and the weaker lease row.
- CHECK §5's caveat: "every valid conf change writes in the session that moves CI" rests on validation (`cluster.go:394-560`); not every arm is checked.
- The text of `NewBackendQuota.wp_proof`.
- The fold-composition bridge (§4) is asserted, not drafted. Draft it at M2's start, together with the `srvDiskImage` definitional bridge.

## Changelog

- 2026-12-11: §2 I-F, `w = unsaved`: any `Img` at any index, no `ci ≤ |bootLog|` bound. Go fact: raft hands out committed unstable entries (`rawnode.go:144`, `:443`; `raft.go:1815`; `log.go:129`), the fork applies before `Save` (`raft.go:240` vs `:264`), and recovery removes the backend whatever its `ci` (`bootstrap.go:82-95`). Approved by E, #92 7627173374.
- 2026-12-11: §2 I-F, `w = none`: every held backend is `bootStage` (`ci = 0`), replacing `none ∪ preCreate`. Go fact: nothing is applied before `Create`; `none ∪ preCreate` (`bootstrap.go:341`) is true of Go but not provable from a WAL-blind payload. Consequence: no fresh-path invariant needs I-N. Approved by E, #92 7627173374.
- 2026-12-11: §1 data shape S2: `dataAbs` frozen at the open, current data in the payload; `snaps` always tracked; code's ¼ deposited at `Create`'s commit; refreeze at the own snapshot's `ForceCommit` and at `Close`; split ½/¼/¼. Go facts: the batch timer commits asynchronously (`backend.go` run loop); `RecoverSnapshotBackend` reads `snaps` after the open (`bootstrap.go:322-370`); "consistent_index >= index of last snapshot" (`server.go:2134-2142`); `Discard` runs only after `removeBackendDurably` succeeded (`bootstrap.go:91-96`). Approved by E, #92 7627173374.
- 2026-12-11: §1 S2's `snaps` amendment revised (M5 design R3): `snaps` is read lazily off the snapshot directory at the crash, not tracked at `SaveDBFrom` (received snapshots are written and installed inside the trusted `NewPeerHandler_dist`/`Serve_dist`, which cannot open `memberInvU`); run-time D13/D14 steps restricted to the boot path; the live install reaches the crash law through M7. Coordinator's request, #92.
- 2026-12-11: §3 handover from the unborn to the live representation moved from `Create`'s return to `EtcdServer.Start`; after `StartNode`'s lend the WAL store owns raft's crashed state (`rnDurK_crash`). Go fact: `Save` and apply run only on the loop `Start` launches (`server.go:531`, `go s.run()` at `:601` → `raft.go:182`), so every crash before `Start` recovers as fresh. Approved by E, #92 7627173374.
- 2026-12-11: §1/§2 new invariant I-A (apply phase), formalized by the `applyPend`/`applyOn` phase ghost in `batchLockInv`. Go fact: the consistent index and ConfState are written only from apply (`cindex.go:142-157`, `schema/cindex.go:83-86`/`101-104`, `server.go:1990`/`2056`/`2068`/`2495`), and apply starts only after `Start`. Approved by E, #92 7628667221.
- 2026-12-11: §1/§2/§3 K1's `RS` keeps the hard state (term, vote, commit) and the snapshot's term and `ConfState`
  beside the log; `rsOf` is injective on the WAL's read-backs (`rsOf_inj`), so the facade's image is the WAL's read-back
  (`recRelSkel_pins`). Go fact: `ReadAll` returns them and the restart hands them to raft (`bootstrap.go:918-927`,
  `raft.go:2069-2076`); a vote must survive a crash. Data side: what the restart reads back from the backend listed
  (§2), the gaps on the ledger. Coordinator's ruling 2, ledger "the skeleton's `diskI`/`RecRel` (K2, B11)".
- 2026-12-12: §7 plan of record after M1 (user's direction, E #92 7653011774): no intermediate closed theorem after M1; M1 kept as is, its `#print axioms` check kept per change; M3 = the snapshot install and release plus theorem A.

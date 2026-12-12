I checked all eight claims against the Go at etcd `ffcd2bf6` and raft `d2c16c5`, and against the Lean tree at `origin/d4-hsc-integ/2026-12-11`. Nothing was built or committed. The biggest problems: I-L is false in Go, and the one Go bug that breaks it is already filed. The "keep as component internals" list contains code built on the mechanisms the report wants to drop.

**1. I-L (one lock session per applied entry): false.**
- `LeaseCheckpoint` breaks it. `applierV3backend.LeaseCheckpoint` (`apply/backend.go:100-105`) calls `lessor.Checkpoint` once per lease. Each call to `persistTo` (`lessor.go:~365`) takes its own `LockInsideApply` session (`lease.go:56-60`).
- A commit can land between two of those sessions: the backend timer (`backend.go:466-481`) or the batch limit in `Unlock`. That makes CI = i durable with only some of the entry's checkpoints, and replay then skips entry i.
- This is an etcd bug, and it is already recorded: `issues/etcd-lease-checkpoint-entry-half-applied.md` (with a failing gofail test at upstream main). There is also a conflicting duplicate, `nonissues/etcd-apply-lease-checkpoint-sections.md`. Today's spec avoids it with a premise of at most one checkpoint.
- The report's evidence, `lessor.go:356-358`, is `Revoke`, which really is one session.
- The other writers do keep one session per entry:
  - mvcc txn and put/delete (`kvstore_txn.go:177`);
  - lease grant and revoke;
  - auth (one `tx.Lock`, with the commit after `Unlock`, `schema/auth.go:108-118`). `HasRole`'s read-only session followed by a commit is harmless: `RoleGet` writes nothing;
  - alarms (`alarm.go:54,70`);
  - membership (`membership.go:59,78,149,163`);
  - scheduled compaction (`kvstore.go:213-216`: the session, then `ForceCommit` after it).
- Writes outside apply also change the view while CI stays put, so "image apart from the meta keys" is too narrow:
  - the scheduled compaction's batches delete revisions from the `Key` bucket, committing between batches (`kvstore_compaction.go:53-95`);
  - boot-time bucket, auth and storage-version writes;
  - `UpdateStorageVersion` (`adapters.go:76-84`), which is unreachable only because monitors are off;
  - defrag's file swap.
- **Design change:** state I-L "modulo `mvccImage`'s compaction freedom", plus explicit outside-apply exceptions. Either keep the one-checkpoint premise or weaken the lease rows to a lower bound. The claim that "4d becomes a corollary" only holds per session after that.

**2. "CI ≤ WAL commit is false": holds.** The apply channel is fed at `raft.go:251` and `Save` runs at `:276`. raft hands out unstable committed entries (`rawnode.go:443-445`, `log.go:267-272`). `catchUpWithBackend` (`bootstrap.go:751+`) says this in its comment.

**3. I-S: holds.**
- Own snapshot: `KV().Commit()` runs before `SaveSnap`, then `Release` (`server.go:2133-2165`). CI_mem = appliedi because non-writing entries move CI in the `applyEntryNormal` defer, and a refused conf change at `:2054-2057`.
- Received snapshot: `SaveDBFrom` runs before `Process` (`http.go:279/307`).
- Release order: rename, then directory fsync (`storage/backend.go:65-79`), then `ReleaseSnapDBs` of files strictly below j (`server.go:1119-1124`).
- Defrag cannot race the swap: both take `bemu` (`server.go:969-981`).

**4. I-N: holds.** `SaveSnap`, then `Save`, then `Sync`, then `notifyc` (`raft.go:267-297`). `applySnapshot` waits on it before `OpenSnapshotBackend` (`server.go:1069-1077`). `Unsaved` turns false at a snapshot record whose index is not 0 (`unsaved.go:80-85`).

**5. I-M: holds, with caveats.** The ConfState can be one ahead: `SetConfState` runs at `:2068` before the member write (known: `nonissues/etcd-confstate-ahead-of-consistent-index.md`). Members are written in the session that moves CI. Two caveats:
- "Every valid conf change writes" rests on validation (`cluster.go:394-560`); I did not check every arm.
- Restart builds the ConfState from the members bucket (`bootstrap.go:139,161-181`), never from the stored key. So the "ci+1" half matters only to the image's definition, not to recovery.

**6. Name keying: partly.**
- `etcd_safe_nocrash` is `etcd_robust_nocrash.spec`, a closed robustness statement that names no `ReqNames` (`TopLevelRobustness.lean:252`), so its text does not move.
- A cluster-global image already exists: `srvImageOn γ i D` (`ImageOn.lean:74`, genesis `γk`, `pre = []`, `ai0 = 0`).
- But `bkImg`/`srvCrashImageAt` fold `kvModel ρ.rd.kv` from the run's `c0/ch0/log0` over `ρ.rd.raft.pre/ai0` (`BackendImage.lean:65-79`, `InvCrashImage.lean:132-144`). Going global needs a fold-composition bridge at every restart.
- `srvDiskImage γ ρ` is named inside the trusted `Serve_dist.wp_proof` (through `srvStopRight`). Its meaning moves even though its text does not, so it needs review.

**7. No lent mode: plausible, but it is not free.**
- Technically it works: `notCrashed` is part of every Goose WP's state interpretation (Perennial `Lifting.lean:802`, `NotCrashed.lean:142`). So atomic-update specs over `inv (Body ∨ crashed ∗ tok)` also work on machines that never crash.
- It conflicts with "keep `rnDurInvK`": today the WAL store *lends* the history to raft's `rnDurInvK` and its abstract state `w` goes stale while lent (`WalStore.lean:454-499`, `walLentAt`). Atomic updates over `walAbs` change both.
- Statements that move, and so need Frans's OK:
  - `bootstrap.wp_proof_dist`: the posts of `bootOk`/`bootOkR` hand out `isBolt`, `walHistH`, `srvRestartDirs` and `snapDirOwn` as owned resources;
  - `Serve_dist.wp_proof`: through `memberUpL` and `srvDiskImage`;
  - `monitorStorageVersion.wp_proof`, only if monitors are ever turned on, since it is a backend writer outside apply;
  - `storage.NewBackendQuota.wp_proof`: I did not check its text.
- `ReleaseSnapDBs.wp_proof` is already over an invariant (`snapDirInvH sd γd img Rm`), and its statement is parametric in `img`/`Rm`, so it should survive.

**8. Reuse: partly false.**
- The WAL store files carry almost none of the server-level overlay (0–1 references each to slots, `kbRunK` or `SrvLent`). They do rest on the history lend (`walLentAt`) and the cross-component `walPendLent` (`WalStore.lean:272`).
- The data store does not. `DataRep.lean` imports `SrvKeep` (the slot module, line 26). Its client interface `DataCl` embeds `KBc0`, `KBrekey0`, `Rk0`, `KBexcl`, `KBown` and `KBnone` (`DataRep.lean:~350-425`), and `DataG` carries `γco` and `γuk`.
- Counting references to those overlay names: 156 in `DataRep`, 26 in `DataCrash`, 26 in `DataLive`.
- So the report contradicts itself: it lists `KBrekey`, `Rk0` and `γco` under "drop" and the same data-store files under "keep". Expect `DataRep`/`DataCrash` (~7.3k lines) to be re-proved, not moved.
- Size: `robust/` plus `crash/` is about 70k lines, not 60k.

**What the report missed:**
- The `LeaseCheckpoint` batch, above.
- The compaction goroutine's batched deletes, and the scheduled/finished compaction keys.
- Defrag, blocking and non-blocking (`backend.go:497-760`): it preserves content, but it needs its own "D unchanged" law.
- The first start that applies entries before its first `Save`, leaving the backend ahead of an unsaved WAL. The report's I-F covers only "no WAL".
- The lease bucket depends on `shouldPersistCheckpoints` (`lessor.go:385-388`: a member flag, or cluster version ≥ 3.6). The image is a function of the log only if that is a cluster constant.
- The v2 store is gone from this fork (`server.go` keeps only types), so it is not essential.
- None of these needs a new abstraction beyond `Img` being "modulo compaction" and a defrag law. The checkpoint bug forces either a premise or a weaker lease row.

The Go sources I read were extracted under `/tmp/claude-0/s/636462790490/scratchpad/e/server` and the branch's Lean files under `/tmp/claude-0/s/636462790490/scratchpad/L`.
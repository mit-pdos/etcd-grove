# d6 (3b) step 3 §1.9-1.10: the per-axiom check after mvcc's relational `ForceCommit` clause

Branch `d6-3b-mvcc/2026-12-07` @ `c1e6683f4f` (its Lean is `c1f6b0c9b2`'s; the head commit is STATUS only; full build green, no `sorry`). D6-3B-4, 2026-12-07. Read-only.

## Method

1. **Reach scan.** A scratch collection (`/shared/tmp/d63bs3/ax2/d63b-mvcc-reach.txt`) with `roots .`, `axioms ^$`, and
   `nomention` of 29 names: the §1.9 names (`isKeyBackendG isKeyBackendGR bkReq kbReq kbSyn storeReq storeSyn storageReqD
   storageSynced KV.Commit.contract store.Commit.spec`) and the step-3 names (`BMode BMode.crash cmtInvKc cmtInvM kbStepI
   kbSyncI kbIcLaw kbIcM certK cmtCert bSynced commitReqD hooksReqD storageReq ForceCommit.spec isBackend isMvcc`). Run:
   `PERENNIAL_DIR=/shared/perennial-e52e4905b LAKE_OPTS=--packages=/shared/tmp/manifest-e52e.json python3 etc/tcb-report.py
   --collection …`. Output: `/shared/tmp/d63bs3/ax2/tcb-mvcc.out`.
2. **Polarity.** D6-3B-3's `pol.lean` was re-run at this head with the targets `mvcc.isKeyBackendG`, `mvcc.isKeyBackendGR`,
   `backend.isBackend` and `api.isMvcc`; it does not enter targets. It covered the four server axioms, `monitorStorageVersion`,
   and four of the sixteen client axioms (all sixteen share one chain). Output: `/shared/tmp/d63bs3/ax2/pol-kb.out`.

## Result of the scan

**The same 27 axioms as step 3's scan. No new axiom.**

**No axiom mentions** `isKeyBackendGR`, `storageReqD`, `storageSynced`, `KV.Commit.contract`, `store.Commit.spec`,
`storageReq`, `ForceCommit.spec`, `kbIcM`, `certK` or `cmtCert`.

- **21 axioms** also mention the §1.9 names `isKeyBackendG`, `bkReq`, `kbReq`, `kbSyn`, `storeReq` and `storeSyn`, together
  with `bSynced`, `commitReqD` and `hooksReqD`. These are exactly the 21 that reach `isMvcc`:
  - the four server axioms: `EtcdServer.leaseTimeToLive`, `EtcdServer.rangeStream`, `etcd_dist.NewPeerHandler_dist` and
    `etcd_dist.Serve_dist`;
  - the sixteen client axioms: `etcd_dist.Watch_dist`, `RequestProgress_dist`, the thirteen `authd.*On_dist`/`Auth_*_dist`,
    `authd.WatchOn_dist` and `authd.New_user_dist`.
- **The other 6** (`monitorStorageVersion`, `auth.NewAuthStore`, `bootstrap.wp_proof_dist`, `wp_proofOne`,
  `wp_proofUnserved` and `wp_proofRestart`) mention only step 3's names (`BMode`, `BMode.crash`, `cmtInvKc`, `cmtInvM`,
  `kbStepI`, `kbSyncI`, `kbIcLaw`, `isBackend`). Their check is unchanged: see the table of `/shared/tmp/coord-03/3b-s3-axioms.md`.

## Where `isKeyBackendG` occurs (polarity walk)

**Every occurrence is directly in `physOk`.** It is physOk's `#Hbk`: `isKeyBackendG o.b … (storeReq γ) (storeSyn γ) …`
(`Proof/…/mvcc/InvStore.lean`, `physOk`). It is reached only as `fieldShareAt`, then `physOk`, and only inside two mvcc API
handles:
- **`mvccDeleter`**, then `mvccTxn` (1060 path lines);
- **`mvccOpen`** (96 path lines).

Both handles occur only in the four server axioms' preconditions (`isServerReadM`, `srvPeerServeOk`,
`memberUpL`/`memberUpOnL`). Counts per server axiom: 103 `+`, 103 `-` and 83 `±` path lines.

**The sixteen client axioms have no `isKeyBackendG` outside `isMvcc`.** Their single occurrence is `isMvcc`, `±`, inside the
client watcher's lock invariant, on the left of `wgsGuard`'s wand.

**No occurrence fixes `kb`**, and none is at a default `Req`/`Syn` written as such: all are at `storeReq γ`/`storeSyn γ`, at
the handle's existential physical names.

## The table

| axiom(s) | what reaches the §1.9 names | pre (`-`): generic, claims less? | post / `+`: derivable from the pre (as condition 1), or plain? | verdict |
|---|---|---|---|---|
| `EtcdServer.leaseTimeToLive.wp_proof` (`Proof/…/etcdserver/EtcdServer__leaseTimeToLive.lean:31`), `EtcdServer.rangeStream.wp_proof` (`…__rangeStream.lean:28`) | pre `isServerReadM` (`ReadOn.lean:98`): `□ isMvcc v.kv E.γ` (`RO:73`), and the contracts holding `mvccDeleter`/`mvccOpen`, which reach `physOk`'s `isKeyBackendG` (rows 1, 2, 4, 5, 6 of `/shared/tmp/coord-03/3b-s3-postderiv.md`) | **yes.** `isMvcc` in the pre and `isKeyBackendG` in a received handle get **stronger**: the new clause implies the old at `Y := fun _ => Y0`, because `bkReq`'s old request implies the new (`commitReqD_of_commitReq`) and `Syn` is dropped. Nothing is unfolded beyond the handles | **derivable**: the `+ isMvcc` is `srvUberBase`'s `isApplyKV`, the pre's own at the pre's `E` (postderiv row 3). Every `+ isKeyBackendG` is `physOk`'s inside a handle the implementer passes on: `mvccDeleter`'s `mvccTxn` (rows 1-2), `mvccOpen` in `cmpOwn` (rows 4-5), the same term at the same arguments, `physOk` persistent at the handle's own `s`, `γ.withPhys p`, `o` (row 6). No post mentions them (postderiv "Result" 1) | **OK** |
| `etcd_dist.NewPeerHandler_dist.wp_proof` (`dist/NewPeerHandlerDist.lean:61`), `etcd_dist.Serve_dist.wp_proof` (`dist/ServeDist.lean:120`) | pre `srvPeerServeOk` / `memberUpL`/`memberUpOnL`, which reach `isServerReadM` as above. `NewPeerHandler`'s `hkvSrvOk` is `isMvcc` (`-`) | **yes**, as above | **derivable**, as above. Posts: `http.handlerOk … ∗ srvLgReader s` and `True`, neither of which reaches the names | **OK** |
| `etcd_dist.Watch_dist`, `RequestProgress_dist`, `authd.{Auth_AuthEnable, Auth_RoleAdd, Auth_RoleGrantPermission, Auth_UserAdd, Auth_UserGrantRole, KV_DeleteOn, KV_GetOn, KV_PutOn, Txn_CommitOn, Lease_GrantOn, Lease_LeasesOn, Lease_RevokeOn, Lease_TimeToLiveOn, WatchOn, New_user}_dist.wp_proof` (16) | only `isMvcc`, one occurrence (`±`). The chain is `isNewClient`, then `isClientWatcherCore`, then (inv) `watcherMu`, then `wgsGuard`'s **left**, then `watchSrvFacts` … `srvKVCore`, then `□ kvStoreInvG` (step 3's table) | `isMvcc` is a hypothesis of the guard: whoever uses the guard supplies the server's facts. It only gets stronger | none outside the invariant's guard hypothesis. `New_user_dist`'s new client's guard follows from `isWGS` alone (`wgsGuard_intro`) | **OK**, as in step 3 |
| the other 6 (`monitorStorageVersion`, `auth.NewAuthStore`, the four `bootstrap.wp_proof*`) | step 3's names only. None of the §1.9 names | unchanged | unchanged (bootstrap posts at tag `none`; `monitorStorageVersion`'s `bemuP` pass-through, postderiv row 7) | **OK**, as in step 3 |

## The `kb = none` default-instance record (coordinator-E's ruling 2)

**No axiom supplies an `isKeyBackendG` of its own at the default `Req`/`Syn`.**
- No axiom statement applies `isKeyBackendG`/`isKeyBackendGR` with the default arguments. The default-argument applications
  are all in proved specs, not axioms: `store.rangeEvents`, `store.restore` and `RestoreNC`.
- Every occurrence that an axiom reaches is `physOk`'s, at `storeReq γ`/`storeSyn γ`, inside a handle the axiom's pre hands
  over.

**When such a handle's names have `γ.kb = none`, that occurrence is exactly the default.** `kbReq none = fun X Y => □ (X -∗ ∀ D, Y D)`
and `kbSyn none = fun _ => True` (`InvStore.lean`, `kbReq`/`kbSyn`). There the new clause and the old one are interderivable:
- **old to new.** Given `X` and `Y`, take the old clause at `Y' := ∀ D, Y D`, whose `Req` is the new default `□ (X -∗ ∀ D, Y D)`.
  Its post `RT ∗ ∀ D, Y D` gives `RT ∗ ∃ D, Y D ∗ True` at any `D`, since `backend.Data = GMap GoString BktData` is inhabited by `∅`.
- **new to old.** Take `Y := fun _ => Y0`, then drop `True`.

At `kb = some d` the new clause implies the old. This is the direction in which `isMvcc` gets stronger.

No axiom fixes `kb` at all: `mvccOpen`'s and `mvccTxn`'s physical names are existential, and `mvccBackend`'s are `some d`.

## Checks at `c1f6b0c9b2`

| check | result |
|---|---|
| full `lake build --packages=/shared/tmp/manifest-e52e.json` | green (74943 jobs), no new `sorry` |
| `etc/tier-check.py --check` | ok, 191 known violations (unchanged) |
| `etc/import-all-check.py --check` | ok, 15 sealed modules, 0 violations |
| `etc/gen-init.py --check` | 333 files up to date |
| `etc/copy-part.py --check` | 0 differ (RaftNoAx, Hraft, KvRaft) |
| `etc/bounds-check.py --check` | ok (379, baseline 379) |
| `etc/mode-check.py --check` | ok (210, baseline 210) |
| `etc/gen-raft-tla.py --check` | 1134 generated modules up to date |
| `etc/api-check.py etc/api/*.txt --check` | all ok |
| `etc/tcb-report.py --reuse --check` | trust base matches `etc/tcb-baseline.txt` (311 axioms, 0 sorries, 63 opaques) |
| `etc/tcb-report.py --reuse --collection etc/tcb-collections/*.txt --check` | all match |

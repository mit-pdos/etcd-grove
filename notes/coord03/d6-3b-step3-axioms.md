# d6 (3b) step 3 (§1.1-1.8): the per-axiom check of the 27 axioms the reach scan found

Branch `d6-3b-s3/2026-12-07` @ `563da2371b` (built; `.lake/tcb.json` of `da6a43eb88`, whose Lean is the same: the head
commit is STATUS only). D6-3B-3, 2026-12-07. Read-only.

## Method (mechanical, at the built head)

1. **Scan** (`etc/tcb-report.py --reuse --collection …/d63b-reach.txt`, `roots .`, `axioms ^$`, `nomention` of the 18 names):
   27 axioms mention `BMode`, `BMode.crash`, `cmtInvKc`, `cmtInvM`, `kbStepI`, `kbSyncI`, `kbIcLaw` and `isBackend`; 21
   also `isMvcc`. **None** mentions `kbIcM`, `certK`, `cmtCert`, `bSynced`, `commitReqD`, `hooksReqD`, `storageReq`,
   `KV.Commit.contract` or `ForceCommit.spec`.
2. **(a) Only through `isBackend`/`isMvcc`** (`/shared/tmp/d63bs3/ax/paths.lean`: a BFS over each axiom's type and the
   bodies of this repository's definitions it reaches, *not entering* `backend.isBackend` and `mvcc.api.isMvcc`, looking
   for any of the 17 changed backend/mvcc names). Result: **no changed name is reachable from any of the 27 without passing
   through `isBackend` or `isMvcc`.** So no axiom names a mode, the payload (`KB`, `IC`, `Out`), `kbIcM`/`cmtCert`/`certK`
   or a tag in its own text.
3. **Polarity of every `isBackend`/`isMvcc` occurrence** (`/shared/tmp/d63bs3/ax/pol.lean`: walks the axiom's type,
   unfolding definitions with their arguments, signs flipped on the left of `-∗`/`→`/`⊢`, `Iris.inv`'s content and `Eq`
   counted as mixed (±), class projections (`Wp.wp`, `fupd`, …) monotone; occurrences inside `isBackend`/`isMvcc` not
   entered; full output `/shared/tmp/d63bs3/ax/pol-all.out`, per-axiom summary `/shared/tmp/d63bs3/ax/summary.txt`).
   `-` = the axiom's implementer receives it (pre position); `+` = the axiom claims it (post position); ± = inside an
   invariant (or lock invariant) whose content the implementer opens and closes.

`isBackend γ P W Pk b := isBackendX … (∃ md, cmtInvM γ P W Pk md ∗ bModeTag γ md.tagOf)` (`InvBackend.lean:2420-2421`):
every occurrence quantifies the mode inside it; none of the 27 fixes `md` or a tag except through `isStopChansM`
(bootstrap's posts, below).

## The table

| axiom | where it reaches | positions found | verdict | evidence |
|---|---|---|---|---|
| `bootstrap.wp_proof_dist` (`etcdserver/bootstrapDist.lean:152`) | post `bootOk` (`Spec/…/bootstrapDist.lean:98`) = `bootOkK … none` (`InvBoot.lean:637-641`): `Hnew` (`:578-581`, `match t`, at `none` `backend.newPostK`) ∋ `isBackend`; `#HmetaSnap` (`:530-539`) and `clusterApplyRest` hold `isBackend` on a wand's left | `+` ×2 (`newPostK`, and the `some _` arm of `bootOkK.match_1`, dead at `t = none`), `-` ×2 (`HmetaSnap`, `clusterApplyRest`) | **OK.** Post at tag `none`: `newPostK … = newPostKM … none` (`InvNew.lean:185-190`) holds `isStopChansM γ … b none` (`:172`), whose `isStopChansAtM` holds `bModeTag γ none` (`InvStop.lean:124-127`, `:155-156`); with `isBackend`'s `bModeTag γ md.tagOf`, `bModeTag_agree` (`InvBackend.lean:1866`) gives `md.tagOf = none`, so `md = .plain` (`BMode.tagOf`, `:2302-2304`): the crash arm is unreachable. The `-` occurrences are mode-generic (∃ md inside a wand's left: ∀ md for the implementer; `applyMetaAt` reads `isBackendX`'s fields) | as left |
| `bootstrap.wp_proofOne` (`bootstrapOne.lean:80`) | the same `bootOk` (`Spec/…/bootstrapOne.lean:82`) | the same 2 `+`, 2 `-` | **OK**, as `wp_proof_dist` | as above |
| `bootstrap.wp_proofUnserved` (`bootstrapUnserved.lean:91`) | the same `bootOk` (`Spec/…/bootstrapUnserved.lean:84`) | the same 2 `+`, 2 `-` | **OK**, as `wp_proof_dist` | as above |
| `bootstrap.wp_proofRestart` (`bootstrapRestart.lean:104`) | `bootstrapRestartContract` (`InvRestart.lean:1101`), post `bootOkR` (`:1161`) = `bootOkRK … none` (`:1009-1014`): `Hnew` = `bootNewPoolM … t` (`:967-969`) ∋ `isBackend`; `#HmetaSnap` (`:920-929`), `clusterApplyRest` | `+` ×1 (`bootNewPoolM`), `-` ×2 | **OK.** `bootNewPoolM … none` holds `isStopChansM … none` (`BootBackend.lean:163-166`) ⇒ `bModeTag γ none` ⇒ plain, as above; the `-` ones mode-generic | as left |
| `auth.NewAuthStore.wp_proof` (`auth/NewAuthStore.lean:26`) | pre `backend.isBackend d.γB d.P W Pk d.be` (spec `Spec/…/auth/NewAuthStore.lean`); post's `authApplyOk`, `authRecoverOk` hold it on a wand's left | `-` ×3, no `+` | **OK**: pre only, mode-generic | `pol-all.out` |
| `EtcdServer.leaseTimeToLive.wp_proof` | pre `isServerReadM` (`ReadOn.lean:98`) → `srvReadFieldsAtM` (`:70`): `isMvcc` (−) and `isApplyLessor` → `revokeClause` (`apply/Contracts.lean:381-403`) → `mvccDeleter` (`mvcc/Api.lean:485-492`) → `mvccBackend` ∋ `isBackend`; and `mvccTxn` → `isStore` → the store's lock invariants → `isKeyBackendG` → `storeReq`/`kbReq`/`bkReq` (`InvStore.lean:2344`) ∋ `isBackend` | `isMvcc`: `-` ×2, `+` ×1; `isBackend`: `-` ×95, `+` ×95, ± ×35 | **OK (pass-through).** Every `+`/± `isBackend` is at the same arguments as a `-` one and is handed back, never minted: (i) the deleter the implementer passes to the revoke contract (its pre `mvccBackend γ q B P` and its post the same `B`, ∀ B in the deleter's own spec); (ii) `bkReq`'s `∃ W Pk, isBackend γB P W Pk b` at the store's physical names, inside the store's own lock invariants (opened and closed, content persistent); (iii) the one `+ isMvcc` is the same handle returned. No tag fixed, no crash arm named | `summary.txt`; paths in `pol-all.out` |
| `EtcdServer.rangeStream.wp_proof` | the same `isServerReadM` | the same counts | **OK (pass-through)**, as `leaseTimeToLive` | as above |
| `EtcdServer.monitorStorageVersion.wp_proof` | pre `srvSVRes` (`InvStorageVersion.lean:70`) → `srvBemuReaderAt` (`InvApplyAll.lean:139`: `ownRWMutex … (bemuP …)`) → `bemuP` (`:93-96`) → `srvBeRO` ∋ `isBackend` | `-` ×1, `+` ×1, ± ×1 | **OK (pass-through)**: `bemuP` is `s.bemu`'s lock resource (`∃ d, … ∗ srvBeRO d ∗ …`); a reader takes it and gives the same `d` back. No tag fixed | `summary.txt` |
| `etcd_dist.NewPeerHandler_dist.wp_proof` (`dist/NewPeerHandlerDist.lean:61`) | pre `srvPeerServeOk` (`PeerServeOk.lean:50`) → `isServerReadM` (as `leaseTimeToLive`), `hkvSrvOk` (`isMvcc`, −), `srvRunPool` (`InvServe.lean:171`) → `srvBemuReader` | `isMvcc` `-` ×3, `+` ×1; `isBackend` `-` ×95, `+` ×95, ± ×36 | **OK (pass-through)**, as `leaseTimeToLive` and `monitorStorageVersion` | `summary.txt` |
| `etcd_dist.Serve_dist.wp_proof` (`dist/ServeDist.lean:120`) | pre `etcdstart.memberUpL`/`memberUpOnL` (`dist/MemberLessor.lean:98`, `:256`, by the auth mode's `if`) → `isServerReadM`, `srvBemuReader`, `srvRunPool`, `srvWatchBuilt` | `isMvcc` `-` ×2, `+` ×1; `isBackend` `-` ×96, `+` ×96, ± ×37 | **OK (pass-through)**, as above | `summary.txt` |
| `etcd_dist.Watch_dist.wp_proof` (`dist/WatchDist.lean:156`) | `watchClientAt` → `isNewClient` → `isClientWatcherCore` (`client/v3/InvWatcherCore.lean:40`) → (inv) `watcherMu` (`InvWatch.lean:1511`) → `wgsGuard` (`:1482-1483`: `□ (watchSrvFacts V -∗ isWGS …)`) → `watchSrvFacts` (`:735`) → `watchConnFacts` (`:626`) → `watchMemberFacts` (`:541`) → `srvKVFacts` (`:418`) → `srvKVCore` (`ReadOn.lean:474`) → `□ kvStoreInvG` (`KVStoreCore.lean:103`) ∋ `isMvcc` | one occurrence, ± (inside the client watcher's lock invariant), and there on the **left** of `wgsGuard`'s wand | **OK**: `isMvcc` only (no `isBackend` outside it: step 2); as a hypothesis of the guard (who uses the guard supplies the server's facts), inside an invariant the implementer opens and closes; no mode or tag | `summary.txt` |
| `etcd_dist.RequestProgress_dist.wp_proof` (`dist/WatchDist.lean:179`) | the same chain | the same ± | **OK**, as `Watch_dist` | |
| `etcd_dist.authd.WatchOn_dist.wp_proof` (`dist/WatchOnDist.lean:93`) | the same chain | the same ± | **OK**, as `Watch_dist` | |
| `etcd_dist.authd.{Auth_AuthEnable, Auth_RoleAdd, Auth_RoleGrantPermission, Auth_UserAdd, Auth_UserGrantRole}_dist.wp_proof` (5; `dist/Auth*Dist.lean`) | `authClientAt` → `isNewClient` → the same chain | the same ± (one each) | **OK**, as `Watch_dist` | |
| `etcd_dist.authd.{KV_DeleteOn, KV_GetOn, KV_PutOn, Txn_CommitOn}_dist.wp_proof` (4) | `userClientAt` → `kvClientAt` → `isNewClient` → the same chain | the same ± | **OK**, as `Watch_dist` | |
| `etcd_dist.authd.{Lease_GrantOn, Lease_LeasesOn, Lease_RevokeOn, Lease_TimeToLiveOn}_dist.wp_proof` (4) | `leaseUserAt` → `view.leaseClientAt` → `isNewClient` → the same chain | the same ± | **OK**, as `Watch_dist` | |
| `etcd_dist.authd.New_user_dist.wp_proof` (`dist/NewUserDist.lean:51`) | post: a new `isNewClient` → the same chain | the same ± | **OK**: as `Watch_dist`; in the new client's guard the server's facts are the wand's hypothesis (`wgsGuard`), not claimed (a guard follows from `isWGS` alone, `wgsGuard_intro`, `InvWatch.lean:1490`) | |

(16 client axioms: `Watch_dist`, `RequestProgress_dist`, and the 14 `authd.*_dist` = `WatchOn` + 13 above.)

## Verdict

**No blocker.** No axiom fixes a crash mode, names the payload (`KB`, `IC`, `Out`, `gic`, `gout`), or unfolds the crash arm
(`kbIcM`, `cmtCert`, `IC`, `certK`, `cmtInvKc`): they reach the changed names only through `isBackend` (∃ md inside) and
`isMvcc`. Every `+` (claimed) `isBackend` is either at tag `none` (the four bootstrap posts: `isStopChansM … none` +
`bModeTag_agree` ⇒ plain) or a pass-through of a `-` one at the same arguments (a contract's frame, a lock invariant's
content, the deleter handed on); none mints a backend in a mode of its choosing.

One refinement of the criterion as stated ("in a post: fix the tag to `none`"): the server axioms
(`leaseTimeToLive`, `rangeStream`, `monitorStorageVersion`, `NewPeerHandler_dist`, `Serve_dist`) have `+` occurrences that
are not at a fixed tag but pass-throughs, as above. They give back the `isBackend` they were given (persistent, the same
`γ P W Pk b`), so the meaning of the crash arm does not enter their truth.

## For §1.9 (the next branch)

The polarity walk shows that `isStore` already reaches `isBackend` through `isKeyBackendG` → `storeReq` → `kbReq` → `bkReq`
(`InvStore.lean:2344`), outside `isMvcc` (via `mvccTxn` → `isTxnReadT` → `isStore`). §1.9 changes exactly this clause,
so the re-scan after it must add `isKeyBackendG`, `isKeyBackendGR`, `bkReq`, `kbReq`, `kbSyn` and `storeReq` to the
`nomention` list, and the polarity walk must be re-run with them as targets.

# Review of `d74d66dc13` on `origin/b4r-r4/2026-12-05` (head `39e8de9aea`): the record token as a `Bool`, `recClosed`, the taken arm and `cmtKc_take`

**Verdict: sound, with notes.** I found no counterexample, and every axiom that reaches `cmtInvKc` passes (one is undecided, see "Not checked").

How I worked: I only read the sources. Nothing was built and `etc/tcb-report.py` was not run. To find which axioms reach the change, I wrote a scratch script that follows definitions through the source text. It over-reports where short names collide (`memW`, `memberAt`, `muInv`, `objAt`), so I checked every hop below by hand. Following your instruction, I wrote no files and made no commits, which overrides the skill's report/branch/audit-row steps. The worktree has been removed.

### The fact the argument rests on

Every axiom reaches the change only through `backend.isBackend γ P W Pk b`, never through `cmtInvKc` or `cmtBodyK` directly (I grepped `Spec/` and the definitions reachable from axioms). `isBackend` is `isBackendX … (∃ md, cmtInvM md ∗ bModeTag γ md.tagOf)` (`InvBackend.lean:2214`), so the mode `md`, and with it the payload `KB` and the token name `γt`, is hidden from every axiom. No axiom's justification opens the commit invariant: the axioms touch the backend only through the proved backend specs. The diff adds or removes no `axiom` or `sorry`, and those specs were re-proved against the new definition.

### Q1: the axioms that reach it, with polarity

**The four that hand `isBackend` out in their post.** All four pass, and they claim exactly what they did before:
- `bootstrap.wp_proofOne`, `wp_proofUnserved`, `wp_proof_dist`: the post holds `bootOk`, whose `Hnew` is `backend.newPostK`, i.e. the mode tag `none` (`InvBoot.lean` around 529, `InvNew.lean:185`).
- `bootstrap.wp_proofRestart`: the post holds `bootOkR := bootOkRK … none` (`InvRestart.lean`), with `Hnew` being `bootNewPoolM … none` (`BootBackend.lean`).
- In all four, the `none` tag carries `isStopChansM … none`, which contains `bModeTag γ none` (`InvStop.lean:127`). Together with `isBackend`'s own `bModeTag γ md.tagOf`, `bModeTag_agree` forces `md = plain`. The plain invariant `cmtInv` is unchanged by the commit.
- So no crash-mode invariant, no `recClosed` and no taken arm is handed out by any of them.
- These posts also contain wands that take `isBackend` as an argument: `clusterApplyRest` (`SnapRO.lean:290`) and `HmetaSnap` (`InvBoot.lean:494`). There the polarity is negative and the per-axiom argument below applies.

**The precondition axioms.** In every row, `isBackend` appears only with the mode existential:

| Axiom | Where `isBackend` enters the pre | Result |
|---|---|---|
| `auth.NewAuthStore` | `Spec/.../auth/NewAuthStore.lean:190`, directly, beside `bOpen` | passes: claims the same; `bOpen` rules out every `bStopped` arm |
| `EtcdServer.rangeStream` | `EtcdServer__rangeStream.lean:75` `isServerReadM` → `ReadOn.lean:73` `isMvcc` → … → `mvcc/InvStore.lean:2344-2346` `bkReq` (`□(X-∗Y) ∨ ∃ W Pk, isBackend ∗ commitReq`) | passes: claims the same |
| `EtcdServer.leaseTimeToLive` | `EtcdServer__leaseTimeToLive.lean:144`, same path | passes: claims the same |
| `EtcdServer.monitorStorageVersion` | `EtcdServer__monitorStorageVersion.lean:54` `srvSVRes` → `InvApplyAll.lean:139` `srvBemuReaderAt` → `bemuP` (`:93-95`, `srvBeRO d`) → `InvApplier.lean:895` | passes: claims the same |
| `etcd_dist.Serve_dist` | `ServeDist.lean:90-91` `memberUp(On)L` → `MemberLessor.lean:103` `srvRunPool` → `InvServe.lean:171-173` `srvBemuReader` → `bemuP` | passes: claims the same |
| `etcd_dist.NewPeerHandler_dist` | `NewPeerHandlerDist.lean:87` `srvPeerServeOk` → `PeerServeOk.lean:50-53` (`srvRunPool`, `isServerReadM`) | passes: claims the same |
| `etcd_dist.Watch_dist` | `WatchDist.lean:70` `watchClientAt` → `isNewClient` (`InvClientNewResult.lean:170`) → `InvWatch.lean:1486` `□(watchSrvFacts V -∗ isWGS …)` → `watchConnFacts`/`watchMemberFacts`/`srvKVFacts` (`InvWatch.lean:629/544/418`) → `isMvcc` → `bkReq` | passes: claims the same. `isBackend` sits on the left of a wand inside the pre (positive); the wand is a proved fact about definitions |
| `etcd_dist.RequestProgress_dist` | `WatchDist.lean:93`, same path | passes |
| `etcd_dist.authd.WatchOn_dist` | `WatchOnDist.lean:80`, same path | passes |
| `authd.Auth_AuthEnable_dist`, `_RoleAdd_dist`, `_RoleGrantPermission_dist`, `_UserAdd_dist`, `_UserGrantRole_dist` | `authClientAt` at `AuthAuthEnableDist.lean:45`, `AuthRoleAddDist.lean:45`, `AuthRoleGrantPermissionDist.lean:47`, `AuthUserAddDist.lean:47`, `AuthUserGrantRoleDist.lean:46` → `isNewClient` → same path | 5 × passes |
| `authd.KV_GetOn_dist`, `KV_PutOn_dist`, `KV_DeleteOn_dist`, `Txn_CommitOn_dist` | `userClientAt` at `KVGetOnDist.lean:64`, `KVPutOnDist.lean:54`, `KVDeleteOnDist.lean:62`, `TxnCommitOnDist.lean:81` → `kvClientAt` → `isNewClient` | 4 × passes |
| `authd.Lease_GrantOn_dist`, `_LeasesOn_dist`, `_RevokeOn_dist`, `_TimeToLiveOn_dist` | `leaseUserAt` at `LeaseGrantOnDist.lean:52`, `LeaseLeasesOnDist.lean:49`, `LeaseRevokeOnDist.lean:52`, `LeaseTimeToLiveOnDist.lean:84` → `isNewClient` | 4 × passes |
| `authd.New_user_dist` | `isNewClient` in the post (`NewUserDist.lean:55`); `watchSrvFacts` is on the left of a wand there, so negative | passes |
| `etcdhttp.versionHandler.wp_proofRaft` (a 24th, beyond the 23 you listed) | `versionHandlerRaft.lean:47` `srvBemuReader` → `bemuP` | passes |

My trace finds that `monitorClusterVersions`, `etcd_noRefusal` and `etcd_noOtherRefusal` do **not** reach `isBackend`. Their only paths went through the name collisions above. If they do reach it, the same argument covers them.

**Why each of these claims less, or the same:**
- **Before `Close`:** every arm the commit adds or loosens needs `bStopped`. A pre holding `bOpen` (NewAuthStore, and the server axioms through the backend's open shares) contradicts `bStopped`.
- **The running arm:** `recTok` (a `ghostVar gk 1 ()`) became `recTokF` (a `dghostVar gk 1 false`). Both are exclusive, so the arm is equally hard to establish.
- **The stopped-unclosed arm** now also needs half of the token. It is harder to establish, so a precondition holding it claims less.
- **After `Close`:** the real `isBackend` is persistent, so it survives `Close` under both the old and the new definition. Any axiom therefore already had to be correct for a closed backend.

### Q2: counterexample attempts

**Forging the token, or duplicating a half: not possible.**
- `recTokD γ dq b` is tied to the one name `gk`. `gk` is fixed by `dghostVar γ.txb discard (gm,gc,gt)` and `dghostVar gt discard (t,gk,gic)`, both allocated by the constructor (`NewAlloc.lean` `backend_initG`, `dghostVar_alloc false`).
- `recTokD_valid` makes the fractions add up, so there is no third half. `recTokF` excludes `recTok` and `recClosed`, and `recTok` excludes `recClosed`.
- `recClosed` is reachable only through `recTok_close`, which takes both halves. Those are the stopped arm's half and the half `stopOutM` hands to `Close`. So `recClosed` exists only after `Close`'s commit.
- In plain mode the token is allocated and then dropped, so nothing can ever own it.

**Finding (a note, not unsound): `isBackend` can be forged after a crash-mode `Close`.**
- The new taken arm is `bStopped ∗ recClosed ∗ token γt`. Both `bStopped` and `recClosed` are persistent and can be read out of the real invariant.
- So after a crash-mode `Close`, anyone holding `isBackend` can allocate a second `inv cmtN (cmtBodyK … KB' γt' ∨ …)` with an arbitrary `KB'` and a fresh `γt'`. That gives a second, valid crash-mode `isBackend γ …` for the same backend. The other conjuncts (`kbStepI`, `kbIcLaw`, `bModeGic`, the saved predicate `gic`) are persistent and can be copied; `kbStepI KB' IC` holds for `KB' := fun _ _ => True`.
- The old closed arm needed the exclusive `recTok`, so this is new. There was already a forgery of the same kind after a crash, through the `crashed ∗ token γt'` arm.
- It is harmless because the mode is existential in every axiom, the real invariant persists anyway, and the proved backend specs on a stopped backend are refuted by `bOpen` or never use the content.
- What it does mean: no proof may infer that two `isBackend`s of one backend agree on `KB` or `γt`. Only `IC` is pinned (`bModeGic_savedPred_agree`). If that uniqueness is ever needed, pin `KB` under a saved predicate the way `IC` is.

**The `(file ∨ token γt)` disjunct and `cmtKc_take`/`cmtKc_untake`** (`InvNew.lean:286-370`):
- `cmtKc_take` refutes the running arm (`recTokF_recClosed`), the stopped arm (`recTok_recClosed`), the taken arm (`token_exclusive`) and the crashed side (`notCrashed`).
- `cmtKc_untake`, on the crashed side, gives `token γt` back by putting the file back. This happens only inside proofs and gives no axiom anything.
- No panicking Go program gets a no-panic triple from this.

### Q3: does it match etcd at the pin?

The etcd fork is at `d60ae0595` plus the three kv fixes, which touch neither the backend nor the snapshot path.

- **`Close`** (`server/storage/backend/backend.go:484-490`): `close(stopc)`, then `<-donec` (the run loop runs `CommitAndStop`), then `db.Close()`.
  - The stop sets `bStopped`, keeps half the token beside bbolt's record and sends the other half to `Close`.
  - At `db.Close`'s commit the halves join into `recClosed`, and the durable file goes into the closed arm.
  - That file is the last fsynced commit: `newFileM` requires `noFsync = false`. This matches.
- **A crash between the stop and `Close`:** the crash handler holds `token γt`, takes the record from the stopped arm and leaves `crashed ∗ token γt`. This matches: the db is still open, and the crash loses everything.
- **`Close`, then restart.** `RecoverSnapshotBackend` (`server/storage/backend.go:113-125`, called from `bootstrap.go:534`) calls `oldbe.Close()` and only then `os.Rename`. So the witness exists before the take, as `rsbRecPreM`'s `recClosedM γo t -∗ renStep …` requires.
- **A crash between `Close` and the take:** the file is in the closed arm, and the crash handler takes it with `γt`.
- **A crash after the take:** the taken arm holds `token γt`, so a handler holding `γt` refutes that arm, and the file is wherever the taker put it.
- **Note (a future gap, not unsound):** the runtime `applySnapshot` (`server/etcdserver/server.go:1080` and `:1150-1158`) renames the snapshot over the backend path *before* the old backend is closed, asynchronously. `cmtKc_take` needs `recClosed`, so it cannot serve a crash-mode proof of that path as written. Today that path is plain mode only.

### Q4: other changes on the branch

- No `axiom`, `sorry` or `opaque` lines change, and nothing changes in `etc/tcb-baseline.txt` or the collections.
- **`InvStop.lean` `bClosedM` / `recClosedM`:** reached only by proved specs (`backend.Close`, `RecoverSnapshotBackend`, `recoverSnapshot`, `EtcdServer.Cleanup`), by no axiom.
- **`InvNew.lean` `newFileM` (now with `osAUnc` and `bkRecAt`) and `Proof/os/SharedAu.lean` `osAUnc`:** reached by no axiom; my script's one hit, the bridge's `New.wp_proof`, is a name collision.
- **`InvCrashImage`, `SrvFilesLent`, `RenStep` (`srvFilesLent`, `srvRowsT/P`, `walImgRow`, `bkRenRow`, `renStep`):** reached by no axiom.
- **`bootOkRK`:** reached only by `bootstrap.wp_proofRestart`, at `none`, so the plain text; its `Hpath` was already reviewed.
- **`Spec/os/OpenFileS.lean`:** the error arm is narrowed. `os.OpenFile` is proved, so this is not an axiom.
- **bbolt `ApiCrash`, mvcc `EtcdBackend`:** only `Timeless` instances were added.

### Not checked

- The tracer is textual and the hops are hand-checked, so a path through a collided name could be missed. `etc/tcb-report.py --roots` after a build would confirm the list.
- The three axioms I judged not to reach `isBackend` (`monitorClusterVersions`, `etcd_noRefusal`, `etcd_noOtherRefusal`) are therefore **undecided** rather than confirmed; if they do reach it, the argument above still holds.

No issue was found in the verified Go code, so nothing goes in `issues/`.
## Reach confirmed by `etc/tcb-report.py` (2026-12-06, at `39e8de9aea`, VM build exit 0)

A scratch collection (`roots .`, `nomention backend.isBackend`, `backend.cmtInvKc`, `backend.cmtBodyK`) over all roots:
81 pairs, exactly 27 axioms, each mentioning all three names: the four `bootstrap.wp_proof*`,
`EtcdServer.{leaseTimeToLive,monitorStorageVersion,rangeStream}`, `auth.NewAuthStore`,
`etcd_dist.{NewPeerHandler,RequestProgress,Serve,Watch}_dist` and the 15 `etcd_dist.authd.*`. All 27 are rows of the
table above (all pass). `monitorClusterVersions`, `etcd_noRefusal` and `etcd_noOtherRefusal` (undecided above) do not
reach them, nor does `etcdhttp.versionHandler.wp_proofRaft` (the table's extra row). Every axiom is decided.

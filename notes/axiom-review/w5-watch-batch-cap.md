**Verdict: SURVIVES.** One axiom mentions the strengthened predicates in its post: `New_user_dist`, through `isNewClient`, inside the watcher lock's invariant. That mention is benign: see "Post-holders". No axiom is refuted. Each new conjunct is true of the Go code at every send path.

# Non-author check: W5 (e1), the Watch batch cap and sublist in mvcc's API and invariant (#81)

2026-12-06. Helper s14k (grpc lead 14), read-only. Branch `grpc-wapi/2026-12-06`, head `156a54d9ca`, checked out in the
worktree `/shared/etcd-grove-wt/grpc-l14k`. Go: `.lake/go-src/etcd` (`d60ae05`, the pinned fork).

This is a reasoning review in the `axiom` skill's form. I wrote no Go program and no Lean counterexample, for two reasons:
- Every new conjunct is proved in Lean over the translation. Only the axioms' polarity is trusted.
- Every attack below ends at a Go fact that the translation's proof already uses.

## The change (trusted text)

- `mvcc.api.wsRecvOk` (`Spec/.../mvcc/ApiState.lean:189`), item 1, per response: `List.Sublist r.evs (logEvents σ.notifiedLog 0 σ.notifiedLog.length) ∧ (evRevs r.evs).length ≤ watchBatchMax`. Here `watchBatchMax := 1000` (`:113`) and `evRevs := (evs.map modRev).eraseDups` (`:115`).
- `mvcc.watcher.send.spec`'s pre gains `(evRevs evm).length ≤ watchBatchMax`. It is reached by no axiom.
- `mvcc.victimBatchOk` gains the cap. `mvcc.evsWf`'s doomed branch keeps `List.Sublist evs (watchEvents L r lo d)`.
- `mvcc.api.sent.respShape` carries both facts. All of these are inside the sealed `mvcc.api.isMvcc`.

## 1. Against Go: is each new claim true at every send path?

| Path | Go (pinned) | Cap ≤ 1000 distinct revisions | Sublist of the notified log's events |
|---|---|---|---|
| `notify` | `watchable_store.go:481-505` | `eb.revs != 1` panics (`:484-489`), so the batch has exactly 1 revision. | The batch holds the events of the pending revision `rev`, filtered by key and by `ModRevision >= w.minRev` (`newWatcherBatch`, `watcher_group.go:71-90`). They are in the model's `notifiedLog = log ++ [pending]`. |
| `syncWatchers` | `:358-428`, `rangeEvents` `:430`, `kvsToEvents` `:457` | `eventBatch.add` (`watcher_group.go:39-63`) never appends once `revs` would pass `watchBatchMaxRevs = 1000` (`:28`). It counts a revision only when `evRev > ebRev`. The input is in revision order (bucket keys `(main,sub)` big-endian, a put's `ModRevision` equal to its key's main, a tombstone's patched to it), so the distinct revisions are exactly `revs ≤ 1000`. The variable is unexported; it is pinned `↦□ 1000` at init (`Base.lean:234`). | It reads `[minRev, curRev+1)` of the bucket. `chooseAll` (`watcher_group.go:241-270`) removes every watcher with `minRev < compactRev` and sends it a compaction response, so `minRev ≥ compactRev`. A compacted bucket keeps a subset of each key's revisions (the last one at or below `c`; for a revision writing a key twice, only the last sub-revision, `nonissues/etcd-mvcc-watch-compact-rev-subrev-lost.md`), in order. So a batch is a sublist of the log's events, never a reordering. `curRev` is committed, so it is in `notifiedLog`. |
| victims | `moveVictims` `:296-356` | `w.send(... Events: eb.evs ...)` (`:309`) resends the same `eb`, which was made by `notify` (1 revision) or `syncWatchers` (capped). A failed resend re-queues the same `eb`. `victimBatchOk` records the cap. | Same `eb`, so the same sublist. |
| progress | `progressIfSync` `:528-552` | `Events` is empty. | Empty. |
| compaction | `chooseAll` `:256-258` | `Events` is empty. | Empty. |

**Is "the notified log" the right reference?** Yes.
- `σ.notifiedLog` includes the revision being committed, so `notify`'s events (sent before `End` publishes `currentRev`) are already in it.
- It only grows. `notify`/`commitPending` keep it as a prefix. `Restore` sets it to the restored `L'`, of which the old one is a prefix (the `watchableStore.Restore.spec` premise). Compaction changes only `crev`.
- So `L <+: σ.notifiedLog` at every receive step (`lbsOk`). `wsRecvOk_of_sent'` composes `logEvents_sub_prefix`, so it compares against the receiver's state, not the sender's.
- After a `Restore`, the restored revisions' events go out through `syncWatchers` from `L'`, which is the new notified log.

**Event values.** At mvcc level `PrevKv` is nil on every path (`kvsToEvents`, `End`'s events, `newWatcherBatch` copying nil). `evOfKv` also has `prevKv = none`. That the values are equal (`EvM` equality) is the proved backend/log tie, unchanged by W5.

All five claims are true, and all are also proved over the translation:
- `memberBatch_evRevs_le` / `ebCap_add` (`WatchBatchCap.lean`);
- `sw_evsWf_step`'s `hsub`;
- `watchEvents_sub_all`, `evsWf_sub_cert`, `holds_own`/`holds_cmp`/`holds_all`.

## 2. The 21 axioms: where the predicates appear, and the verdict

I located the predicates with a textual tool. It is `reach4.py`'s parser restricted to each spec's pre (before `RET`) and post (after `RET …;`), with paths through English-word declarations (`in`, `of`, `until`, `on`, ...) removed as false matches. The script is `py/post2.py` and its output is `post2.txt` (raw: `post.txt`). I confirmed every post hit by reading the definitions. Paths:

- **T** (the address table): `membersAt`/`etcdAddrAt` → `etcdSvc` → `etcdWatchSvc` (or `etcdSvcOn` → `etcdWatchSvcOn`) → `etcdWatchDnV(On)` → `v3rpc.watchDnT` → `mvccOk` → `rcvSnapG` → `wsRecvOk`.
- **W** (the watcher lock): `isNewClient` → `isClientWatcherCore` → `sync.isMutex … (watcherMu …)` → `wgsGuard = □ (watchSrvFacts V -∗ isWGS V G)`. In the antecedent, `watchSrvFacts` → … → `srvKVCoreM` → `kvStoreInvG` → `isMvcc`. In the consequent, `isWGS` → `respcE` → `v3rpc.watchDn` → … → `wsRecvOk`.
- **S** (the server): `isServerReqM`/`isServerReadM` → `srv*FieldsAtM` → `isMvcc` (→ `respShape`/`evsWf`/`victimBatchOk`).

| # | Axiom (file:line) | Spec (file:line) | Pre | Post | Verdict |
|---|---|---|---|---|---|
| 1 | `EtcdServer.leaseTimeToLive.wp_proof` `Proof/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__leaseTimeToLive.lean:31` | `Spec/…/EtcdServer__leaseTimeToLive.lean:138` | S (`isServerReqM`, `isServerReadM`) | none: `levelTok`, `r ↦`, response, lease facts | **unchanged**: premise only. It makes no watch send (lessor lookup or HTTP forward), so the stronger invariant is preserved. Not a post-holder. |
| 2 | `EtcdServer.rangeStream.wp_proof` `…/EtcdServer__rangeStream.lean:28` | `Spec/…/EtcdServer__rangeStream.lean:70` | S | none: `mvccReaders` (`ownToks` only, `Api.lean:366`), `srvLgReader` (an RWMutex slot, `InvApplier.lean:398`), trace, errors | **unchanged**: premise only, reads only. Not a post-holder. |
| 3 | `etcd_dist.NewPeerHandler_dist.wp_proof` `Proof/…/examples/etcd/dist/NewPeerHandlerDist.lean:61` | `Spec/…/dist/NewPeerHandlerDist.lean:80` | S (`isServerReqM`), `srvPeerServeOk` → `hkvSrvOk` → `isMvcc` | none: `http.handlerOk (raftHttpNet …) pa (peerReqRes ∗ threadTok)`, `srvLgReader` | **unchanged**: premise only. The handler serves raft, membership and hashKV reads, with no watch send. Not a post-holder. |
| 4 | `etcd_dist.Serve_dist.wp_proof` `…/dist/ServeDist.lean:118` | `Spec/…/dist/ServeDist.lean:78` | `memberUpL`/`memberUpOnL` → `isMvcc`; `etcdAddrAtW` (T, the table it serves) | `True` | **claims more**: it serves the entry, so every Watch response it sends must meet the stronger `rcvSnapG`. This is true of Go (§1), and it is what the member's in-process watch path now proves. |
| 5 | `etcd_dist.Watch_dist.wp_proof` `…/dist/WatchDist.lean:156` | `Spec/…/dist/WatchDist.lean:64` | `watchClientAt` (T, W) | none: `isSpsc … (watchStateElemP Γ.kv …)`, consumer, cursor | **claims less** through T. Its implicit obligation, the `wgsGuard` of a stream it adds to the lock, claims more in the consequent and less in the antecedent. True: the stream is answered by a real member's proved handler (`WatchDist.lean` header, trigger (2)), or the guard is vacuous off `V.addrs = eps`. |
| 6 | `etcd_dist.RequestProgress_dist.wp_proof` `…/dist/WatchDist.lean:179` | `Spec/…/dist/WatchDist.lean:88` | `watchClientAt` (T, W) | `statusErrOk err` | Same as 5. |
| 7 | `etcd_dist.authd.Auth_AuthEnable_dist.wp_proof` `…/dist/AuthAuthEnableDist.lean:56` | `Spec/…/AuthAuthEnableDist.lean:38` | `authClientAt` (T via `membersAt eps Γ`, W) | `adminRepliedD` → `servedBy eps Γ mid` → `etcdAddrAt` (T) | **unchanged**: the post's `etcdAddrAt a Γ mid` (`a ∈ eps`) is the pre's persistent address fact. It is ghost agreement on which table the address was set with, made by the proved start law. It claims nothing about responses: serving the table is `Serve_dist`'s job. |
| 8 | `…Auth_RoleAdd_dist.wp_proof` `…/AuthRoleAddDist.lean:56` | `Spec/…:38` | as 7 | `adminRepliedD` → `servedBy` (T) | unchanged, as 7 |
| 9 | `…Auth_RoleGrantPermission_dist.wp_proof` `…/AuthRoleGrantPermissionDist.lean:56` | `Spec/…:40` | as 7 | `adminRepliedD` (T) | unchanged, as 7 |
| 10 | `…Auth_UserAdd_dist.wp_proof` `…/AuthUserAddDist.lean:56` | `Spec/…:40` | as 7 | `adminRepliedD` (T) | unchanged, as 7 |
| 11 | `…Auth_UserGrantRole_dist.wp_proof` `…/AuthUserGrantRoleDist.lean:56` | `Spec/…:39` | as 7 | `adminRepliedD` (T) | unchanged, as 7 |
| 12 | `…KV_DeleteOn_dist.wp_proof` `…/KVDeleteOnDist.lean:56` | `Spec/…:55` | `userClientAt` → `kvClientAt` (T via `membersAt eps Γ`, W) | `writeCheckedD` → `servedBy` (T) | unchanged, as 7 |
| 13 | `…KV_GetOn_dist.wp_proof` `…/KVGetOnDist.lean:62` | `Spec/…:55` | as 12 | `readCheckedD` → `servedBy` (T) | unchanged, as 7 |
| 14 | `…KV_PutOn_dist.wp_proof` `…/KVPutOnDist.lean:58` | `Spec/…:47` | as 12 | `writeCheckedD` (T) | unchanged, as 7 |
| 15 | `…Lease_GrantOn_dist.wp_proof` `…/LeaseGrantOnDist.lean:56` | `Spec/…:43` | `leaseUserAt` → `leaseClientAt` (W, `etcdAddrAt ep`: T) | none | **claims less / unchanged**: premise only |
| 16 | `…Lease_LeasesOn_dist.wp_proof` `…/LeaseLeasesOnDist.lean:56` | `Spec/…:42` | as 15 | none | claims less / unchanged |
| 17 | `…Lease_RevokeOn_dist.wp_proof` `…/LeaseRevokeOnDist.lean:56` | `Spec/…:43` | as 15 | `writeCheckedD [ep]` → `servedBy` (T: the pre's `etcdAddrAt ep Γ mid`) | unchanged, as 7 |
| 18 | `…Lease_TimeToLiveOn_dist.wp_proof` `…/LeaseTimeToLiveOnDist.lean:54` | `Spec/…:74` | as 15 | none | claims less / unchanged |
| 19 | `…New_user_dist.wp_proof` `…/NewUserDist.lean:51` | `Spec/…/NewUserDist.lean:44` | `membersAt eps Γ` (T) | **`isNewClient cl eps V` (W)**, `servedBy` (T) | **post-holder; benign, unchanged in truth.** See below. |
| 20 | `…Txn_CommitOn_dist.wp_proof` `…/TxnCommitOnDist.lean:64` | `Spec/…:73` | as 12 | `writeCheckedD`/`txnReadCheckedD` → `servedBy` (T) | unchanged, as 7 |
| 21 | `…WatchOn_dist.wp_proof` `…/WatchOnDist.lean:93` | `Spec/…/WatchOnDist.lean:71` | `watchClientAt` (T, W), `watchFloorsD` (T) | `watchCheckedD` → `servedBy` (T) | unchanged on the post. Pre and stream obligation as 5. |

None of the three axioms coordinator-E singled out (`leaseTimeToLive`, `rangeStream`, `NewPeerHandler_dist`) hands out the invariant. Each holds `isMvcc` only in its pre, and the Go behind each makes no watch send.

### Post-holders

- **`New_user_dist`** (`Spec/.../dist/NewUserDist.lean:55`) returns `isNewClient cl eps V`. Through `isClientWatcherCore`, that holds `sync.isMutex (w.mu) (watcherMu V' w callSl)`. Its body is a `[∗map]` of `wgsGuard V' G = □ (watchSrvFacts V' -∗ isWGS V' G)` over the streams map.
  - The strengthened predicates occur only inside the lock invariant: `isMvcc` in the wand's antecedent (`watchSrvFacts`), and `wsRecvOk` in its consequent (`isWGS` → `respcE` → `watchDn`).
  - At `New` the map is empty (`client/v3/watch.go:259`, `streams: make(map[string]*watchGRPCStream)`). So the invariant the axiom asserts holds whatever `wgsGuard` means, and the post claims nothing new.
  - Whoever adds a stream carries the burden: the proved client code under `watchSrvFacts`, or `Watch_dist`/`RequestProgress_dist`/`WatchOn_dist` (rows 5, 6, 21).
  - `isNewClient` reached `wsRecvOk` before W5 too (`nom2.log` lists `New_user_dist` among the 18 for `wsRecvOk`). W5 only strengthens what a guard's consequent says.
- **`servedBy` in the posts of rows 7-14, 17, 19-21**: the persistent `etcdAddrAt a Γ mid` for an `a` whose `etcdAddrAt` is already in the pre. That is ghost agreement on the table's identity, set once by the proved start law. Its content changes identically in pre and post, so it is not a hand-out of the invariant.

## 3. Refutation attempts (the axiom skill's shapes)

- **Read the new conjunct off a remote member, and make Go violate it.** A client can get `etcdWatchDnV` content (hence `wsRecvOk`) only from responses on an address whose table is `etcdSvc`. That table is answered by `Serve_dist`'s real member, or by a program that proves `grpcServes` for the table itself, which is harder now. Go never sends a mvcc response with more than 1000 revisions or a non-sublist (§1). No program found.
- **Change the cap.** `watchBatchMaxRevs` is an unexported `var` for mvcc's own tests. No client package can write it, and the model pins it `↦□ 1000` at init. No attack.
- **Out-of-order events, breaking the `eraseDups` bound** (e.g. 10, 9, 8: `revs = 1` but 3 distinct). Every batch's input is in revision order: one revision for `notify`, and `rangeEvents`' bucket order, after compaction and `Restore` too. The proof's `RevSorted` premise is discharged by `logEvents_sorted`. No attack.
- **An event outside the notified log at the receiver.** `notify` is ahead of `currentRev` but inside `notifiedLog`. Restored revisions are inside the restored `L'`. Sync reads stop at the committed `curRev`. No attack.
- **The guard of the watcher lock (`New_user_dist`).** Vacuous at creation. Strengthening its consequent only adds obligations for stream inserters, and those are true (rows 5, 6, 21). No attack.

What I did not try:
- a Go test of the cap or of compaction (the pinned tree is shared and read-only; the claims are proved over the translation);
- the wire layer (`v3rpc` fragments), which W5 does not touch.

## 4. The two text deviations

- **`eraseDups` for E's `dedup`.** Lean core's `List.eraseDups = eraseDupsBy (· == ·)` keeps first occurrences. Mathlib's `dedup` keeps last occurrences. Under a lawful `BEq` (`w64`'s, from `DecidableEq`), both are duplicate-free with the same members, so their lengths are equal: the number of distinct revisions. The `length ≤ 1000` statement is the same.
- **`List.Sublist` for `<+`.** In core, `<+` is `scoped infixl:50 " <+ " => Sublist` in namespace `List` (`Init/Data/List/Basic.lean`). The three files do not open `List`, so the spelled-out form is the same proposition.

## Files

- Tool: `/shared/tmp/zeldovich-proving-3/grpc/s14k/py/{base,post,post2,q}.py`, inputs `specs.txt`, outputs `post.txt`, `post2.txt`.
- Nomention basis: `/shared/tmp/zeldovich-proving-3/grpc/s14f/nom2.log` (tcb-report at `156a54d9ca`).

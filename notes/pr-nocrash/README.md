# Re-proving `etcd_safe_nocrash` over every open etcd PR (2026-11-27/28)

Base: `lean` @ `c123838fbc`. For each open etcd-io/etcd PR (366 on 2026-11-27), an agent applied the PR to the Goose fork at its pinned revision, re-translated, and re-proved `etcd_safe_nocrash : etcd_robust_nocrash.spec` over the PR's code: full `lake build` green, statement and `TopLevelDefs` byte-identical, no `sorry`, `etc/tcb-report.py --collection etc/tcb-collections/etcd-dist.txt --check`. One branch per PR: `pr-nocrash/etcd-<n>` (report `notes/pr-nocrash/etcd-<n>.{md,json}` there); fork branch `pr-<n>-nocrash-goose-lean` in the fork clone. Agents did not see the October `pr-verify/*` runs.

Triage (by go/ast diff of non-test files against the functions the theorem verifies): tier A = changes a verified function (83); tier B = changes other declarations in packages the proof reaches (72); tier C = touches none of that (211, no agent).

## Outcomes

| outcome | tier A | tier B | tier C |
|---|---|---|---|
| proved | 59 | 30 | 0 |
| no-proof-change | 8 | 32 | 0 |
| proved-new-axioms | 8 | 6 | 0 |
| axiom-invalidated | 3 | 1 | 0 |
| pr-bug | 3 | 2 | 0 |
| not-applicable | 0 | 1 | 0 |
| stuck | 2 | 0 | 0 |
| untouched | 0 | 0 | 211 |

## Effort (medians; wall = sum of the agent attempts' own start/end; tokens from the agent transcripts, all attempts)

| tier | outcome | PRs | wall min | VM build min | Lean lines ± | output tokens | input tokens (incl. cache) |
|---|---|---|---|---|---|---|---|
| A | proved | 59 | 51 | 33 | 272 | 46930 | 14874166 |
| A | no-proof-change | 8 | 12 | 9 | 0 | 10024 | 2234262 |
| A | proved-new-axioms | 8 | 78 | 50 | 524 | 128346 | 43914030 |
| A | axiom-invalidated | 3 | 34 | 15 | 135 | 45491 | 8460037 |
| A | pr-bug | 3 | 5 | 0 | 0 | 21799 | 2655673 |
| A | stuck | 2 | 63 | 22 | 857 | 114350 | 41225200 |
| B | proved | 30 | 44 | 34 | 107 | 28998 | 6230894 |
| B | no-proof-change | 32 | 15 | 13 | 0 | 10566 | 2123804 |
| B | proved-new-axioms | 6 | 96 | 46 | 2357 | 164539 | 58026757 |
| B | axiom-invalidated | 1 | 24 | 5 | 0 | 38137 | 9750947 |
| B | pr-bug | 2 | 10 | 2 | 0 | 18380 | 2673080 |
| B | not-applicable | 1 | 2 | 0 | 0 | 7600 | 987060 |

Totals over the 155 PRs with agents: 121 agent-hours, 10.3M output tokens, 3.69B input tokens (almost all cache reads).

Lean lines: `.lean` files outside `Code/` and `GeneratedProof/`, as each agent counted them (they include regenerated `Link`/`Init`/`PkgTable` files).

## Per PR

| PR | tier | outcome | attempts | wall min | VM min | Lean + | Lean − | out tok | title |
|---|---|---|---|---|---|---|---|---|---|
| #18680 | A | proved | 1 | 50 | 33 | 17 | 44 | 22843 | [WIP] Execute the same validation for TXN to avoid data inconsistency |
| #19693 | A | proved | 1 | 48 | 32 | 242 | 223 | 106845 | Bootstrap from backend position |
| #19809 | A | proved | 1 | 32 | 25 | 230 | 112 | 65687 | Combine common txn arguments into TxnContext |
| #21202 | A | proved | 2 | 23 | 16 | 204 | 184 | 33545 | etcdutl: Add three parameters in order to support more complex hashkv  |
| #21203 | A | proved | 1 | 66 | 42 | 55 | 22 | 78170 | client/v3: Add configurable buffer limit for watch streams to prevent  |
| #21574 | A | proved | 1 | 70 | 48 | 422 | 232 | 184634 | Cleanup snapshot force |
| #21739 | A | proved | 1 | 62 | 29 | 121 | 44 | 26949 | clientv3: don't log warn/error for expected context cancellation on sh |
| #21744 | A | proved | 1 | 32 | 23 | 84 | 30 | 35397 | server, e2e: auto-promote learners that have caught up with the leader |
| #21764 | A | proved | 1 | 47 | 31 | 760 | 429 | 70995 | v3rpc: add lightweight request audit logging |
| #21765 | A | proved | 1 | 94 | 61 | 1734 | 469 | 234588 | [RFC] clientv3: add context-keyed channel pool |
| #21776 | A | proved | 1 | 54 | 37 | 273 | 160 | 42904 | [POC] feat: defragmented snapshots |
| #21829 | A | proved | 1 | 54 | 30 | 70 | 33 | 19588 | rafthttp: tolerate malformed peer version headers |
| #21874 | A | proved | 2 | 18 | 13 | 47 | 0 | 21794 | rafthttp: bound msgappv2 entry count and size before allocating |
| #21951 | A | proved | 1 | 92 | 60 | 378 | 77 | 128502 | server/mvcc: add index-driven compaction feature gate |
| #21968 | A | proved | 1 | 55 | 40 | 282 | 70 | 85363 | mvcc: don't return ErrCompacted when compacting on the latest revision |
| #21982 | A | proved | 1 | 77 | 42 | 1140 | 360 | 232340 | server: commit compaction deletes after unlocking batch tx |
| #22046 | A | proved | 1 | 56 | 40 | 157 | 12 | 51734 | snap: keep snapshot db files until they have been applied |
| #22051 | A | proved | 1 | 58 | 44 | 228 | 44 | 81332 | rafthttp: add byte-based backpressure to stream replication |
| #22096 | A | proved | 1 | 53 | 41 | 971 | 150 | 107010 | mvcc: expose the logical live-keyspace size as a metric |
| #22126 | A | proved | 1 | 57 | 33 | 32 | 4 | 28670 | server: add defer cancel for context lifecycle safety and close respon |
| #22215 | A | proved | 1 | 59 | 33 | 1372 | 403 | 158600 | etcdserver: refactor baseReadTx |
| #22242 | A | proved | 1 | 51 | 32 | 495 | 31 | 76676 | trace: fix nonblocking read loop in issue #22214 |
| #22245 | A | proved | 1 | 73 | 43 | 841 | 518 | 173165 | Add lease test cases for TestKVGet |
| #22408 | A | proved | 1 | 44 | 34 | 150 | 42 | 48013 | cache: apply the configured back-off and Get timeout |
| #22475 | A | proved | 1 | 53 | 30 | 421 | 217 | 119748 | mvcc: add live KV payload size metric |
| #22481 | A | proved | 1 | 28 | 24 | 13 | 1 | 16158 | rafthttp: prevent peerStatus from latching inactive after stream recov |
| #22495 | A | proved | 1 | 68 | 26 | 745 | 100 | 149127 | pkg/wait: avoid full map scan in applyWait.Trigger |
| #22496 | A | proved | 1 | 53 | 46 | 409 | 34 | 73885 | etcdserver: decouple queued apply jobs from raft log lifetime |
| #22510 | A | proved | 1 | 52 | 39 | 187 | 67 | 70245 | etcdserver: update applied index after applying a snapshot |
| #22515 | A | proved | 1 | 32 | 27 | 71 | 21 | 16503 | mvcc: keep HashKV stable while a compaction deletes every key |
| #22518 | A | proved | 1 | 62 | 21 | 726 | 38 | 99500 | server/storage: fsync snap directory after adopting snapshot db |
| #22527 | A | proved | 1 | 33 | 26 | 231 | 5 | 34572 | etcdserver: wait for apply before retrying a rejected publish |
| #22529 | A | proved | 1 | 53 | 38 | 272 | 56 | 79069 | etcdserver: advance appliedIndex and term when applying a leader snaps |
| #22550 | A | proved | 1 | 127 | 87 | 1048 | 482 | 225356 | Fix keys_only not including lease in response |
| #22562 | A | proved | 1 | 48 | 37 | 8 | 49 | 13780 | mvcc: fuzz compaction hashes and handle empty keep sets |
| #22615 | A | proved | 1 | 33 | 24 | 213 | 56 | 45705 | etcdserver: fix range limit with non-key sort target and sort order NO |
| #22616 | A | proved | 1 | 26 | 19 | 199 | 58 | 38472 | etcdserver: read the whole range before sorting with SortOrder NONE |
| #22658 | A | proved | 1 | 51 | 39 | 12 | 0 | 15144 | client/v3: fix nil panic in SetEndpoints on NewCtxClient |
| #22666 | A | proved | 1 | 56 | 40 | 61 | 37 | 29201 | server/auth: drop tokens when the auth store is recovered |
| #22675 | A | proved | 1 | 82 | 61 | 2080 | 729 | 212407 | server: add server-side health self-check with gRPC health reporting |
| #22698 | A | proved | 1 | 42 | 31 | 386 | 190 | 67949 | mvcc: eliminate allocations in watcher event filtering hot path |
| #22730 | A | proved | 1 | 58 | 43 | 428 | 63 | 86998 | etcdserver: skip expiry revokes proposed by a deposed leader |
| #22731 | A | proved | 2 | 30 | 25 | 10 | 4 | 19654 | fix: client/v3: data race on c.endpoints between dial() and SetEndpoin |
| #22751 | A | proved | 2 | 33 | 15 | 58 | 23 | 32484 | rafthttp: return error on malformed msgappv2 protobuf |
| #22797 | A | proved | 2 | 51 | 14 | 29 | 22 | 40227 | server: use registration revision for watch Created header |
| #22850 | A | proved | 1 | 29 | 25 | 243 | 113 | 21254 | etcdserver: confirm leadership with the cluster before revoking expire |
| #22861 | A | proved | 1 | 98 | 40 | 1119 | 1062 | 165550 | lease: return an error when persisted leases cannot be recovered |
| #22866 | A | proved | 1 | 41 | 33 | 105 | 7 | 34993 | mvcc: restore-robustness fix for out-of-order revisions |
| #22882 | A | proved | 1 | 97 | 52 | 577 | 86 | 112830 | backend: preserve ordering in limited ranges |
| #22886 | A | proved | 1 | 65 | 43 | 21 | 14 | 19677 | mvcc: copy keys returned from fast ranges |
| #22888 | A | proved | 1 | 76 | 40 | 519 | 150 | 140250 | mvcc: copy caller keys retained by storage |
| #22890 | A | proved | 1 | 37 | 33 | 10 | 2 | 13757 | mvcc: copy caller values retained by watch events |
| #22931 | A | proved | 1 | 28 | 21 | 209 | 136 | 25389 | mvcc: avoid reading a future revision in put |
| #22938 | A | proved | 1 | 37 | 31 | 67 | 16 | 33026 | mvcc: allocate the KeyValues of a range in one batch |
| #22941 | A | proved | 1 | 35 | 24 | 232 | 172 | 46930 | etcdserver: reject unknown AlarmAction with InvalidArgument |
| #22948 | A | proved | 1 | 35 | 33 | 6 | 0 | 10891 | pkg/traceutil: re-enable steps when StepWithFunction panics |
| #22967 | A | proved | 1 | 36 | 33 | 3 | 0 | 14580 | pkg/schedule: make Stop idempotent |
| #22972 | A | proved | 1 | 29 | 26 | 6 | 1 | 16389 | pkg/traceutil: clamp negative InsertStep index to zero |
| #22986 | A | proved | 1 | 36 | 33 | 6 | 3 | 15490 | mvcc: hold store mutex across compaction job scheduling |
| #21569 | A | no-proof-change | 1 | 51 | 30 | 17 | 15 | 21094 | fix: Fix snapshot transfer error propagation |
| #21987 | A | no-proof-change | 1 | 7 | 5 | 0 | 0 | 7617 | server/storage/backend: dedupe intra-batch duplicate keys in writeback |
| #22190 | A | no-proof-change | 1 | 10 | 7 | 0 | 0 | 15325 | etcdserver: don't read storage version from a closed backend |
| #22213 | A | no-proof-change | 1 | 12 | 10 | 0 | 0 | 13097 | [release-3.7] etcdctl: fix lease ID parsing in txn comparison |
| #22377 | A | no-proof-change | 1 | 12 | 10 | 0 | 0 | 9413 | mvcc: keep the live value of a key re-created in the compacted revisio |
| #22618 | A | no-proof-change | 1 | 10 | 8 | 0 | 0 | 8862 | cache: make the cache ready again after a watch retry |
| #22619 | A | no-proof-change | 1 | 11 | 8 | 0 | 0 | 9300 | cache: initialize the demux before registering the store watcher |
| #22970 | A | no-proof-change | 1 | 35 | 32 | 0 | 0 | 10634 | pkg/adt: guard nil intervals in tree queries |
| #20731 | A | proved-new-axioms | 1 | 73 | 51 | 251 | 30 | 45123 | clientv3: implement exponential backoff mechanism |
| #21401 | A | proved-new-axioms | 4 | 501 | 241 | 8692 | 2627 | 1373707 | Experimenting with making debug log level useful for debugging lineari |
| #21600 | A | proved-new-axioms | 1 | 80 | 49 | 190 | 105 | 65691 | cache: Add support for WithPrevKV() for watch |
| #21714 | A | proved-new-axioms | 1 | 61 | 40 | 148 | 54 | 77680 | client/v3: improve error messages to include endpoint information |
| #22328 | A | proved-new-axioms | 1 | 91 | 65 | 2414 | 1575 | 167444 | client v3: implement leader-aware balancer (via gRPC) |
| #22493 | A | proved-new-axioms | 2 | 54 | 26 | 384 | 60 | 154621 | perf(auth): use process-local root identity for internal requests |
| #22525 | A | proved-new-axioms | 1 | 76 | 40 | 520 | 83 | 102072 | etcdserver: finish publishV3 when a leader snapshot already carries it |
| #22774 | A | proved-new-axioms | 2 | 193 | 124 | 3215 | 925 | 475539 | traceutil: bridge Trace with OpenTelemetry spans |
| #22223 | A | axiom-invalidated | 2 | 156 | 73 | 2244 | 1318 | 410612 | Raft async storage writes |
| #22822 | A | axiom-invalidated | 1 | 9 | 3 | 0 | 0 | 35539 | Rework on Raft async storage writes |
| #22927 | A | axiom-invalidated | 2 | 34 | 15 | 106 | 29 | 45491 | server: check the storage quota against the current backend |
| #18184 | A | pr-bug | 1 | 5 | 0 | 0 | 0 | 21799 | Experiments with replacing index implementation of `btree with key ->  |
| #21397 | A | pr-bug | 1 | 12 | 4 | 0 | 0 | 22678 | optimize scheduleCompaction |
| #22205 | A | pr-bug | 1 | 2 | 0 | 0 | 0 | 7699 | fix(membership): prevent panic in IsLocalMemberLearner during concurre |
| #20915 | A | stuck | 1 | 48 | 17 | 793 | 48 | 105781 | add support for building images using a ci pipeline |
| #22261 | A | stuck | 1 | 78 | 28 | 826 | 47 | 122919 | fix sending v prefixed semver version to older etcd peer versions that |
| #18472 | B | proved | 1 | 53 | 47 | 83 | 47 | 36860 | etcdserver: add auto compaction interval option |
| #19775 | B | proved | 1 | 53 | 47 | 129 | 95 | 25818 | Add bearer support for authorization headers |
| #21126 | B | proved | 1 | 43 | 37 | 66 | 32 | 30946 | lease: Client should stop sending keepAlive requests after recv channe |
| #21330 | B | proved | 1 | 67 | 56 | 118 | 5 | 52727 | client/v3: validate key is non-empty before sending KV requests |
| #21595 | B | proved | 1 | 44 | 32 | 140 | 146 | 47694 | etcdserver: propagate get() errors through doSerialize |
| #21607 | B | proved | 1 | 47 | 37 | 1454 | 1219 | 53531 | client/pkg/transport: add dynamic trust root reloading for TLSInfo |
| #21612 | B | proved | 1 | 44 | 37 | 3 | 3 | 13720 | Add --keys-only option for mvcc range |
| #21684 | B | proved | 1 | 38 | 33 | 135 | 88 | 25675 | v3rpc: return Unavailable instead of Unknown for ErrNotPrimary |
| #21845 | B | proved | 1 | 60 | 42 | 667 | 318 | 138382 | auth: match (key, range_end) pair when updating role permission |
| #22095 | B | proved | 1 | 53 | 46 | 64 | 31 | 37223 | server: add workload-adaptive auto-periodic compaction mode |
| #22099 | B | proved | 1 | 35 | 32 | 16 | 3 | 16412 | fix(rafthttp): properly cancel context and close response body in snap |
| #22188 | B | proved | 1 | 39 | 33 | 35 | 30 | 26853 | membership: don't panic in IsLocalMemberLearner when local member is a |
| #22253 | B | proved | 1 | 45 | 38 | 62 | 31 | 24821 | client/v3: remove keepAlive entries without subscribers in closeRequir |
| #22269 | B | proved | 1 | 36 | 32 | 13 | 0 | 14261 | mvcc: Deflake `TestWatchVictims` with `synctime` |
| #22291 | B | proved | 1 | 39 | 34 | 64 | 32 | 25980 | client/v3: remove orphaned keepAlive entry on closeRequireLeader (fixe |
| #22338 | B | proved | 1 | 44 | 31 | 165 | 40 | 59677 | auth: add etcd_debugging_auth_simple_tokens metric |
| #22441 | B | proved | 1 | 32 | 28 | 11 | 4 | 21644 | rafthttp: return 400 when MsgSnap lacks Snapshot |
| #22566 | B | proved | 1 | 35 | 29 | 22 | 13 | 25683 | transport: support programmatic TLS configuration for embedded etcd |
| #22806 | B | proved | 1 | 49 | 35 | 37 | 28 | 24647 | auth: avoid panic when the auth revision record is corrupted |
| #22807 | B | proved | 1 | 70 | 57 | 1436 | 1214 | 60198 | client/pkg/transport,server/embed: add poll-based file-backed trusted- |
| #22865 | B | proved | 1 | 39 | 29 | 90 | 26 | 44990 | etcdserver: return an uncertain-outcome error for MemberPromote after  |
| #22867 | B | proved | 1 | 33 | 28 | 43 | 24 | 27049 | [release-3.6] server/etcdserver/txn: treat a zero-length range_end as  |
| #22869 | B | proved | 1 | 52 | 36 | 278 | 113 | 88906 | etcdserver: handle ambiguous MemberPromote outcomes |
| #22884 | B | proved | 1 | 44 | 34 | 116 | 75 | 60975 | backend: invalidate cached read buffers on reset |
| #22894 | B | proved | 1 | 10 | 7 | 24 | 24 | 12527 | auth: preserve uint64 JWT revisions |
| #22896 | B | proved | 1 | 54 | 43 | 251 | 32 | 46204 | lease: serialize renewals with scheduled checkpoints |
| #22900 | B | proved | 1 | 45 | 35 | 148 | 87 | 64205 | backend: increment txReadBuffer bufVersion on reset |
| #22956 | B | proved | 1 | 30 | 26 | 24 | 24 | 12303 | auth: preserve JWT revision precision |
| #22959 | B | proved | 1 | 58 | 40 | 273 | 546 | 97657 | client/v3: build the watch stream context with context.WithoutCancel |
| #22980 | B | proved | 1 | 36 | 31 | 28 | 2 | 15292 | api/v3rpc/rpctypes: map missing gRPC errors in errStringToError |
| #21285 | B | no-proof-change | 1 | 32 | 28 | 0 | 0 | 14005 | snap: write snapshots atomically and cleanup broken snapshots |
| #21639 | B | no-proof-change | 1 | 38 | 34 | 0 | 0 | 15937 | fix: resolve transaction data inconsistency on followers |
| #21676 | B | no-proof-change | 1 | 30 | 28 | 0 | 0 | 10134 | cache: add k8s-aligned ringbuffer helpers |
| #21809 | B | no-proof-change | 1 | 14 | 13 | 0 | 0 | 8874 | Set default Client.callOpts in NewCtxClient |
| #21867 | B | no-proof-change | 1 | 36 | 34 | 0 | 0 | 11738 | etcdserver: remove stale members from backend during force-new-cluster |
| #21909 | B | no-proof-change | 1 | 38 | 35 | 0 | 0 | 12295 | auth: skip strict revision validation for verify-only JWT providers |
| #21974 | B | no-proof-change | 1 | 6 | 4 | 0 | 0 | 7274 | fix: remove extra spaces in comments |
| #22075 | B | no-proof-change | 1 | 6 | 4 | 0 | 0 | 8245 | etcdserver: fix typos in code comments |
| #22076 | B | no-proof-change | 1 | 6 | 5 | 0 | 0 | 8178 | etcdserver: fix grammatical errors in code comments |
| #22087 | B | no-proof-change | 1 | 10 | 8 | 0 | 0 | 7341 | client/v3: fix ctx/channel misalignment in closeRequireLeader |
| #22191 | B | no-proof-change | 1 | 23 | 21 | 0 | 0 | 12260 | clientv3: remove canceled watch substream before broadcast |
| #22243 | B | no-proof-change | 1 | 27 | 24 | 0 | 0 | 10982 | server: bound hashKVHandler request body size |
| #22252 | B | no-proof-change | 1 | 37 | 35 | 0 | 0 | 10151 | pkg/adt: fix int64 overflow in Int64Comparable.Compare |
| #22358 | B | no-proof-change | 1 | 27 | 25 | 0 | 0 | 8262 | pkg/adt: fix Int64Comparable Compare overflow and NewInt64Point endpoi |
| #22575 | B | no-proof-change | 1 | 8 | 5 | 0 | 0 | 12142 | server: fix nil pointer dereference in downgrade RPCs (#22574) |
| #22589 | B | no-proof-change | 1 | 10 | 6 | 0 | 0 | 13771 | etcdserver: reject downgrade requests when the cluster version is unse |
| #22639 | B | no-proof-change | 1 | 16 | 14 | 8 | 5 | 11912 | client/pkg/transport: apply timeouts through DialContext |
| #22650 | B | no-proof-change | 1 | 30 | 27 | 0 | 0 | 11064 | server: propagate raftRequest error from lease Checkpointer |
| #22704 | B | no-proof-change | 1 | 28 | 24 | 0 | 0 | 12692 | feat: add --listen-curve-preferences to configure tls curves |
| #22757 | B | no-proof-change | 1 | 31 | 29 | 0 | 0 | 11182 | rafthttp: skip remote instead of panicking on malformed X-PeerURLs hea |
| #22772 | B | no-proof-change | 1 | 22 | 18 | 0 | 0 | 10028 | etcdserver: check strict reconfig against the applied membership |
| #22878 | B | no-proof-change | 1 | 8 | 5 | 0 | 0 | 9252 | client/transport: accept PEM-encoded CRL files |
| #22949 | B | no-proof-change | 1 | 10 | 6 | 0 | 0 | 9017 | client/pkg/transport: return nil conn when rwTimeoutDialer fails |
| #22950 | B | no-proof-change | 1 | 7 | 5 | 0 | 0 | 9985 | client/pkg/transport: close accepted conn on keepalive setup failure |
| #22951 | B | no-proof-change | 1 | 34 | 13 | 24 | 24 | 13424 | auth: preserve revision precision in JWT tokens |
| #22964 | B | no-proof-change | 1 | 13 | 11 | 0 | 0 | 11448 | pkg/featuregate: retain logger and name in DeepCopy |
| #22965 | B | no-proof-change | 1 | 12 | 11 | 0 | 0 | 9634 | client/pkg/transport: include bare hosts in self-signed cert SAN |
| #22966 | B | no-proof-change | 2 | 13 | 10 | 0 | 0 | 13756 | client/pkg/transport: unblock LimitListener.Accept on Close |
| #22968 | B | no-proof-change | 1 | 47 | 42 | 0 | 0 | 10086 | client/pkg/verify: preserve unset env state in restore funcs |
| #22969 | B | no-proof-change | 1 | 6 | 4 | 0 | 0 | 9469 | client/v3: let WithValueBytes set the VALUE target |
| #22979 | B | no-proof-change | 1 | 7 | 4 | 0 | 0 | 9038 | server/auth: avoid panic in AuthInfoFromTLS on non-TLS peer |
| #22981 | B | no-proof-change | 1 | 8 | 6 | 0 | 0 | 11329 | api/etcdserverpb: redact simple token in raft log string |
| #19935 | B | proved-new-axioms | 1 | 66 | 49 | 620 | 27 | 78415 | client: Better error handling in Watcher.Close() |
| #21065 | B | proved-new-axioms | 2 | 126 | 43 | 1913 | 789 | 344993 | watch: Fix the deadlock between in-process client-server due to cancel |
| #21804 | B | proved-new-axioms | 1 | 98 | 77 | 1131 | 881 | 60937 | PR Draft: membership: fix SHA-1 panic under GODEBUG=fips140=only |
| #22304 | B | proved-new-axioms | 1 | 94 | 56 | 2626 | 1129 | 245377 | storage/mvcc: bound the syncWatchers scan to watchBatchMaxRevs |
| #22953 | B | proved-new-axioms | 1 | 128 | 31 | 2132 | 654 | 246198 | rafthttp: verify snapshot payloads with a SHA-256 trailer |
| #22982 | B | proved-new-axioms | 1 | 54 | 38 | 244 | 548 | 83701 | client/v3: use WithoutCancel for watch stream context |
| #22925 | B | axiom-invalidated | 1 | 24 | 5 | 0 | 0 | 38137 | etcdserver: persist initial Raft state atomically in bootstrap WAL |
| #22265 | B | pr-bug | 1 | 8 | 2 | 0 | 0 | 14688 | mvcc: bound syncWatchers scan to deliverable revisions |
| #22594 | B | pr-bug | 1 | 12 | 3 | 0 | 0 | 22073 | server: bound syncWatchers backend scan by entry count |
| #22478 | B | not-applicable | 1 | 2 | 0 | 0 | 0 | 7600 | fix(etcdserver): handle error from backend close in Bootstrap |

## Notes on the outcomes

- **Bugs in the PR (Go tests on the fork branch):** #21397 (compaction goroutine never stopped: race with `Restore`, nil dereference after close), #18184 (draft: per-revision btree index), #22265 (`syncWatchers` drops events), #22205 (head replaces `membership/cluster.go` with a placeholder line), #22478 (does not compile: unexported field), counted `not-applicable`.
- **Existing axiom no longer true:** #22927 (`storage.NewBackendQuota`; a restated axiom makes the build green, needs review), #22822 and #22223 (`RaftAsyncStorageWrites` defaults to on, so `bootstrap.wp_proof_dist`'s synchronous-raft post is false; #22223 also panics on a nil gate), and #22925 (persists the initial raft state in the bootstrap WAL: `bootstrap.wp_proof_dist` no longer type-checks against the new translation).
- **New or strengthened axioms:** all outside etcd except #22493, which strengthens `auth.NewAuthStore.wp_proof` (etcd's own code: needs a reviewer, or the off-mode `NewAuthStore` proved). Several strengthen an existing third-party axiom under the same name (#21714 `grpc.NewClient`, #21065 `grpc.ClientConn.NewStream`, #22774 `grpc.Server.Serve`); the collection check alone does not see those.
- **Stuck:** #20915 and #22261 (peer version header): re-proved and building, but the theorem then reaches two `sorry`s inside Perennial.
- **Attempts:** the first run's agents ended their turn to wait on a background build, which made the harness collect their result and kill the build (8 PRs); a follow-up agent per PR finished them from the branch state. Four PRs judged too big were given up to about 12 more hours: #22774, #21065, #22223 finished in 0.6–2.4 h; #21401 took three follow-ups (2.4, 3.3, 2.2 h; total 8.4 h with the first, 141+52 VM runs, +8,692/−2,627 Lean lines), its last obstacle, estimated by the agent at 3 to 5 days, took 1.7 h.

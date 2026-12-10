---
upstream: none
checked: 2026-12-10
links: [etcd-restart-from-index0-boot-data.md]
blocks-proof: no
---

# etcdserver: a restart from a crash image inside the boot window (0 < i < bootLen)

The question (#84 7579347796, F12's (A), step 1): a new cluster's member boots with one conf entry
per initial member, all committed in the bootstrap Ready. Its apply thread applies them one by one,
each `AddMember` in its own apply. The backend's batch timer can commit between two of them. A crash
after that commit and after the first `Save` leaves a synced WAL (the whole boot batch, commit
`bootLen`) beside a backend at consistent index `i`, `0 < i < bootLen`, whose `members` bucket holds
only the first `i` boot members. Does the restart recover, and how?

**Why not an issue:** it recovers, completing the boot batch. Checked at the fork
`upamanyus/etcd@94728676f` (go1.27.1, raft v3.7.0) with a passing test.

**What Go does** (the facts the proof's (A) relies on):
- `Finalize` → `cl.SetBackend` → `cl.Recover` → `UnsafeLoad` (`server/etcdserver/bootstrap.go:565-567`,
  `api/membership/cluster.go:262-266`): the in-memory members are the bucket's, the boot prefix.
- `NewServer` adds a transport peer per `cl.Members()` but itself (`server/etcdserver/server.go:434-437`):
  the prefix's peers only.
- raft restarts with the WAL's HardState (commit `bootLen`) and re-delivers the boot entries. The apply
  skips the backend for entries at or below consistent index `i` and applies the others
  (`server.go:1946-1952`): `applyConfChange` validates against the bucket (the member is absent), then
  `AddMember` (bucket and memory) and `transport.AddPeer` of a new peer (`server.go:2045-2089`).

`TestRestartFromInteriorBootData` (`etcd-restart-from-interior-boot-data/`, in `server/etcdserver/`, with
the helpers of `bootstrap_unsaved_applied_test.go` and `bootstrap_boot_index0_restart_test.go`):
- a three-member new cluster, the local member chosen to be the first boot entry (smallest id); batch
  timer and limit held off;
- the first `Save` is let through (synced), then the raft loop is held; the consistent indexer is wrapped
  so that, just before entry 2's apply, the backend commits (the batch timer firing there) and the apply
  thread is held; the data directory is copied (the crash image);
- the image: WAL not `Unsaved`, db at consistent index 1, `members` holding one member;
- the restart: HardState commit 3, last index 3; `Members()` right after `NewServer` (after `Recover`) is
  the prefix (the local member); the transport has no peer for the two others; after `Start`, entries 2
  and 3 are replayed: `Members()` is the full boot set, `AddPeer` ran once for each missing member, the
  transport has both peers, and the db's `members` bucket holds 3 members at consistent index 3.

```
$ go test ./etcdserver -run TestRestartFromInteriorBootData -count=1 -v
    boot members (entry order): [6361f1626ca3f1ef bb2404ef3cc47927 fe3c595fd2d149a0], local 6361f1626ca3f1ef
    crash image db: buckets: alarm(0) auth(1) authRoles(0) authUsers(0) cluster(0) key(0) lease(0) members(1) members_removed(0) meta(4) meta keys: [confState consistentIndexRaftTerm consistent_index term]
    crash image db: consistent index 1, term 1
    restart: WAL HardState term:1  vote:0  commit:3, last index 3
    members after Recover: [6361f1626ca3f1ef]
    members after replay: [6361f1626ca3f1ef bb2404ef3cc47927 fe3c595fd2d149a0]; AddPeer calls: [bb2404ef3cc47927 fe3c595fd2d149a0]
    restarted db: buckets: ... members(3) ... consistent index 3
--- PASS: TestRestartFromInteriorBootData (0.19s)
```

It passes five runs in a row (`-count=5`) with the two sibling tests.

## The local member last in the boot entries (2026-12-10)

(Tests `etcd-restart-from-interior-boot-data/bootstrap_boot_locallast_restart_test.go` (package `etcdserver`)
and `bootstrap_boot_locallast_served_test.go` (package `etcdserver_test`), beside the interior test.)

The question (coordinator-E, #84 7584761922, F-1): with the local member the LAST boot entry, an image
at `i = 1` leaves the local member out of the recovered members bucket. Between `Start` and the replay of
its `AddMember`, the server runs without itself in `Members()`. Does anything panic or misbehave there?

**Why not an issue (at the fork):** nothing panics and every answer is correct. Checked at
`upamanyus/etcd@94728676f` (go1.27.1), `-count=5`, with the two sibling tests.

`RunLocalLastRestart` builds the image as `TestRestartFromInteriorBootData` does, with the cluster token
chosen so that `node0` has the largest id: boot entries `[ids[0], ids[1], local]`, consistent index 1,
`members` = `{ids[0]}`. At restart: `NewServer`, then the apply thread held just before entry 2's apply,
then `Start`, then 500 ms for Start's goroutines, then the window's requests, then the release.

- `NewServer`: `Members()` = `{ids[0]}`, local absent; a transport peer for `ids[0]` only; nothing reads
  the local member.
- `Start`: `publishV3` retries (`failed to publish local member`; its proposal is applied after the boot
  entries anyway); `adjustTicks` sees one member and fast-forwards the election ticks (harmless: the local
  member is not a voter in raft's config yet). No leader: the other two members are not running.
- In the window: `IsLearner()` false (`c00a2dc06`, below); gRPC `Status` answers (`IsLearner: false`,
  `etcdserver: no leader` in `Errors`); the interceptors skip the learner check (`IsMemberExist(local)`
  false); serializable `Get` answers at revision 1; serializable `MemberList` returns `[ids[0]]`, the
  applied prefix (a past applied state, as any serializable read may return); linearizable reads time out
  (no leader); `/readyz` 503 (`linearizable_read` failed, `non_learner ok`), `/livez` 200,
  `/health?serializable=true` 200.
- After the release: `Members()` = all three, `IsLearner()` false, `members(3)` at consistent index 3.

```
$ go test ./etcdserver -run 'TestRestartFromInteriorBootDataLocalLast|TestRestartLocalLastWindow' -count=1 -v
    boot members (entry order): [50c26bb873c44534 94d3dc45bd47415c f833ca1c72a31f89], local f833ca1c72a31f89 (last)
    members after NewServer (Recover): [50c26bb873c44534]; local f833ca1c72a31f89 present: false
    window: applied index 1, members [50c26bb873c44534], local present false
    window: IsLearner() = false
    window: serializable MemberList: header member f833ca1c72a31f89, members [50c26bb873c44534]
    window: GET /readyz?verbose: 503 "[-]linearizable_read failed: etcdserver: request timed out\n[+]non_learner ok\n[+]data_corruption ok\n[+]serializable_read ok\n\n"
    members after replay: [50c26bb873c44534 94d3dc45bd47415c f833ca1c72a31f89]
--- PASS: TestRestartFromInteriorBootDataLocalLast (1.23s)
--- PASS: TestRestartLocalLastWindowStatus (0.71s)
--- PASS: TestRestartLocalLastWindowKV (1.19s)
--- PASS: TestRestartLocalLastWindowHealth (5.91s)
```

**Upstream differs.** At etcd-io/etcd@f061acd09 (the fork's merge-base; `main` is unchanged here),
`IsLocalMemberLearner` panics when the local member is absent. In the window, `/readyz` on the metrics
listener, which `embed` serves right after `Start` without waiting for readiness, hits that panic.
`net/http` recovers it, and the probe gets EOF: see `issues/etcd-readyz-restart-local-member-absent.md`.
A gRPC `Status` in the window kills the process, but etcd's own client listeners wait for `ReadyNotify`,
which comes after the replay, so etcd does not reach it. The fork's `c00a2dc06` (2026-10-26, for
`issues/etcd-unary-interceptor-learner-removed.md`, upstream #22188) removes the panic. The fork run above
depends on it.

## Proof (this section)

No change: the window's `Members()` is the applied prefix, as (A) models (`restModelAt … (min i
bootLen)`); `EtcdServer.IsLearner`'s spec needs no `localKept` premise since `c00a2dc06`.

## Proof

No. It is the Go fact behind F12's (A) (coordinator-E, #84 7579347796): a restart from an image at
`i < bootLen` starts from the boot prefix's members (`restModelAt … (min i bootLen)`), and the apply of the
remaining boot entries adds each missing member and peer (`applyConfChange.spec`'s new branch, over the
proved `Transport.AddPeer.spec`).

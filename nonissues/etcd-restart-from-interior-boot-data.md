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

## Peer requests in the window (2026-12-10)
(Test `bootstrap_boot_locallast_peer_test.go` (package `etcdserver_test`, on
`RunLocalLastRestart`), beside the other window tests. For #84's axiom row R9,
`etcd_dist.NewPeerHandler_dist.wp_proof`, which until now rested on code reading only.)

The question (coordinator-E, #84 7586921824): in the same window (the local member last in the boot
entries, image at consistent index 1, restart held before entry 2's apply, `Members()` = `{ids[0]}`,
local absent), the member's peer listener is already serving: `embed.servePeers` installs
`etcdhttp.NewPeerHandler(lg, s)` right after `Start`, before readiness. Does any request a remote peer
can send panic or misbehave there?

**Why not an issue:** no peer request panics because of the window, and every answer is one the same
handler gives whenever its member has no leader and its apply lags the commit index. The test serves
`etcdhttp.NewPeerHandler(s.Logger(), s)` over `httptest` (an `ErrorLog` that collects `net/http`'s
recovered panics, which `embed` discards), sends each request with rafthttp's peer headers
(`X-Server-From`, `X-Server-Version`, `X-Min-Cluster-Version`, `X-Etcd-Cluster-ID`, `X-PeerURLs`,
`X-Raft-To`), then releases the apply. Same results 5 of 5 at the fork (`upamanyus/etcd@94728676f`) and
5 of 5 at upstream (etcd-io/etcd@f061acd09), go1.27.1; no zap ERROR/PANIC line in either run. The
results:

- `GET /members`: 200, `[ids[0]]`, the applied prefix (as the serializable `MemberList`). A peer that
  reads it (`getClusterFromRemotePeers`, at the peer's own bootstrap or join) sees a past applied
  membership, as it would from any member whose apply lags.
- `GET /version`: 200, cluster version `not_decided`. `GET /members/hashkv` (`{"revision":0}`): 200, the
  hash at revision 1. `GET /raft/probing`: 200.
- `GET /downgrade/enabled`: 500 `failed linearized read` after `ReqTimeout` (5.2 s): no leader.
- `POST /members/promote/<id>` for `ids[0]`, for `ids[1]` (a boot member not applied yet), for the local
  id and for an unknown id: 500 after 1 s, `waitAppliedIndex`'s `ErrTimeoutWaitAppliedIndex` (the apply
  is held), before any membership lookup; no 404 for the unknown id because that check comes later.
- `POST /leases` (`LeaseKeepAliveRequest{ID: 1}`) and `/leases/internal` (`LeaseInternalRequest` with a
  `LeaseTimeToLiveRequest{ID: 1}`): 408 after 1 s (`ApplyWaitCommit`: applied < committed).
- `GET /raft/stream/{message,msgapp}/<ids[0]>`: 200, the stream attached (`ids[0]` has a transport peer
  from `NewServer`); closed by `HardStop`. `GET /raft/stream/message/<ids[1]>` and `/<0x1234>`: 404 `error
  sender not found` (no transport peer yet; with `X-PeerURLs` the handler adds a remote), the answer for
  any member the local member has not applied yet. After the release the replay adds `ids[1]`'s peer as
  usual (`starting remote peer 94d3dc45bd47415c`).
- `POST /raft` (pipeline): `MsgHeartbeat` at term 2 from `ids[0]`, from `ids[1]` (not yet a member) and
  from `0x1234` (never a member), `MsgPreVote`/`MsgVote` from `ids[1]`: 204 each. Raft steps them
  (`became follower at term 2`, leader `ids[0]`, then `ids[1]`, then `0x1234` at term 3; the votes ignored,
  `lease is not expired`); raft accepts messages from any id, members or not, at any time. Raft's
  configuration in the window is `voters=(ids[0])` (the replay configuration), so nothing it does is
  wrong for the window. `EtcdServer.Term()`/`Leader()` show the change only after the release (the raft
  loop is waiting on the held apply).
- `POST /raft/snapshot` with a non-snapshot message: 400 `wrong raft message type`.
- After the release: `Members()` = all three, consistent index 3, `members(3)`, as without the requests.

**The one panic is not the window's.** A pipeline message addressed to another member (`To` = `ids[0]`)
gets `500 error processing raft message`, then the handler panics (`cannot process message to mismatch
member`, `rafthttp.(*pipelineHandler).ServeHTTP` http.go:162) and `net/http` recovers it. That is
`issues/etcd-rafthttp-pipeline-process-error-panic.md` (`HTTPError.WriteTo` returns an error, so it does not
implement rafthttp's `writerToResponse`, and every error from `EtcdServer.Process` takes the deliberate
`panic(err)` branch), at any time, window or not; the test sends it to confirm the handler's behavior in
the window is the same and expects exactly that panic.

```
$ go test ./etcdserver -run '^TestRestartLocalLastWindowPeer$' -count=5 -v
    window: applied index 1, members [50c26bb873c44534], local present false
    window: PEER members (GET /members): 200 "[{\"id\":5819332108476499252,...\"name\":\"node2\"}]\n"
    window: PEER promote unknown (POST /members/promote/4660): 500 "{\"message\":\"Internal Server Error\"}" (1.001s)
    window: PEER leases keepalive (POST /leases): 408 "waiting for node to catch up its applied index has timed out\n" (1.001s)
    window: PEER stream message from ids[1] (boot, not applied) (GET /raft/stream/message/94d3dc45bd47415c): 404 "error sender not found\n"
    window: PEER raft MsgHeartbeat from ids[1] (boot, not applied) (POST /raft): 204 ""
    window: PEER raft MsgHeartbeat to wrong id (POST /raft): 500 "error processing raft message\n"
    window: PEER raft MsgHeartbeat to wrong id: PANIC recovered by net/http: http: panic serving ...: cannot process message to mismatch member
    members after replay: [50c26bb873c44534 94d3dc45bd47415c f833ca1c72a31f89]
--- PASS: TestRestartLocalLastWindowPeer (12.40s)   (5 of 5; upstream f061acd09: the same, 5 of 5)
```

## Proof (this section)

No change for the window: no peer handler reads the local member's own membership entry (none calls
`IsLearner`/`IsLocalMemberLearner`, unlike `/readyz` upstream), and every other answer is the one the
handler gives with no leader and a lagging apply. R9's axiom must already allow the pipeline handler's
panic on a rejected message (or carry the premise that `Process` never errors), which is the existing
issue above, not this window.

## Proof (this section)

No change: the window's `Members()` is the applied prefix, as (A) models (`restModelAt … (min i
bootLen)`); `EtcdServer.IsLearner`'s spec needs no `localKept` premise since `c00a2dc06`.

## Proof

No. It is the Go fact behind F12's (A) (coordinator-E, #84 7579347796): a restart from an image at
`i < bootLen` starts from the boot prefix's members (`restModelAt … (min i bootLen)`), and the apply of the
remaining boot entries adds each missing member and peer (`applyConfChange.spec`'s new branch, over the
proved `Transport.AddPeer.spec`).

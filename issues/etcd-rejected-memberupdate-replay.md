---
upstream: none
checked: 2026-12-28
links:
  - etcd-io/etcd#21694 issue closed: a different MemberUpdate bug that changed the learner flag
blocks-proof: no
---
# etcdserver: MemberList reports a rejected peer URL after restart

A cluster rejects an update to a learner's peer URL because the voter already
uses that URL. After a clean restart, a linearizable `MemberList` reports the
voter's URL for **both** members. The learner never started and no other
membership change ran.

**Expected:** An update rejected with `ErrPeerURLExist` should leave the
learner's original peer URL in place across a restart.

**Impact:** An operator can get an incorrect peer list after a rejected
configuration change. The restarted server also passes the rejected URLs
to its peer transport for a remote member. The test needs the rejected
entry to be replayed from the WAL after the last Raft snapshot, with the
backend already up to date. It demonstrates a wrong client response.
It does not establish a change of voter quorum or a loss of KV data.

**Reproduction:** Copy [replay_test.go](etcd-rejected-memberupdate-replay/replay_test.go)
to `tests/integration/memberupdatereplay/` at
etcd-io/etcd@ebc79446e22b1771bc940bc5833cb7f5ecf01383 (2026-12-28).
With go1.27.3 on linux/amd64, all three runs failed after restart.
The same assertion failed on the project pin `3330f4dc6f8b`.

```text
$ cd tests
$ go test ./integration/memberupdatereplay -count=3 -timeout=75s
--- FAIL: TestRejectedMemberUpdateAfterRestart (1.11s)
    Error:       Not equal:
                 expected: []string{"http://127.0.0.1:2342"}
                 actual  : []string{"unix://127.0.0.1:21002297829"}
    Messages:    after restart: learner should not have the rejected URLs [unix://127.0.0.1:21002297829]
```

**Cause:** On first apply, [validation rejects a URL belonging to another member](https://github.com/etcd-io/etcd/blob/ebc79446e22b1771bc940bc5833cb7f5ecf01383/server/etcdserver/api/membership/cluster.go#L362-L383).
[The error path](https://github.com/etcd-io/etcd/blob/ebc79446e22b1771bc940bc5833cb7f5ecf01383/server/etcdserver/server.go#L2009-L2024)
zeros the decoded change's ID for Raft and advances the consistent index,
leaving the original entry in the WAL. On restart, [replay at or below
that index](https://github.com/etcd-io/etcd/blob/ebc79446e22b1771bc940bc5833cb7f5ecf01383/server/etcdserver/server.go#L1900-L1929)
[skips validation](https://github.com/etcd-io/etcd/blob/ebc79446e22b1771bc940bc5833cb7f5ecf01383/server/etcdserver/api/membership/cluster.go#L306-L310)
but [still applies the URLs](https://github.com/etcd-io/etcd/blob/ebc79446e22b1771bc940bc5833cb7f5ecf01383/server/etcdserver/server.go#L2064-L2080).
[UpdateRaftAttributes](https://github.com/etcd-io/etcd/blob/ebc79446e22b1771bc940bc5833cb7f5ecf01383/server/etcdserver/api/membership/cluster.go#L535-L560)
changes the in-memory member before checking whether to save it.

## Proof

No. The existing theorem excludes this update. The proposed membership
worker switches between two reserved spare addresses. A proof for that
worker must establish URL freshness from its proposals. A general replay
lemma equating in-memory and durable URLs for arbitrary committed updates
would be false.

## Fix

[The proposed patch](etcd-rejected-memberupdate-replay/fix.patch) skips
the update case for entries already covered by the backend. Recovery
already loaded the peer URLs. This also avoids sending stale URLs to
the transport. Applied locally at the upstream commit above, the regression
passed five runs and the existing `TestMemberUpdate` and
`TestMemberUpdateLearner` tests passed.

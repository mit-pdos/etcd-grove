---
upstream: none
checked: 2026-12-02
links: []
blocks-proof: no
---
# gryff: with `-rmwHandler sdp`, two concurrent compare-and-swaps from the same value can both succeed

A Gryff deployment that runs its read-modify-writes through the SDP handler (`server -t -rmwHandler
sdp`) is not linearizable. With 3 replicas, `CAS(k, 5, 1)` sent to replica 0 and `CAS(k, 5, 2)` sent to
replica 1 at the same time can both return 5, so both succeed. Only one of them can succeed in a
linearizable register. No replica fails and no message is lost.

**Expected:** read-modify-writes should be linearizable, as the
[README](https://github.com/matthelb/gryff/blob/faea8bf494c472d66f98c3701cd88b7c472c374f/README.md)
and the NSDI'20 paper promise ("linearizable replication"). That guarantee should hold for every RMW
handler the server's `-rmwHandler` flag accepts.

**Impact:** deployments started with `-rmwHandler sdp`. The default handler (`epaxos`) is not affected
by this schedule. Found at `faea8bf` (`master`, 2020-04-01, the NSDI'20 artifact). It fails in a few
seconds on loopback.

**Reproduction:** `TestSDPConcurrentCAS` in
[`issues/gryff-sdp-rmw-concurrent-cas-both-succeed/sdp_test.go`](gryff-sdp-rmw-concurrent-cas-both-succeed/sdp_test.go),
copied into `src/lintest` at matthelb/gryff@faea8bf, go1.26.0 linux/amd64 (GOPATH mode, as the
repository's `Makefile` builds). The test builds and starts `bin/master` and three `bin/server -t -exec
-dreply -proxy -rmwHandler sdp`, the flags `lintest.sh` and `test.sh` use. It connects two
`clients.NewGryffClient`s, the first pinned to replica 0 and the second to replica 1. In each round
on a fresh key, the first client writes 5 and the second reads it back. Then the two clients send
`CAS(k,5,1)` and `CAS(k,5,2)` at the same time. The test fails when both return 5:

```
$ GO111MODULE=off GOPATH=$PWD/../.. go test -run TestSDPConcurrentCAS -count=1 -v .
=== RUN   TestSDPConcurrentCAS
    sdp_test.go:137: round 10, 3 replicas: CAS(k,5,1) via replica 0 and CAS(k,5,2) via replica 1 both saw 5 (both succeeded); reads then see 2 and 2
    sdp_test.go:147: not linearizable: with 3 replicas, CAS(k,5,1) and CAS(k,5,2) both succeeded (round 10)
--- FAIL: TestSDPConcurrentCAS (5.87s)
FAIL
```

Six runs failed, at rounds 2, 10, 19, 108, 116 and 189 of 1000.

The servers run with `GODEBUG=asyncpreemptoff=1`. `server.go` calls `signal.Notify(interrupt)` for
every signal and exits on the first one it receives. Since Go 1.14 the runtime sends itself SIGURG
for preemption, so without the setting a replica exits within seconds ("Caught signal 23").

**Cause:** the SDP handler runs one single-decree Paxos per key and reuses it for every RMW on that key
([`sdprmwhandler.go`](https://github.com/matthelb/gryff/blob/faea8bf494c472d66f98c3701cd88b7c472c374f/src/gryff/sdprmwhandler.go)).
A commit erases the acceptor's accepted proposal
([`:700-702`](https://github.com/matthelb/gryff/blob/faea8bf494c472d66f98c3701cd88b7c472c374f/src/gryff/sdprmwhandler.go#L700-L702)).
A preempted coordinator that is retrying re-proposes the highest accepted proposal it sees
([`:503-515`](https://github.com/matthelb/gryff/blob/faea8bf494c472d66f98c3701cd88b7c472c374f/src/gryff/sdprmwhandler.go#L503-L515)),
and that can be its own stale one. In a traced failure (servers run with `-debug`), the following
happened:

1. A's proposal at ballot 11456 was preempted by B's prepare at 11473.
2. A re-prepared at 11488, re-proposed its own proposal, and committed it.
3. B's proposal at 11473 was preempted in turn. B re-prepared at 11505 and got two promises. Replica
   1's still held B's 11473 proposal. Replica 2's showed no accepted proposal, because A's commit had
   erased it.
4. B re-proposed its 11473 proposal (`CAS 5→2` on base 5) and committed it.

Both proposals carry the same tag, `rmwc + 1` of the base's
([`:498`](https://github.com/matthelb/gryff/blob/faea8bf494c472d66f98c3701cd88b7c472c374f/src/gryff/sdprmwhandler.go#L498)).
The commit of the second therefore neither replaces nor is refused by the first. Each client gets
`OldValue` 5.

## Proof

no: our deployment runs the EPaxos RMW handler (`gryff.EPAXOS`, `examples/dsverify/gryff/examples/gryffnet/gryffnet.go`
on the gryff branch), not SDP; the SDP handler is translated but never reached.

## Fix

Not written. The handler needs per-RMW consensus instances, or acceptor state that outlives a
commit, so that a value chosen at a higher ballot is visible to a later prepare. A re-proposed
proposal should also be checked against the newest committed value and tag seen in the promises.

## Notes

Found 2026-12-02 by helper h63 of track i76, while testing the 4-bit ballot packing
(`nonissues/gryff-ballot-replica-id-four-bits.md`). The same file has `TestSDPBallotCollision17` and
`TestSDPControl16`, the same race with 17 replicas (replicas 0 and 16, whose ballots coincide) and
with 16 (replicas 0 and 15). The 17-replica test failed in 7 of 7 runs, within 11 rounds each time.
The 16-replica one failed once in 7 runs of 200 rounds, at round 110. The fork we verify keeps
upstream's SDP handler unchanged but for import paths and Goose's struct copies
(`examples/dsverify/gryff/src/gryff/sdprmwhandler.go` on the gryff branch).

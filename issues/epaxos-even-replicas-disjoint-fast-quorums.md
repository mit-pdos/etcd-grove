---
upstream: none
checked: 2026-12-01
links: []
blocks-proof: no
---
# epaxos: with an even number of replicas, two conflicting commands both take the fast path and replicas execute them in different orders

An EPaxos deployment with four replicas can end with replicas disagreeing on a key's value. Two puts
on the same key, proposed at two different replicas, can both commit on the fast path without either
depending on the other; replicas that receive the two commits in different orders execute the puts in
different orders. No replica fails and no message is lost; only the delivery order matters.

**Expected:** every replica should execute conflicting commands in the same order, which is EPaxos's
consistency guarantee (the protocol the [README](https://github.com/imdea-software/swiftpaxos/blob/35c69365f1c7737a08e237bfbaf828ee68897080/README.md)
says `epaxos` implements, a corrected EPaxos). Either the launcher should refuse a replica count it
cannot run safely, or the quorums should be sized so that any two fast quorums intersect for every N.

**Impact:** a deployment of `-protocol epaxos` whose configuration file lists an even number of
replicas (4 shown here). Neither the README nor the example configuration (`aws.conf`, five replicas)
says the count must be odd, and the launcher accepts any count. Deployments with an odd number of
replicas are not affected by this schedule. Present at `master`.

**Reproduction:** `TestEvenReplicasInterferingPuts` (and the control `TestOddReplicasInterferingPuts`)
in [`issues/epaxos-even-replicas-disjoint-fast-quorums/evenn_test.go`](epaxos-even-replicas-disjoint-fast-quorums/evenn_test.go),
with its in-memory cluster harness
[`cluster_test.go`](epaxos-even-replicas-disjoint-fast-quorums/cluster_test.go), both copied into
`epaxos/` at imdea-software/swiftpaxos@35c69365f1c7 (`master`, 2026-08-17), go1.27.3 linux/amd64. The
harness builds each replica as `epaxos.New` does when the launcher starts it (F = (N-1)/2, thrifty,
execution on), less the network, run loop and executor goroutine: the test delivers the messages and
runs the executor's `executeCommand` itself. Replica 0 proposes `put(1, "a")` and replica 2
`put(1, "b")`; the messages among replicas 0 and 1 are delivered first, then those among 2 and 3, every
replica executes what it has committed, and then every remaining message is delivered and executed:

```
$ go test ./epaxos -count=1 -run InterferingPuts -v
=== RUN   TestEvenReplicasInterferingPuts
    evenn_test.go:32: n=4: {cmds [PUT( 1 , 61 ) ] seq -1 deps [-1 -1 -1 -1] status 5 bal 0 vbal 0} and {cmds [PUT( 1 , 62 ) ] seq -1 deps [-1 -1 -1 -1] status 5 bal 2 vbal 2}; key 1 at each replica: ["b" "b" "a" "a"]
    evenn_test.go:48: 4 replicas: replicas executed the two puts in different orders: key 1 is "b" at replica 0 and "a" at replica 2 (interfering committed instances 0.0 {...} and 2.0 {...}: neither is in the other's deps)
--- FAIL: TestEvenReplicasInterferingPuts (0.00s)
=== RUN   TestOddReplicasInterferingPuts
    evenn_test.go:32: n=3: {...} and {cmds [PUT( 1 , 62 ) ] seq 1 deps [0 -1 -1] status 5 bal 2 vbal 2}; key 1 at each replica: ["b" "b" "b"]
    evenn_test.go:32: n=5: {cmds [PUT( 1 , 61 ) ] seq 1 deps [-1 -1 0 -1 -1] status 5 bal 0 vbal 0} and {...}; key 1 at each replica: ["a" "a" "a" "a" "a"]
--- PASS: TestOddReplicasInterferingPuts (0.00s)
FAIL
```

**Cause:** the launcher sets [`f := (len(c.ReplicaAddrs) - 1) / 2`](https://github.com/imdea-software/swiftpaxos/blob/35c69365f1c7737a08e237bfbaf828ee68897080/run.go#L30)
for any replica count, and `epaxos.New` runs the replica [thrifty](https://github.com/imdea-software/swiftpaxos/blob/35c69365f1c7737a08e237bfbaf828ee68897080/epaxos/epaxos.go#L136).
The fast quorum is [`F + (F+1)/2`](https://github.com/imdea-software/swiftpaxos/blob/35c69365f1c7737a08e237bfbaf828ee68897080/replica/replica.go#L121-L123)
replicas, the leader included, which assumes N = 2F+1: with N = 4, F = 1 and a fast quorum is 2. The
leader sends its PreAccept to [`FastQuorumSize() - 1`](https://github.com/imdea-software/swiftpaxos/blob/35c69365f1c7737a08e237bfbaf828ee68897080/epaxos/epaxos.go#L510-L513)
= 1 peer and [commits on the fast path](https://github.com/imdea-software/swiftpaxos/blob/35c69365f1c7737a08e237bfbaf828ee68897080/epaxos/epaxos.go#L919)
on that one reply, so the disjoint quorums {0, 1} and {2, 3} commit the two puts with empty
dependencies, and nothing orders them.

## Proof

no: our deployment's `WellFormed` requires exactly `NReplicas` = 5 replicas
(`examples/dsverify/epaxos/examples/epaxosnet/deployment.go`), F = 2, whose fast quorums of 4 of 5
intersect, and the replica's proof is for five replicas.

## Fix

Not written. The simplest fix is for the launcher (or `replica.New`) to refuse an even replica count.
Sizing the quorums from N instead of F (any two fast quorums and a fast and a slow quorum intersecting
for every N) would also work, but recovery's thresholds (`r.N/2`, `epaxos.go:1427`, `:1466`, `:1480`)
would need the same review.

## Notes

Found 2026-12-01 on this repository's fork of the code (dsverify-lab's `epaxos-e1nogs-1`, in
`examples/dsverify/epaxos`, whose fast path waits for `2F-1` replies, `epaxos/epaxos.go:614-616`:
also 2 replicas at N = 4; helper h35 of track i76), as a dependency-invariant violation on that fork's
harness (test at this repository's `c5eb493e10`); ported to upstream's package and shown to fail there
by helper h48, and turned into the execution-order test above by helper h51. On upstream, this schedule
breaks only N = 4: for N = 6, 7, 8, 9, 11 and 15 one of the two committed puts has the other in its
dependencies (the earlier version of the test, `TestH35More`). Larger even N are not shown safe, only
not broken by this schedule.

---
upstream: none
checked: 2026-12-01
links: []
blocks-proof: no
---

# epaxos: with an even number of replicas, two interfering commands commit without depending on each other

EPaxos's quorums assume N = 2F+1 replicas, but nothing checks it: the fast path waits for `2F-1`
identical PreAccept replies (`epaxos/epaxos.go:614-616`, `fastQuorumReplies`, a fast quorum of 2F
replicas with the leader), recovery picks a pre-accepted value on `identical >= N/2` replies
(`:1448`), and `replica/replica.go:130-139` sizes the other quorums from N or F alike. With F =
(N-1)/2 and N = 4 (F = 1), a fast quorum is 2 replicas (the leader and one reply; thrifty mode sends
the PreAccept to one peer only), so two conflicting puts on one key proposed at replicas 0 and 2
fast-commit through the disjoint quorums {0,1} and {2,3}, each with deps `[-1 -1 -1 -1]`: neither
is in the other's dependencies, the invariant EPaxos's consistency rests on (replicas may then
execute the two in different orders).

**Why not an issue:** an unstated precondition (N odd) that the verified deployment meets: the
driver runs `epaxos.New(..., (n-1)/2, ...)` (`examples/epaxosnet/epaxosnet.go:205`) and its
`WellFormed` requires exactly `NReplicas` = 5 replicas (`examples/epaxosnet/deployment.go:28`,
`:83`). The fork (imdea-software/swiftpaxos's EPaxos, dsverify-lab's `epaxos-e1nogs-1`, in
`examples/dsverify/epaxos`) does not carry upstream's launcher, and its configuration
(`config/config.go`) has no failure count; upstream (imdea-software/swiftpaxos `35c6936`) neither
states nor enforces an odd N (its README and `aws.conf` say nothing, and its launcher runs any
replica count with `f := (len(c.ReplicaAddrs) - 1) / 2`, `run.go:30`, thrifty on,
`epaxos/epaxos.go:136`), and this test, ported onto upstream's `epaxos` package (the harness less
the fork's `lastScan`/`lastPut`/`Exec.stack` fields), fails there the same way at N = 4 (found
2026-12-01, helper h48 of track i76): it meets `issues/`'s bar, and moving it there is pending. Shown by a
deterministic test on the fork's in-memory harness, not on a real deployment.

## Proof

no: `WellFormed` fixes N = 5 (F = 2, fast quorum 4 of 5, any two of which intersect), and the
replica's proof is for five replicas.

## Notes

Test: [`epaxos-even-replicas-disjoint-fast-quorums/evenn_test.go`](epaxos-even-replicas-disjoint-fast-quorums/evenn_test.go)
(package `epaxos`, over the fork's `epaxos/cluster_test.go` harness: `newCluster`, `propose`,
`settle`, `depsError`), copied into `examples/dsverify/epaxos/epaxos` at this repository's
`c5eb493e10` (2026-12-01), go1.27.0 linux/amd64:

```
$ go test ./epaxos -count=1 -run TestH35 -v
=== RUN   TestH35EvenN4
    h35_evenn_test.go:14: n=4 fast=1/1 inst00={cmds [PUT( 1 , 61 ) ] seq -1 deps [-1 -1 -1 -1] status 4 bal 0 vbal 0} inst20={cmds [PUT( 1 , 62 ) ] seq -1 deps [-1 -1 -1 -1] status 4 bal 2 vbal 2}
    h35_evenn_test.go:34: N=4: interfering committed instances 0.0 {...} and 2.0 {...}: neither is in the other's deps
--- FAIL: TestH35EvenN4 (0.00s)
--- PASS: TestH35OddN5 (0.00s)
--- PASS: TestH35OddN3 (0.00s)
--- PASS: TestH35More (0.01s)
```

This schedule breaks only N = 4: for N = 6 and 8 (F = 2, 3) the fast quorums 4 of 6 and 6 of 8
intersect and the same two proposals take the slow path; larger even N are not shown safe, only
not broken by this schedule (two fast quorums of 2F = N-2 replicas intersect when N > 4, but the
recovery threshold `N/2` was not examined for even N). Found 2026-12-01 (helper h35 of track i76).

---
upstream: none
checked: 2026-12-02
links: []
blocks-proof: no
---
# epaxos: with three replicas and thrifty mode off, recovery can commit other dependencies than the leader's fast commit

With three replicas, the fast path commits on the leader's first PreAccept reply. With thrifty mode
off the leader sends its PreAccept to both peers; if they reply with different dependencies (one of
them has seen an interfering command the other has not), the leader fast-commits the first reply's
dependencies, and when the leader then stops, a recovery led by the other peer cannot tell which of
the two pre-accepted values was committed and commits its own: the instance is committed with two
different dependency lists. With thrifty mode on (what the code runs) the PreAccept at the initial
ballot goes to one peer only, so no other value is pre-accepted at that ballot and the same schedule
is safe.

**Why not an issue:** unreachable upstream: `epaxos.New` always runs the replica thrifty
(`replica.New(alias, id, failures, peerAddrList, true, ...)`, `epaxos/epaxos.go:136` at
imdea-software/swiftpaxos@35c69365f1c7). The configuration file's `thrifty` option
(`config/config.go:75-76,216-217`; `aws.conf:36` sets `thrifty: false`) is parsed into
`Config.Thrifty`, which no protocol reads, so a user cannot turn thrifty mode off. It would become
a bug if that option were wired to `epaxos.New` (or the hard-coded `true` changed) without also
changing the three-replica fast path: at N = 3, `handlePreAcceptReply` skips the equality check only
`if r.N <= 3 && r.Thrifty` (`epaxos.go:886`), but the decision on one reply is unsafe without
thrifty whether or not the check runs.

## Proof

no: the proof is of the fork's code, which is thrifty too (`replica.New(..., true, ...)`); at N = 3
its safety argument uses thrifty mode (the initial ballot's PreAccept reaches `2F - 1 = 1` peer:
`notes/epaxos-plain-plan.md`, §9.5).

## Notes

Test: `TestN3ThriftyOff` (fails) and the control `TestN3ThriftyOn` (passes) in
[`nonissues/epaxos-thrifty-off-three-replicas-recovery-diverges/thrifty_test.go`](epaxos-thrifty-off-three-replicas-recovery-diverges/thrifty_test.go),
with the in-memory cluster harness
[`cluster_test.go`](epaxos-thrifty-off-three-replicas-recovery-diverges/cluster_test.go) (the one of
`issues/epaxos-even-replicas-disjoint-fast-quorums/`), both copied into `epaxos/` at
imdea-software/swiftpaxos@35c69365f1c7, go1.26.0 linux/amd64; the test sets `Thrifty` on each
replica after building it. Replica 2 proposes `put(1, "b")` (its PreAccepts delayed), replica 0
proposes `put(1, "a")`, replica 0 commits on replica 1's reply (dependencies empty) and stops;
replica 2 recovers instance 0.0 with replica 1 and commits dependencies `[-1 -1 0]`:

```
$ go test ./epaxos -count=1 -run N3Thrifty -v
    thrifty_test.go:41: thrifty off, recovery at 2: instance 0.0: replica 0 committed {cmds [PUT( 1 , 61 ) ] seq -1 deps [-1 -1 -1] status 4 bal 0 vbal 0}, replica 1 committed {cmds [PUT( 1 , 61 ) ] seq 1 deps [-1 -1 0] status 4 bal 5 vbal 5}
--- FAIL: TestN3ThriftyOff (0.00s)
--- PASS: TestN3ThriftyOn (0.00s)
```

Upstream's recovery here takes the recovering replica's own value because `startRecoveryForInstance`
gives its own `PrepareReply` the new ballot as `VBallot` (`inst.vbal = lb.lastTriedBallot`,
`epaxos.go:1153`; the fork removed that line); without it the two disagreeing pre-accepts at the
initial ballot lead to a new Phase 1 (sub-case 5), which recomputes the dependencies from replicas 1
and 2 and can also miss the leader's. In the thrifty-on run the same line makes replica 2 start a
Phase 1 for a no-op over replica 1's pre-accepted command (`TestN3ThriftyOn`, recovery at 2: replica
2 ends with a pre-accepted no-op at ballot 5); in that schedule nothing more is committed, so that run
passes. Found 2026-12-02 (helper h71 of track i76), checking the N = 3 argument of the proof.

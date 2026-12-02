---
upstream: none
checked: 2026-12-02
links: []
blocks-proof: no
---
# epaxos: with three replicas, a recovery can commit one instance with two dependency lists, and replicas execute conflicting puts in different orders

With three replicas, two replicas recovering the same instance one after the other can commit it with
different dependency lists, and the replicas then execute two puts on the same key in different
orders: at the end, the key holds one value at two replicas and another value at the third. No
message is lost, links deliver in order, no replica is marked dead and no replica crashes; only the
order in which messages on different links arrive matters, and the recoveries the executors start
for instances that stay uncommitted.

**Expected:** every replica should execute interfering commands in the same order (EPaxos's
consistency guarantee), and an instance should be committed with one value; in Paxos terms a
replica's promised ballot never goes down.

**Impact:** a three-replica deployment of this repository's EPaxos (the lab fork in
`examples/dsverify/epaxos`, thrifty as the deployment runs it) when recoveries race: an instance
whose leader stalls, recovered by two other replicas in turn. The verified deployment
(`WellFormed`, 5 replicas) is not affected: with five or more replicas the slow path below needs
two replies, and the first reply that is not a pre-accept vote at the leader's ballot stops it.
Upstream has the same line (below), but its recovery at three replicas is unsafe without it (see
Notes), so this schedule is shown on the fork only.

**Reproduction:** `TestThreeReplicasStaleAcceptAfterLoweredPromise` in
[`issues/epaxos-three-replicas-slow-path-lowers-promise/stale_test.go`](epaxos-three-replicas-slow-path-lowers-promise/stale_test.go)
(and `TestThreeReplicasSlowPathPromise`,
[`n3_promise_test.go`](epaxos-three-replicas-slow-path-lowers-promise/n3_promise_test.go), which
only reaches the lowered promise), copied into `examples/dsverify/epaxos/epaxos/` (with its
`cluster_test.go` harness: no network, the test delivers each message by calling its handler) at
this repository's `0682bfed9f` (and again at `e6f25610a0`, the fork's code unchanged), go1.27.0 linux/amd64. Every delivery takes the oldest pending
message of its link. Replica 1 proposes `put(1, "d")` (1.0) and replica 2 `put(1, "c")` (2.0);
replica 2 stalls; replica 2 recovers 2.0 at ballot 5 and accepts it with no dependencies; replica 0
recovers it at 6 (Phase 1 with replica 1, which knows 1.0) and sends its Accept at 6, with a
dependency on 1.0, to replica 1, where it waits; replica 1 recovers it at 10 with replica 2, whose
PreAccept reply (ACCEPTED at 5) is the first; then replica 0's Accept at 6 arrives:

```
$ go test ./epaxos -count=1 -run StaleAccept -v
    stale_test.go:105: r1 after its slow path at 10: {cmds [PUT( 1 , 63 ) ] seq 0 deps [-1 -1 0] status 3 bal 5 vbal 10} lb.lastTried 10
    stale_test.go:109: r1 after the Accept at 6: {cmds [PUT( 1 , 63 ) ] seq 3 deps [-1 0 0] status 3 bal 6 vbal 6}
    stale_test.go:116: r1 commits: {cmds [PUT( 1 , 63 ) ] seq 3 deps [-1 0 0] status 4 bal 6 vbal 6}
    stale_test.go:131: instance 2.0: replica 0 committed {cmds [PUT( 1 , 63 ) ] seq 3 deps [-1 0 0] status 4 bal 15 vbal 15}, replica 2 committed {cmds [PUT( 1 , 63 ) ] seq 0 deps [-1 -1 0] status 4 bal 15 vbal 14}
    stale_test.go:138: key 1 after executing everything: ["c" "c" "d"]
    stale_test.go:140: the replicas' stores diverge: key 1 is ["c" "c" "d"]
--- FAIL: TestThreeReplicasStaleAcceptAfterLoweredPromise (0.00s)
```

**Cause:** with three replicas the slow path of `handlePreAcceptReply` decides on the first counted
reply (`N/2 = 1`). The reply's vote is copied into the bookkeeping when its `VBallot` is higher than
`lb.ballot` (`epaxos/epaxos.go:1003`), so a reply reporting an ACCEPTED vote at a lower ballot `c`
sets `lb.ballot = c`, and the slow path then sets the instance's promise `inst.bal = lb.ballot = c`
(`:1089`; the fast path, `:1056`, the same), below the ballot `n` the replica leads and has voted at.
`handleAccept` accepts any ballot `>= inst.bal` (`:1123`), so an Accept at a ballot between `c` and
`n`, from a leader that has not heard of `n`, overwrites the replica's vote; when the replica's own
Accept at `n` is acknowledged, `handleAcceptReply` commits the instance as it is (the overwritten
value, `:1184`) while `bcastCommit` sends the bookkeeping's value. Two values are then chosen: the
stale one by its leader and the lowered replica (a majority at 6), the bookkeeping's at 10.

## Proof

no: the proof is for N = 5 and 7 (`WellFormed`), where the slow path counts at least two replies
and `lb.ballot` is the ballot it leads when it decides. It blocks extending the proof to N = 3 (plan
`notes/epaxos-plain-plan.md`, §9.5-§9.6): `Inv.ballots` (`vbal ≤ bal`) and `InvAux.lastLeBal`
(`lastTriedBallot ≤ bal`) are false after this slow path, and the state is reachable and unsafe, so
no stronger invariant can replace them: the code needs the fix.

## Fix

Not written on the fork. Set the promise to the ballot being led on both paths:
`inst.bal = lb.lastTriedBallot` at `epaxos.go:1056` and `:1089` (the commit's and the Accept's
ballot are unchanged: `bcastAccept` sends `lb.lastTriedBallot`). On a copy of the fork with that
change, both tests above pass, the fork's other `epaxos` tests pass, and the random explorer below
finds no violation in 400,000 runs (it found 23 without the change).

## Notes

A random explorer over the same harness at N = 3 (thrifty; FIFO links; random proposals of puts and
gets on one key, recoveries of uncommitted instances, failure-detector flips or none; then every
message delivered and every instance recovered until committed and executed) checks agreement on
committed values, the dependency invariant and the executed stores after every step. On the fork,
in 2 × 200,000 runs, 23 violate one of them (seq, deps or the stores), every one of them in a run
where some replica's `bal` went below its `vbal` on an uncommitted instance; with the fix, none
(and no lowered promise): `TestExploreN3` in
[`explore_test.go`](epaxos-three-replicas-slow-path-lowers-promise/explore_test.go), with
`XFINISH=1 XRUNS=200000`, and `XNOALIVE=1` for the runs without flips.

Upstream (imdea-software/swiftpaxos@35c69365f1c7) has the same lines (`epaxos/epaxos.go:876`, `:923`,
`:956`), but its recovery differs: each replica has one fixed recovery ballot per instance
(`makeBallot`: its id, or its id + N), a recovering replica reports its own state at the new ballot
(`inst.vbal = lb.lastTriedBallot`, `:1153`), and the reply handlers do not check that the leader
still holds its ballot. The schedule above does not transfer, and the explorer on upstream finds
violations in 40-60% of runs, most of them (33-48% of all runs) with no lowered promise: upstream's
three-replica recovery is unsafe for other reasons (one of them, at any replica count:
`issues/epaxos-own-instance-recovery-loses-put.md`), so this line is not shown to matter there.

Found 2026-12-02: the lowered promise by helper h71 of track i76 (writing the N = 3 argument of
the proof on paper), the violation by helper h88 (constructing a stale Accept into the lowered
state, then the explorer).

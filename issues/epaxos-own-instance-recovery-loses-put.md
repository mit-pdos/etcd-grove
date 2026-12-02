---
upstream: none
checked: 2026-12-02
links: []
blocks-proof: no
---
# epaxos: a replica that recovers its own slow instance can execute a put that the other replicas commit as a no-op

A put proposed at one replica can end up executed by that replica only: the other replicas commit the
same instance as an empty command or a no-op, and the stores diverge for good. It takes one client
command and no failure: the proposer's PreAccept reply is slow, so the proposer's executor recovers the
proposer's own instance (twice, once per grace period), and the messages then arrive in an unlucky
order. No message is lost, every link delivers in order, and no replica crashes or is marked dead.
Shown with three and five replicas.

**Expected:** an instance should be committed with one value, and every replica should execute the
same commands in the same order: EPaxos's consistency guarantee (the protocol the
[README](https://github.com/imdea-software/swiftpaxos/blob/35c69365f1c7737a08e237bfbaf828ee68897080/README.md)
says `epaxos` implements, a corrected EPaxos).

**Impact:** any `-protocol epaxos` deployment (thrifty, which `epaxos.New` always sets, and execution
on, the default), at any replica count we tried: the same schedule shape breaks 3, 5, 7 and 9
replicas. It needs only one replica whose PreAccept reply comes back more than about two commit grace
periods (2 × 10 s) after the proposal; the executor then recovers the replica's own instance itself. A
random explorer finds the same outcome, and others like it, for 3, 5 and 7 replicas (Notes). Present
at `master`.

**Reproduction:** `TestThreeReplicasOwnRecoveryLosesPut` and `TestFiveReplicasOwnRecoveryLosesPut` in
[`issues/epaxos-own-instance-recovery-loses-put/ownrecovery_test.go`](epaxos-own-instance-recovery-loses-put/ownrecovery_test.go),
with the in-memory cluster harness
[`cluster_test.go`](epaxos-own-instance-recovery-loses-put/cluster_test.go) (the one of
`issues/epaxos-even-replicas-disjoint-fast-quorums/`), both copied into `epaxos/` at
imdea-software/swiftpaxos@35c69365f1c7 (`master`, 2026-08-17), go1.26.0 linux/amd64. The harness
builds each replica as `epaxos.New` does, but without the network and the goroutines. The test
delivers the messages itself (each delivery takes the oldest pending message of a link), calls
`startRecoveryForInstance` where the executor's timeout would, and runs the executor's
`executeCommand`. With three replicas, replica 0 proposes `put(1, "d")` (instance 0.0) and recovers
0.0 twice. Replica 2 answers the first Prepare, and then every pending message is delivered in the
order sent:

```
$ go test ./epaxos -count=1 -run OwnRecoveryLosesPut -v
=== RUN   TestThreeReplicasOwnRecoveryLosesPut
    ownrecovery_test.go:66: replica 0: 0.0 {cmds [PUT( 1 , 64 ) ] seq -1 deps [-1 -1 -1] status 5 bal 0 vbal 0}
    ownrecovery_test.go:66: replica 1: 0.0 {cmds [] seq -1 deps [-1 -1 -1] status 5 bal 0 vbal 0}
    ownrecovery_test.go:66: replica 2: 0.0 {cmds [] seq -1 deps [-1 -1 -1] status 5 bal 0 vbal 0}
    ownrecovery_test.go:66: key 1 at each replica: ["d" "" ""]
    ownrecovery_test.go:66: the replicas' stores diverge: key 1 is ["d" "" ""]
--- FAIL: TestThreeReplicasOwnRecoveryLosesPut (0.00s)
=== RUN   TestFiveReplicasOwnRecoveryLosesPut
    ownrecovery_test.go:83: replica 0: 2.0 {cmds [UNKNOWN( (void) , 0 ) ] seq -1 deps [-1 -1 -1 -1 -1] status 5 bal 5 vbal 5}
    ownrecovery_test.go:83: replica 2: 2.0 {cmds [PUT( 1 , 64 ) ] seq -1 deps [-1 -1 -1 -1 -1] status 5 bal 5 vbal 2}
    ownrecovery_test.go:83: key 1 at each replica: ["" "" "d" "" ""]
    ownrecovery_test.go:83: the replicas' stores diverge: key 1 is ["" "" "d" "" ""]
--- FAIL: TestFiveReplicasOwnRecoveryLosesPut (0.00s)
FAIL
```

(Trimmed: the five-replica run also prints replicas 1, 3 and 4, which hold the no-op like replica 0.)
With five replicas, replica 2 proposes and recovers 2.0 twice, and every message is delivered in the
order sent. Replica 0 has not committed 2.0, so it recovers it, and every message is delivered again.

**Cause:** in the three-replica run, three defects combine, and fixing any one of them makes both
tests pass (checked on copies of the code):

1. **A replica recovers its own instance at the instance's initial ballot.**
   [`makeBallot`](https://github.com/imdea-software/swiftpaxos/blob/35c69365f1c7737a08e237bfbaf828ee68897080/epaxos/epaxos.go#L439-L451)
   returns the replica's id for an instance of its own (`n += N` only for another replica's, and the
   `maxRecvBallot` loop only on the leader). The original Phase 1, both recoveries and the Phase 1 that
   a recovery starts therefore all run at ballot 0. Every reply at ballot 0 passes the handlers'
   `ballot == lastTriedBallot` checks, whichever of them it answers.
2. **`PrepareReply.VBallot` is not sent.**
   [`PrepareReply.Marshal`](https://github.com/imdea-software/swiftpaxos/blob/35c69365f1c7737a08e237bfbaf828ee68897080/epaxos/defs.go#L153-L208)
   and `Unmarshal` skip the field, so every remote reply arrives with `VBallot` 0. Replica 2 has
   nothing for 0.0, but its reply ties with replica 0's own report (vote at 0) and, being later in the
   list, wins the
   [`element.VBallot >= lb.ballot`](https://github.com/imdea-software/swiftpaxos/blob/35c69365f1c7737a08e237bfbaf828ee68897080/epaxos/epaxos.go#L1240)
   loop. The recovery sees status NONE and starts a Phase 1 at ballot 0 with that reply's command
   list, which is empty, not `nil`, after unmarshaling: it passes the
   [`inst.lb.cmds != nil`](https://github.com/imdea-software/swiftpaxos/blob/35c69365f1c7737a08e237bfbaf828ee68897080/epaxos/epaxos.go#L1308-L1312)
   test meant to substitute a no-op. Replica 1's reply to the original PreAccept (also at ballot 0)
   is counted by that new Phase 1, which commits the empty command on the three-replica fast path
   and sends it to replicas 1 and 2.
3. **Every bookkeeping is "preparing".**
   [`newLeaderBookkeeping`](https://github.com/imdea-software/swiftpaxos/blob/35c69365f1c7737a08e237bfbaf828ee68897080/epaxos/epaxos.go#L1520-L1522)
   sets `preparing = true`, also for a Phase 1, and
   [`handlePrepareReply`](https://github.com/imdea-software/swiftpaxos/blob/35c69365f1c7737a08e237bfbaf828ee68897080/epaxos/epaxos.go#L1204-L1226)
   checks only that flag and the ballot: not whether the instance is committed, nor which replica a
   reply comes from. Replica 1's two replies to the two Prepares then complete a "recovery" of the
   committed instance. It finds replica 1's pre-accepted put (sub-case 3) and overwrites replica 0's
   committed record with it. Its Accept is acknowledged by replica 1, which has already committed the
   empty command and answers anyway, so replica 0 commits and executes the put. Its Commit is ignored
   by replicas 1 and 2, which have committed.

The five-replica run goes through the same states at ballot 2: replicas 3 and 4 end up with the empty
Phase 1's pre-accepts, and replica 0's recovery at ballot 5 commits a no-op over them.

## Proof

no: the proof is of this repository's fork of the code (`examples/dsverify/epaxos`), which has none of
the three defects. A recovery takes a fresh ballot above every ballot the replica has seen
(`nextBallot`). `PrepareReply` carries `VBallot` (the fork's `TestPrepareReplyCarriesVBallot`). A
Phase 1's bookkeeping is not preparing (`startPhase1` clears it). This schedule does not apply
there.

## Fix

Not written upstream. Each of these alone makes both tests pass: (1) recover at a ballot above every
ballot seen for the instance, `n = Id + k·N > max(inst.bal, maxRecvBallot)`, for the replica's own
instances too; (2) marshal and unmarshal `PrepareReply.VBallot`; (3) set `preparing` only in
`startRecoveryForInstance`. All three should be fixed. Fixing all three, and also
`len(lb.cmds) > 0` in place of `!= nil` and keeping the recovering replica's own `vbal` in its own
report (below), leaves the random explorer still finding violations, which are not analyzed.

## Notes

A random explorer, `TestExploreUpstream` in
[`explore_test.go`](epaxos-own-instance-recovery-loses-put/explore_test.go), runs on the same harness:
random puts and gets on one key, recoveries of instances the replica knows and has not committed, and
FIFO deliveries, with no losses and no failure-detector flips. It records each schedule and minimizes
violating ones; the three-replica schedule above is one of its minimized schedules. Out of 2000 runs
of 200 steps:

- 3 replicas: 392 runs commit an instance with two values during the run, and 30 end with divergent
  stores after healing (`XDIV=1`);
- 5 replicas: 1 and 176;
- 7 replicas: 25 of 1000 diverge.

With the five fixes above applied to a copy, the counts are 67 and 138 (3 replicas) and 1 and 305
(5 replicas), so upstream's recovery has other defects too. Two candidates, not checked:
[sub-case 4](https://github.com/imdea-software/swiftpaxos/blob/35c69365f1c7737a08e237bfbaf828ee68897080/epaxos/epaxos.go#L1269-L1272)
has the same condition as sub-case 3, so TryPreAccept never runs; and
[`startRecoveryForInstance`](https://github.com/imdea-software/swiftpaxos/blob/35c69365f1c7737a08e237bfbaf828ee68897080/epaxos/epaxos.go#L1152-L1153)
gives its own report the new ballot as `VBallot`, so the recovering replica's state dominates
(`nonissues/epaxos-thrifty-off-three-replicas-recovery-diverges.md`).

This repository's fork has a different three-replica bug, in its slow path:
`issues/epaxos-three-replicas-slow-path-lowers-promise.md`. Upstream has the same line, but no
schedule is shown to reach it there.

Found 2026-12-02 by helper h93 of track i76, minimizing the upstream violations that helper h88's
explorer reported (`notes/epaxos-plain-plan.md`, §9.7-§9.8).

---
upstream: none
checked: 2026-12-02
links: []
blocks-proof: no
---
# epaxos: recovering a command committed on the fast path can commit it again with other dependencies, and replicas diverge

In a five-replica EPaxos deployment, a command that its leader committed on the fast path (with 2 of
the 4 other replicas) can be committed again by a recovery with different dependencies, and replicas
then execute two conflicting puts in different orders: one replica ends with `k1 = "z"`, the others
with `k1 = "a"`, after the client of the first put was answered. It needs the leader's commit messages
to be lost and a recovery whose quorum holds only one of the two fast acceptors.

**Expected:** a recovery should never change the dependencies of a command that was committed (EPaxos's
agreement property; the [README](https://github.com/imdea-software/swiftpaxos/blob/35c69365f1c7737a08e237bfbaf828ee68897080/README.md)
says `epaxos` is EPaxos). With the fast quorum `F + floor((F+1)/2)` EPaxos's recovery must try to
pre-accept the copy it saw (TryPreAccept, Moraru et al.'s tech report) rather than start over.

**Impact:** every deployment of `-protocol epaxos` with 5 or more replicas (at 3, the fast quorum of 2
equals the classic one), in the default configuration: `epaxos.New` always runs thrifty, so the fast
quorum is `F + (F+1)/2` (3 of 5). It needs a recovery (the executor starts one after a command has
waited 10 s, `COMMIT_GRACE_PERIOD`), for instance because the leader's Commit messages were lost or
the leader is slow. Present at `master`.

**Reproduction:** `TestOptimizedFastQuorumRecoveryDivergentState` (and
`TestOptimizedFastQuorumRecoveryAgreement`, the same schedule stopped at the second commit) in
[`issues/epaxos-optimized-fast-quorum-recovery-diverges/fastquorum_test.go`](epaxos-optimized-fast-quorum-recovery-diverges/fastquorum_test.go),
with the in-memory cluster [`cluster_test.go`](epaxos-optimized-fast-quorum-recovery-diverges/cluster_test.go)
(the same harness as `epaxos-even-replicas-disjoint-fast-quorums`), both copied into `epaxos/` at
imdea-software/swiftpaxos@35c69365f1c7, go1.26.0 linux/amd64.

Replica 0 proposes `put(1, "a")`; replicas 1 and 2 pre-accept it with its leader's attributes, and 0
commits on the fast path; its Commits are lost. Replica 3 proposes `put(1, "z")`, which 2 and 4
accept; it commits with a dependency on 0.0 (2 knew it). Replica 2 recovers 0.0 with the quorum
{2, 3, 4}: one pre-accepted copy (its own), fewer than `F = 2`, so sub-case 5 runs Phase 1 again at its
ballot, which now adds a dependency on 3.0, and commits that.

```
$ go test ./epaxos -run OptimizedFastQuorum -count=1 -v
    fastquorum_test.go:28: 0 committed 0.0 = {cmds [PUT( 1 , 61 ) ] seq -1 deps [-1 -1 -1 -1 -1] status 4 bal 0 vbal 0}
    fastquorum_test.go:44: 2 committed 0.0 = {cmds [PUT( 1 , 61 ) ] seq 1 deps [-1 -1 -1 0 -1] status 4 bal 7 vbal 7}
--- FAIL: TestOptimizedFastQuorumRecoveryAgreement (0.00s)
    fastquorum_test.go:82: replica 0: 0.0 {... seq -1 deps [-1 -1 -1 -1 -1] status 5 ...} | 3.0 {... deps [0 -1 -1 -1 -1] status 5 ...} | k1 = "z"
    fastquorum_test.go:82: replica 1: 0.0 {... seq 1 deps [-1 -1 -1 0 -1] status 5 ...} | 3.0 {... deps [0 -1 -1 -1 -1] status 5 ...} | k1 = "a"
    fastquorum_test.go:87: divergent state: replica 0 has k1 = "z", replica 1 has "a"
--- FAIL: TestOptimizedFastQuorumRecoveryDivergentState (0.00s)
```

**Cause:** the fast path commits once [`FastQuorumSize() - 1`](https://github.com/imdea-software/swiftpaxos/blob/35c69365f1c7737a08e237bfbaf828ee68897080/epaxos/epaxos.go#L919)
replies agree, `F + (F+1)/2` replicas with the leader ([`replica.go`](https://github.com/imdea-software/swiftpaxos/blob/35c69365f1c7737a08e237bfbaf828ee68897080/replica/replica.go#L121-L123)),
but `handlePrepareReply` implements only the simplified recovery, sound for a fast quorum of `2F`:
it keeps the pre-accepted value only with at least `F` identical copies (sub-case 3), and the
TryPreAccept sub-case 4, which the optimized quorum needs, has
[the same condition as sub-case 3](https://github.com/imdea-software/swiftpaxos/blob/35c69365f1c7737a08e237bfbaf828ee68897080/epaxos/epaxos.go#L1269-L1272),
so it never runs. A fast commit with `floor((F+1)/2)` copies outside the leader is then recovered by
[sub-case 5](https://github.com/imdea-software/swiftpaxos/blob/35c69365f1c7737a08e237bfbaf828ee68897080/epaxos/epaxos.go#L1273),
a new Phase 1.

## Proof

no: our fork (dsverify-lab's `71d99d4`, `examples/dsverify/epaxos`) carries the fix R-FQ: the fast
path needs `2F - 1` replies (`fastQuorumReplies`, test `fix_fq_test.go`), for which the simplified
recovery is sound. Restoring the optimized quorum (Upamanyu, #76) needs a correct recovery for it:
`notes/epaxos-optimized-quorum-plan.md`.

## Fix

Either a fast quorum of `2F` (our fork's R-FQ: +20/-4 lines, no wire change; costs the fast path
whenever fewer than `2F` replicas answer), or a recovery that is correct for the optimized quorum.
Enabling the dead TryPreAccept sub-case is not enough: the TryPreAccept path is broken in more ways
(dsverify-lab's review of R-FQ: `vbal` never set by TryPreAccept, `confStatus` always NONE,
`possibleQuorum` never initialized, `notInQuorum` indexed by the acceptor, an unsynchronized deferral
map never resumed), and the published TryPreAccept recovery is itself incomplete (Ryabinin, Gotsman,
Sutra, "Making Democracy Work: Fixing and Simplifying Egalitarian Paxos", OPODIS'25, arXiv
2511.02743, §6). That paper's EPaxos* replaces TryPreAccept with a Validate/Waiting phase that is
proved correct for this quorum.

## Notes

Found 2026-11-14 by dsverify-lab's review of its fix R-FQ (`kits/epaxos-net/dev/d2-review/
review_fq_test.go`, `notes/epaxos-net.md`, "epaxos-net-1's decision D2"); reproduced on upstream and
filed here 2026-12-02 by helper h91 of track i76. Related upstream recovery problems in the same
function, at N = 3: `issues/epaxos-three-replicas-slow-path-lowers-promise.md` (the fork) and helper
h93's upstream reduction (fixed recovery ballot per replica, the recovering replica reporting its own
state at the new ballot, no leader guard; i76, 2026-12-02).

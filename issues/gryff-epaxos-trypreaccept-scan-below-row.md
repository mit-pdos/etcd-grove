---
upstream: none
checked: 2026-12-02
links: []
blocks-proof: no
---
# gryff: with four or five replicas, recovering an RMW that depends on another can crash the recovering replica

In a Gryff deployment of four or five replicas, a replica that recovers a read-modify-write can panic
with `index out of range [-1]`. This happens when the RMW depends on an earlier RMW of another
replica that the recovering replica has committed but not yet executed, and the recovery tries to
pre-accept the RMW again (the TryPreAccept branch). This uses the default RMW handler (`epaxos`).

**Expected:** recovering an RMW should not crash the recovering replica, whatever it has executed so
far.

**Impact:** deployments of 4 or 5 replicas with `-rmwHandler epaxos` (the default), under the same
conditions as `gryff-epaxos-trypreaccept-crash.md` (a slow leader whose RMW reached one other replica
only), when that RMW follows another RMW on the same key. The recovering replica crashes before it
sends anything, so this does not depend on that issue's fix. Found at `faea8bf` (`master`).

**Reproduction:** `TestGTryPreAcceptAfterDependency` in
[`issues/gryff-epaxos-trypreaccept-scan-below-row/scan_test.go`](gryff-epaxos-trypreaccept-scan-below-row/scan_test.go),
with the in-memory cluster of
[`../gryff-epaxos-trypreaccept-crash/cluster_test.go`](gryff-epaxos-trypreaccept-crash/cluster_test.go)
and `recovery_test.go`. They are copied into `src/gryff` at matthelb/gryff@faea8bf, as that issue
says (`run.sh upstream DIR` there does it), go1.26.0 linux/amd64 (GOPATH mode).

The schedule is this. Replica 2's CAS on key 1 commits everywhere, and no replica executes it yet.
Replica 0 then proposes a CAS on key 1 (its dependencies include replica 2's instance 0), and its
PreAccept reaches replica 1 only. Replica 1 recovers it, and replicas 2 and 3 answer its Prepare
without a copy.

```
$ GO111MODULE=off GOPATH=$PWD/../.. go test -run TestGTryPreAcceptAfterDependency -count=1 .
--- FAIL: TestGTryPreAcceptAfterDependency (0.01s)
    --- FAIL: TestGTryPreAcceptAfterDependency/N=4 (0.00s)
        zz_recovery_test.go:28: replica 1 panicked in Loop(PrepareReply 3->1 (0.0)): runtime error: index out of range [-1] (at gryff. epaxosrmwhandler.go:2044)
    --- FAIL: TestGTryPreAcceptAfterDependency/N=5 (0.01s)
        zz_recovery_test.go:28: replica 1 panicked in Loop(PrepareReply 3->1 (0.0)): runtime error: index out of range [-1] (at gryff. epaxosrmwhandler.go:2044)
FAIL
```

**Cause:** `findPreAcceptConflicts` scans each row of instances
[from `ExecedUpTo[q]`](https://github.com/matthelb/gryff/blob/faea8bf494c472d66f98c3701cd88b7c472c374f/src/gryff/epaxosrmwhandler.go#L2034),
which is -1 until the row's first instance executes. It starts one before the first instance not
yet executed. Index -1 is skipped only when it equals the candidate's dependency in that row (no
dependency). When the candidate depends on the row's instance 0, the scan
[reads `InstanceSpace[q][-1]`](https://github.com/matthelb/gryff/blob/faea8bf494c472d66f98c3701cd88b7c472c374f/src/gryff/epaxosrmwhandler.go#L2044).
The same function runs at every replica that receives a TryPreAccept (`handleTryPreAccept`).

## Proof

no: our deployment's `WellFormed` requires exactly 3 replicas, where no TryPreAccept is tried. It
blocks step 3 of `notes/gryff-general-plan.md` (N = 4, 5).

## Fix

Not on a branch. Start the scan at `e.ExecedUpTo[q] + 1` (F3 of
`gryff-epaxos-trypreaccept-crash/fork-fixes.patch`).

## Notes

Found 2026-12-02 by helper h74 of track i76, by the schedule explorer on our fork (`TestGExplore`: 137
of 1000 runs at N = 5, 78 at N = 4), then by the deterministic test on the fork and on upstream. The
dsverify lab's Gryff review lists it (its G7) from a stress run of its own fork; the fork we verify
does not carry the fix.

---
upstream: none
checked: 2026-12-02
links: []
blocks-proof: no
---
# gryff: a replica that refuses a recovery's TryPreAccept because it has a newer write crashes

With four or five replicas, a replica that receives a recovery's TryPreAccept for an RMW on a key it
has since seen a newer Gryff write for panics with `index out of range [-1]`. Gryff adds a base (the
register value and tag the RMW applies to) to EPaxos's TryPreAccept, and the receiver refuses the
TryPreAccept when its store's tag is newer; the refusal names a conflicting instance that does not
exist.

**Expected:** a refusal should be answered without a conflicting instance (or with the newer base),
and the recovering replica should handle such a refusal.

**Impact:** deployments of 4 or 5 replicas with `-rmwHandler epaxos` (the default), with writes and
RMWs on the same keys, once the TryPreAccept crashes before it are fixed
(`gryff-epaxos-trypreaccept-crash`, `gryff-epaxos-trypreaccept-wrong-buffer`). It is the most frequent
failure the schedule explorer finds after them. Found at `faea8bf` (`master`).

**Reproduction:** `TestGBaseRefusalSeed` in [`issues/gryff-epaxos-trypreaccept-base-refusal/baserefusal_test.go`](gryff-epaxos-trypreaccept-base-refusal/baserefusal_test.go) (`RUN=TestGBaseRefusalSeed` in place of `TestGSeed` below), the explorer's schedule N = 4, seed 1 (`TestGSeed` in
[`issues/gryff-epaxos-trypreaccept-crash/recovery_test.go`](gryff-epaxos-trypreaccept-crash/recovery_test.go)),
against matthelb/gryff@faea8bf with only the crash fixes F1, F2, F3 applied
([`upstream-crash-fixes.patch`](gryff-epaxos-trypreaccept-crash/upstream-crash-fixes.patch)),
go1.26.0 linux/amd64:

```
$ FIXES=F1,F2,F3 GRYFF_N=4 GRYFF_SEED=1 RUN=TestGSeed issues/gryff-epaxos-trypreaccept-crash/run.sh upstream GRYFF_CHECKOUT
--- FAIL: TestGSeed (0.02s)
    zz_recovery_test.go:375: replica 0 panicked in Loop(TryPreAccept 1->0 (2.0)): runtime error: index out of range [-1] (at gryff. epaxosrmwhandler.go:1991)
```

`TestGExplore` with the same fixes: 687 of 1000 runs at N = 4 and 737 at N = 5 end in this panic (861
and 716 with `GRYFF_THRIFTY=1`).

**Cause:** [`handleTryPreAccept`](https://github.com/matthelb/gryff/blob/faea8bf494c472d66f98c3701cd88b7c472c374f/src/gryff/epaxosrmwhandler.go#L1972-L1991)
sets `changed` when its store's tag for the key is newer than the TryPreAccept's base and refuses when
`conflict || changed`. With `changed` alone, `findPreAcceptConflicts` returned `(false, -1, -1)`, and the
refusal reads `e.InstanceSpace[confRep][confInst].Status` at index -1. Behind it, the recovering
replica's [`handleTryPreAcceptReply`](https://github.com/matthelb/gryff/blob/faea8bf494c472d66f98c3701cd88b7c472c374f/src/gryff/epaxosrmwhandler.go#L2101)
indexes `possibleQuorum[tpar.ConflictReplica]` with the same -1.

## Proof

no: dead at N = 3. Restoring the optimized fast quorum needs a rule for a TryPreAccept refused for a
newer base (`notes/epaxos-optimized-quorum-plan.md`). Our candidate (F7: no conflicting instance in the
refusal; F9: the recovering replica restarts phase 1) is safe only where no instance commits on the
fast path (our fork at N = 4, 5 since G18); with the fast path restored it must be argued from Gryff's
base rule, or the TryPreAccept replaced (the plan's EPaxos* route).

## Fix

Not on a branch. F7 and F9 of `gryff-epaxos-trypreaccept-crash/fixes.py` stop the crashes; whether
restarting phase 1 is the right reaction to a newer base is the open design question above.

## Notes

Found 2026-12-02 by helper h74 of track i76 (`notes/gryff-general-plan.md`, step 0), as a nonissue
behind the earlier crashes; reproduced on upstream with the crash fixes alone and moved here
2026-12-02 by helper h91 (`notes/epaxos-optimized-quorum-plan.md`).

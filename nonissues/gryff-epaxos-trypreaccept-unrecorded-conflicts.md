---
upstream: none
checked: 2026-12-02
links: []
blocks-proof: no
---
# gryff: a replica that pre-accepts an RMW through a TryPreAccept forgets it when ordering later RMWs

`handleTryPreAccept` (`src/gryff/epaxosrmwhandler.go:2167` in our fork) stores the pre-accepted copy
but never calls `updateConflicts`, which `handlePreAccept` calls for the same step. A later PreAccept of
an interfering RMW at that replica therefore does not list the recovered RMW as a dependency. If the
recovered RMW is committed by a TryPreAccept quorum, a later RMW on the same key can commit through
the replicas that pre-accepted it only that way, and neither RMW depends on the other.

`TestGTryPreAcceptRecordsConflicts` (`../issues/gryff-epaxos-trypreaccept-crash/recovery_test.go`, N =
5, deterministic) shows it with every other fix applied. One replica executes the second CAS (old
value 7) first and it fails there, while the others execute it after the first (`0 -> 7`) and it
succeeds. The register diverges (8 at replica 0, 0 at replica 2):

```
$ FIXES=F1,F2,F3,F4,F5,F6,F7,F9,F10 RUN=TestGTryPreAcceptRecordsConflicts ../issues/gryff-epaxos-trypreaccept-crash/run.sh fixed
    zz_recovery_test.go:415: divergent execution: key 1: replica 0 executed [{1 7 {0 0 1} 0 0} {1 8 {0 0 2} 3 0}], replica 2 executed [{1 0 {0 0 1} 3 0}]
    zz_recovery_test.go:417: interfering committed instances 0.0 {cmds [{6 1 7 0}] ...} and 3.0 {cmds [{6 1 8 7}] ...}: neither is in the other's deps
```

The explorer, with F11 left out, found it in 3 of 3000 runs at N = 5 (seed 1943).

**Why not an issue:** it is reachable only once a TryPreAccept is delivered, behind
[`gryff-epaxos-trypreaccept-crash`](../issues/gryff-epaxos-trypreaccept-crash.md).

**Upstream with the crash fixes alone (2026-12-02, helper h91):** not reproduced separately. On
upstream `faea8bf` with the crash fixes (F1-F3), the explorer reaches the TryPreAccept path, but its
agreement and dependency failures cannot be attributed to this defect: upstream fails them in 16-40%
of runs with TryPreAccept disabled altogether (`NOTPA`), through its other recovery bugs (the lab's
G-fixes). On our fork, which carries those, the crash fixes plus the fixes of the crashes behind them
(F2, F5, F7, F9, F10) are needed before an explorer run gets this far
(`notes/epaxos-optimized-quorum-plan.md`, §3, the cascade tables).

## Proof

no: dead at N = 3. F11 of `../issues/gryff-epaxos-trypreaccept-crash/fork-fixes.patch` is needed before
step 3 of `notes/gryff-general-plan.md`. The recovering replica's own local pre-accept in
`handlePrepareReply` does not record its copy either. No run reached harm from that with F11, but
step 3's invariant must say which replicas record a recovered command.

## Notes

Upstream's EPaxos package has the same `handleTryPreAccept`, without `updateConflicts`
(`src/epaxos/epaxos.go:1749-1798` at `faea8bf`), as well as the lower-ballot fall-through and the scan
from `ExecedUpTo`. Found 2026-12-02 by helper h74 of track i76 (plan step 0), tracing seed 1943.

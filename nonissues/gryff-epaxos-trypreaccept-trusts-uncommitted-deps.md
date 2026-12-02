---
upstream: none
checked: 2026-12-02
links: []
blocks-proof: no
---
# gryff: a TryPreAccept is accepted on the strength of a dependency that a later recovery drops

`findPreAcceptConflicts` (`src/gryff/epaxosrmwhandler.go:2233` in our fork) skips any interfering
instance whose dependencies already include the instance being recovered (`inst.Deps[replica] >=
instance`, `:2261`). It does so whatever that instance's status. An instance that is only accepted
(not committed) can still have its value replaced by a recovery that does not see the accepted copies.
At N = 5, the leader and one replica may accept at ballot 0 while a majority of the other three has
the leader's original pre-accepted attributes. If that recovery commits the original attributes,
the dependency the TryPreAccept relied on is gone. Both commands commit, neither depending on the
other.

Our schedule explorer reached it once every other fix of `fork-fixes.patch` was applied (F1-F11): 6 of
20000 runs at N = 5, 500 steps (`FIXES=F1,F2,F3,F4,F5,F6,F7,F9,F10,F11 GRYFF_N=5 GRYFF_SEED=501018
GRYFF_STEPS=500 RUN=TestGSeed GRYFF_TRACE=1 ../issues/gryff-epaxos-trypreaccept-crash/run.sh fixed`).
In the traced run, RMW 3.0 was accepted at ballot 0 by replicas 3 and 4 with a dependency on 0.0.
Replica 3 then answered OK to a TryPreAccept of 0.0 without a dependency on 3.0. A later recovery of
3.0, from replicas 0, 1 and 2, committed 3.0's original attributes without the dependency.

**Why not an issue:** it is reachable only once a TryPreAccept is delivered, behind
[`gryff-epaxos-trypreaccept-crash`](../issues/gryff-epaxos-trypreaccept-crash.md), and after five other
fixes.

**Upstream with the crash fixes alone (2026-12-02, helper h91):** not reproduced separately. On
upstream `faea8bf` with the crash fixes (F1-F3), the explorer reaches the TryPreAccept path, but its
agreement and dependency failures cannot be attributed to this defect: upstream fails them in 16-40%
of runs with TryPreAccept disabled altogether (`NOTPA`), through its other recovery bugs (the lab's
G-fixes). On our fork, which carries those, the crash fixes plus the fixes of the crashes behind them
(F2, F5, F7, F9, F10) are needed before an explorer run gets this far
(`notes/epaxos-optimized-quorum-plan.md`, §3, the cascade tables).

## Proof

no: dead at N = 3. It needs a protocol decision before step 3 of `notes/gryff-general-plan.md`.
`fork-fixes.patch`'s F12 (trust the dependency only of a committed instance) stops seed 501018. It
is a candidate, not a proved rule: with F1-F12, 4 of 20000 runs of the same sweep still violate
dependencies (seed 508527, not traced). The plan recommends never taking the TryPreAccept branch
(`fixes.py`'s NOTPA) over patching it further.

## Notes

The upstream EPaxos package has the same check (`src/epaxos/epaxos.go`, `findPreAcceptConflicts`).
That this subtle part of EPaxos's recovery fails here matches what the recovery literature found
(Sutra 2020 for the ballots, which the fork's G16 fixes). Found 2026-12-02 by helper h74 of track i76
(plan step 0).

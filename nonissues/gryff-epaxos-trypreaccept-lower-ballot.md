---
upstream: none
checked: 2026-12-02
links: []
blocks-proof: no
---
# gryff: a replica that refuses a TryPreAccept for its lower ballot pre-accepts it anyway

`handleTryPreAccept` (`src/gryff/epaxosrmwhandler.go:2167` in our fork) answers a TryPreAccept whose
ballot is below its copy's with a refusal, and then does not return. It goes on to the conflict check
and, if there is no conflict, overwrites the copy (command, attributes, ballot) with the
lower-ballot proposal and answers OK as well. A replica that promised a higher ballot to a later
recovery thus adopts an older recovery's value, which breaks Paxos's promise. The same function reads
`inst.ballot` for its replies even when the instance is nil (the lab's G8).

In our schedule explorer at N = 5, with every other fix of `fork-fixes.patch` applied (`FIXES`
without F5), 1 of 3000 runs committed two interfering CASes on one key, neither depending on the
other. That is the dependency invariant that orders their execution
(`FIXES=F1,F2,F3,F4,F6,F7,F9,F10,F11 GRYFF_N=5 GRYFF_SEED=2749 RUN=TestGSeed
../issues/gryff-epaxos-trypreaccept-crash/run.sh fixed`).

**Why not an issue:** it is reachable only once a TryPreAccept is delivered, behind
[`gryff-epaxos-trypreaccept-crash`](../issues/gryff-epaxos-trypreaccept-crash.md). The trace was not
minimized to this one cause: the run fails with F5 left out and passes with it.

## Proof

no: dead at N = 3 (no TryPreAccept). F5 of `../issues/gryff-epaxos-trypreaccept-crash/fork-fixes.patch`
(return after the refusal; replies carry the message's ballot) is needed before step 3 of
`notes/gryff-general-plan.md`.

## Notes

The lab's Gryff review lists both by reading ("`handleTryPreAccept` goes on after refusing a lower
ballot", G8). Found again 2026-12-02 by helper h74 of track i76.

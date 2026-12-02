---
upstream: none
checked: 2026-12-02
links: []
blocks-proof: no
---
# gryff: a TryPreAccept refused for a newer base crashes the refusing replica, or the recovering one

Gryff adds a base (value and tag) to EPaxos's TryPreAccept. `handleTryPreAccept` refuses a TryPreAccept
when its own store has a newer tag for the key (`changed`), even when it finds no conflicting
instance. `findPreAcceptConflicts` then returns no instance, `(-1, -1)`. The refusal reads
`e.InstanceSpace[confRep][confInst].Status` (`src/gryff/epaxosrmwhandler.go:2203`, index -1: the
refusing replica panics). If that is avoided, the recovering replica's `handleTryPreAcceptReply`
indexes `possibleQuorum[tpar.ConflictReplica]` with -1 (`:2320`) and panics. In our schedule
explorer, with every other fix applied, leaving out F7 crashed 420 of 3000 runs at N = 4 and 648 at
N = 5. Leaving out F9 crashed 249 and 358 (`FIXES=F1,F2,F3,F4,F5,F6,F9,F10,F11 GRYFF_N=4
GRYFF_SEED=1 RUN=TestGSeed ../issues/gryff-epaxos-trypreaccept-crash/run.sh fixed`, and the same with
`F7` for `F9`). It needs a Gryff write (an overwrite) that reaches some replicas between an RMW's
PreAccept and its recovery.

**Why not an issue:** it is reachable only once a TryPreAccept is delivered, behind
[`gryff-epaxos-trypreaccept-crash`](../issues/gryff-epaxos-trypreaccept-crash.md).

## Proof

no: dead at N = 3. F7 and F9 of `../issues/gryff-epaxos-trypreaccept-crash/fork-fixes.patch` are needed
before step 3 of `notes/gryff-general-plan.md`. F9 treats a refusal for a newer base as the end of
the TryPreAccept round and restarts phase 1 at the recovery's ballot. That is our choice, safe at
N = 4, 5 only because no instance commits on the fast path there (the plan, step 0). Step 3's
proof must confirm it, or replace it with the base-aware rule Gryff intends.

## Notes

Found 2026-12-02 by helper h74 of track i76 (plan step 0).

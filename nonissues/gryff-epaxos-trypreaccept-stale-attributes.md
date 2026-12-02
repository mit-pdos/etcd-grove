---
upstream: none
checked: 2026-12-02
links: []
blocks-proof: no
---
# gryff: a recovery's TryPreAccept proposes one value and then commits another

When a recovery tries to pre-accept its candidate (the TryPreAccept branch of `handlePrepareReply`,
`src/gryff/epaxosrmwhandler.go:2111-2142`) and the recovering replica's own copy conflicts, it keeps
its own copy and sends that copy's command and attributes in the TryPreAccept (`inst.Cmds, inst.Seq,
inst.Deps, inst.Base`), not the candidate's. When enough replicas answer OK,
`handleTryPreAcceptReply` accepts and commits the candidate (`ir`). That value was never checked for
conflicts at the replicas that answered. The command then commits without a dependency it needs.

In our schedule explorer at N = 5, with every other fix of `fork-fixes.patch` applied (`FIXES` without
F10), 10 of 5000 runs committed two interfering CASes on one key, neither depending on the other
(`FIXES=F1,F2,F3,F4,F5,F6,F7,F9,F11 GRYFF_N=5 GRYFF_SEED=831 RUN=TestGSeed GRYFF_TRACE=1
../issues/gryff-epaxos-trypreaccept-crash/run.sh fixed`). Without that ordering, replicas can apply
them in different orders, and a CAS can succeed at one replica and fail at another. Another 6 runs
crashed restarting phase 1 with an empty command (`startPhase1`, `cmds[0]`), from a TryPreAccept that
carried the recovering replica's empty copy.

**Why not an issue:** it is reachable only once a TryPreAccept is delivered, behind
[`gryff-epaxos-trypreaccept-crash`](../issues/gryff-epaxos-trypreaccept-crash.md). The code is
EPaxos's own recovery: upstream's EPaxos package has the same line (`src/epaxos/epaxos.go:1726` at
`faea8bf`).

## Proof

no: dead at N = 3. F10 of `../issues/gryff-epaxos-trypreaccept-crash/fork-fixes.patch` (send the
candidate) is needed before step 3 of `notes/gryff-general-plan.md`.

## Notes

Found 2026-12-02 by helper h74 of track i76 (plan step 0), tracing seed 831.

---
upstream: none
checked: 2026-12-02
links: []
blocks-proof: no
---
# gryff: with thrifty replicas at five replicas, no recovery of an RMW's fast path is both linearizable and tolerant of two crashes

With five thrifty replicas (Gryff's NSDI'20 configuration: the optimized fast quorum, 3 of 5), a
recovery of an RMW whose leader crashed can face two runs it cannot tell apart: in one the leader
committed the RMW on the fast path with its own (old) base, in the other a write completed before
the RMW was invoked and the old base is stale. Whatever the recovery decides is wrong in one of
them: it breaks Agreement on the RMW, or it commits a CAS against a value older than a completed
write (the client is told the CAS succeeded, the register never shows it). Only a recovery that may
wait forever with two replicas down avoids both.

The two runs (replicas p1..p5, RMW r at p1, base (v0, t0); p1 and p3 crash in both; the recovery's
quorum is p2, p4, p5):
1. a write w' is under way at p4 and p5 (t1 > t0); r's PreAccept reaches p2 and p3, both at t0: p1
   commits r on the fast path with base t0;
2. a write w completed at p3, p4, p5 (t1) before r was invoked; r's PreAccept reaches p2 (equal
   reply) and p3 (newer base): no fast path.

p2 pre-accepted r with base t0, p4 and p5 never saw r and hold t1, in both. Run 1 forces the recovery
to commit base t0 (Agreement), run 2 forbids it (linearizability). The argument is protocol-level:
it needs only the leader-local initial base (`startPhase1`), writes completing at a majority
(`gryffcommon/coordinator.go`), a fast quorum of 3 and a recovery that ends with 3 replies. It holds
whenever `f + e - 1 >= floor(n/2) + 1` (e = n minus the fast quorum), i.e. for every n = 2f + 1 >= 5
with Gryff's optimized quorum, and never at 3 or 4 replicas, where that quorum is n - 1.
`notes/epaxos-optimized-quorum-plan.md` §9 gives the runs in full, the matching safety argument for
fast quorum n - 1, and the options.

**Why not an issue:** found by reasoning, no Go test. Upstream's recovery (TryPreAccept) is broken
before reaching this point (`issues/gryff-epaxos-trypreaccept-*`); with the TryPreAccept fixes, its
refusal of a newer base (fixes F7/F9 of `issues/gryff-epaxos-trypreaccept-crash/fixes.py`) restarts
Phase 1 with a fresh base, which takes run 2's side and breaks run 1's Agreement. A scenario test of
the two runs belongs with an EPaxos* recovery in the gryff fork (plan §9.5). On upstream itself
(no fix) the two runs are replayed deterministically by `TestGFiveThriftyRecoveryStalls`
(`../issues/gryff-epaxos-thrifty-two-crashes-stall.md`): the survivors' states are identical, and
the recovery stalls at its Prepare in both (thrifty sends it to a crashed replica forever), so
upstream never faces the choice; with the Prepare forced through, F1-F3, F7 and F9, it re-proposes
the RMW in another instance and commits it with base t0 in both runs (the Accept carries no base), not as predicted above.

## Proof

no: our deployment runs 3 replicas, not thrifty, and `gryff_robust` is at N = 3, where the fast
quorum is n - 1 and the base is recoverable (plan §9.2). It decides gryff's N = 5 fast quorum for G2:
4 of 5 (e = 1), or a change to Gryff's protocol (plan §9.4).

## Notes

Found 2026-12-02 by helper h103 of track i76, designing milestone G0's base (plan §7.4, Γ4).

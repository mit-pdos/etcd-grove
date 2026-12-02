---
upstream: none
checked: 2026-12-02
links: []
blocks-proof: no
---
# gryff: at five replicas, the optimized fast quorum makes RMWs either non-linearizable or blocked by two crashes

With five replicas and the fast quorum Gryff's experiments use (3 of 5), no recovery of a read-modify-write
(RMW, e.g. compare-and-swap) can be both linearizable and live with two replicas down: in some runs a
recovered CAS is reported as succeeded against a value older than a write that had already completed,
and its result never appears in the register; avoiding that means waiting forever. The published code
(`faea8bf`) takes the second branch: after two crashes its RMW recovery, and new RMWs, stall; forced past
the stall it panics or silently drops a CAS.

**Filing: held (Upamanyu decides).**

**Expected:** RMWs should be linearizable and complete while at most f of n = 2f + 1 replicas have failed,
as the paper claims: Gryff "implements a linearizable shared object (§2) that tolerates the failure of up
to f out of n = 2f + 1 replicas" (NSDI'20 §4,
[paper](https://www.usenix.org/system/files/nsdi20-paper-burke.pdf)) and its App. B.4 proves "rmw
wait-freedom with high probability" under partial synchrony (Theorem B.5), for the configuration its
experiments use ("All of our experiments use the thrifty optimization", §6.1).

**Background, for a reader who knows Paxos.** Gryff runs reads and writes as an ABD shared register (a
write completes once a majority stores its value, tagged by a *carstamp*), outside consensus, and orders
only RMWs through EPaxos. An RMW is applied to a *base*: the newest value its leader saw when it
proposed it. For linearizability, an RMW's base must reflect every write that completed before the RMW
was invoked (App. B's Property B.1: for every majority, the base is at least the minimum store at
invocation). EPaxos commits on a *fast path* when a fast quorum reports the leader's own attributes, and a
recovery after the leader's crash must find any value that may have been fast-committed. With n = 5 and
the optimized fast quorum F + ⌊(F+1)/2⌋ = 3 (thrifty), a recovery that hears only 3 replicas cannot tell
these two runs apart (replicas p1..p5; RMW r at p1 with base (v0, t0); p1 and p3 crash; the recovery's
quorum is p2, p4, p5):
1. a write w′ (carstamp t1 > t0) is under way at p4 and p5; r's PreAccept reaches p2 and p3, both at t0;
   p1 commits r on the fast path with base t0 (and the outcome may have leaked: p1 applied it and a read
   answered by p1, p2, p3 returned it before p1, p3 crashed);
2. a write w completed at p3, p4, p5 (t1) before r was invoked; r's PreAccept reaches p2 (equal reply) and
   p3 (newer base): no fast path.

p2 pre-accepted r with base t0; p4 and p5 never saw r and hold t1, in both runs. Run 1 forces the
recovery to commit base t0 (Agreement, and the leaked read), run 2 forbids it (base t0 misses the
completed w: a CAS on v0 is reported as succeeded, and never visible). Carstamps, timing and thrifty
sending do not separate the runs, and App. B's own wait-freedom assumptions force a decision from {p2,
p4, p5}. The argument holds whenever f + e − 1 ≥ ⌊n/2⌋ + 1 (e = n − fast quorum), i.e. for n = 5 with
the 3-of-5 quorum (and every larger n = 2f + 1 with Gryff's optimized quorum), never at n = 3 or 4,
where that quorum is n − 1.

**The paper's claims it contradicts:**
- §4's "linearizable … tolerates the failure of up to f out of n = 2f + 1 replicas", at f = 2;
- App. B.4's rmw wait-freedom (Theorem B.5);
- App. B.3's Lemma B.11 (the proof of Property B.1), case 1.3 ("rmw commits with optimized EPaxos") and
  its step 2.3.2 ("the recovery procedures exit directly to the Accept phase only if rmw has previously
  been pre-accepted by a majority"), via the EPaxos TR's Theorem 7 step 2.2.2. That premise holds (at
  n = 5 the TR finds F + 1 = 3 pre-acceptors, the leader counted), but B.11 reads it as "the base bounds
  that majority's stores", true for a PreAccept (which merges the replica's store) and not for the
  optimized recovery's TentativePreAccept, whose base handling App. B.2 leaves open ("To support
  optimized EPaxos, similar changes must be made to the optimized recovery protocol"). Accepting it
  regardless of the store breaks B.11 at 1.3.2.2 → 2.3.2 in run 2; refusing a newer store (what the
  upstream code's TryPreAccept fixes would do) breaks the TR's Theorem 6 (a fast commit is recovered) in
  run 1.

**Impact:** the paper's 5-replica experiments ran this configuration (`experiments/nsdi20/*-5.json`,
`server_thrifty: true`). The fix below (fast quorum 4 of 5) lengthens the RMW fast path. Estimated
(coordinator-E, from the paper's Table 5 RTTs; not measured): per region CA/OR/JP +15–28%, VA/IR +2–3%,
median RMW latency about 215 → 243 ms. A rerun with `fastPathQuorum` = 4 would measure it. Three- and
four-replica deployments are unaffected (their optimized quorum is n − 1), and so is EPaxos itself (no
base). The upstream server's `-thrifty` flag is off by default; `-rmwHandler epaxos` is the default.

**Reproduction:** `TestGFiveThriftyRecoveryStalls` and `TestGFiveThriftyOneCrash` in
[`issues/gryff-epaxos-five-replicas-fast-quorum-rmw/fivestall_test.go`](gryff-epaxos-five-replicas-fast-quorum-rmw/fivestall_test.go),
with the in-memory cluster of
[`issues/gryff-epaxos-trypreaccept-crash/cluster_test.go`](gryff-epaxos-trypreaccept-crash/cluster_test.go)
(the replicas' own handlers and wire format; the test chooses the order of delivery), against
matthelb/gryff@faea8bf with **no fix applied** (the TryPreAccept crash fixes F1, F2, F3 change
nothing: recovery never reaches TryPreAccept), go1.26.0 linux/amd64. The first test is the two runs
of `notes/epaxos-optimized-quorum-plan.md` §9.3 (an RMW at replica 0 fast-committed with 1 and 2
while a write is at 3 and 4; or a write completed at 2, 3, 4 before it), then replicas 0 and 2 crash,
replica 1 recovers the RMW ten times and replica 3 proposes a new RMW:

```
$ GRYFF_THRIFTY=1 RUN=TestGFiveThrifty issues/gryff-epaxos-trypreaccept-crash/run.sh upstream GRYFF_CHECKOUT
--- FAIL: TestGFiveThriftyRecoveryStalls (0.04s)
    --- FAIL: TestGFiveThriftyRecoveryStalls/i-fast-commit (0.03s)
        zz_fivestall_test.go:125: 10 recoveries of r at replica 1: 10 Prepares reached a live replica, 0 TryPreAccepts, 0 Accepts sent
        zz_fivestall_test.go:144: replicas 1, 3, 4 are up, every message delivered, 10 recoveries each: instances 0.0 3.0 committed at none of them:
    --- FAIL: TestGFiveThriftyRecoveryStalls/ii-completed-write (0.01s)
        zz_fivestall_test.go:125: 10 recoveries of r at replica 1: 10 Prepares reached a live replica, 0 TryPreAccepts, 0 Accepts sent
        zz_fivestall_test.go:144: replicas 1, 3, 4 are up, every message delivered, 10 recoveries each: instances 0.0 3.0 committed at none of them:
--- FAIL: TestGFiveThriftyOneCrash (0.00s)
    zz_fivestall_test.go:207: replicas 1-4 are up, every message delivered, 10 recoveries: 3.0 committed at none of them:
```

(`GRYFF_CHECKOUT` is a GOPATH-layout checkout of matthelb/gryff at `faea8bf`; `run.sh` overlays the
test files without changing it.)

The test replays the two runs above deterministically on upstream; the survivors' states are identical
(the test checks it), so upstream never faces the choice: its recovery stalls first.

**Cause:** with `Thrifty`,
[`bcastPreAccept`](https://github.com/matthelb/gryff/blob/faea8bf494c472d66f98c3701cd88b7c472c374f/src/gryff/epaxosrmwhandler.go#L635-L652)
(and `bcastAccept`) send to the first N/2 peers of `PreferredPeerOrder`, and
[`bcastPrepare`](https://github.com/matthelb/gryff/blob/faea8bf494c472d66f98c3701cd88b7c472c374f/src/gryff/epaxosrmwhandler.go#L599-L616)
to the next N/2 replicas by id, skipping only peers not marked `Alive`; but `Alive[q]` is only ever
set to true
([`genericsmr.go`](https://github.com/matthelb/gryff/blob/faea8bf494c472d66f98c3701cd88b7c472c374f/src/genericsmr/genericsmr.go#L281)),
never cleared when a peer's connection breaks (`replicaListener` just returns). The leader needs N/2
replies (`handlePreAcceptReply`'s slow path; the recovery's
[`prepareOKs < e.R.N/2`](https://github.com/matthelb/gryff/blob/faea8bf494c472d66f98c3701cd88b7c472c374f/src/gryff/epaxosrmwhandler.go#L1885)),
gets N/2 - 1, and no code path sends to another replica (a comment there says to "take the slow path if messages are slow to arrive", not done); the executor's periodic recovery resends the same Prepare to the same two replicas.

**If forced past the stall** (`TestGFiveThriftyRecoveryAliveAware` clears the survivors' `Alive` flags,
not upstream behaviour): recovery takes the TryPreAccept branch
([`:1905`](https://github.com/matthelb/gryff/blob/faea8bf494c472d66f98c3701cd88b7c472c374f/src/gryff/epaxosrmwhandler.go#L1905)); unfixed, replicas 3 and 4 panic on its type (`gryff-epaxos-trypreaccept-crash`);
with fixes F1-F3 they panic refusing it for their newer base (`:1991`,
`gryff-epaxos-trypreaccept-base-refusal`); with F7 and F9 as well, replica 1 re-proposes the RMW as a
new instance (1.0; 0.0 stays undecided) that 3 and 4 commit and execute with base (0, t0) in both runs
(the Accept carries no base): the CAS computes success and its write is dropped as older than the
stored (1001, t1).

## Proof

no: our deployment runs 2 or 3 replicas and is not thrifty (`gryffnet.go` sends to every peer);
`gryff_robust` is at N ≤ 3, where the fast quorum is n − 1 and the base is recoverable
(`notes/epaxos-optimized-quorum-plan.md` §9.2). The finding fixed gryff's N = 5 fast quorum for our
fork's EPaxos* recovery (G0): 4 of 5 (Upamanyu, 2026-12-02).

## Fix

At n = 5, use the basic fast quorum 2F = 4 of 5 (the EPaxos paper's basic recovery, which the Gryff
paper's proof covers); n = 3 and 4 keep the optimized quorum (n − 1 there). Our fork adopts it. For the
stall: send PreAccept, Accept and Prepare to every peer and count the first replies (non-thrifty), or
resend to other peers when the chosen ones do not answer, or clear `Alive[q]` when q's connection breaks.
Not on a branch.

## Notes

The impossibility was found 2026-12-02 by helper h103 of track i76 (designing milestone G0's base,
plan §9.1-9.5), the upstream reproduction by helper h131. An independent review (helper h132, who did
not write the argument; it read the paper with its appendix, the EPaxos TR's Theorem 7 and the EPaxos*
paper first): **sound with caveats**, none changing the fix: run 1 needs the leak above to make "any
recovery" airtight (added here); the argument assumes Gryff's register protocol, apply-on-commit,
execution from the committed base and recoveries deciding from n − f replies (one more escape: apply
an RMW only once its commit is stored at a majority, as costly as the slow path); Property (B) is
App. B's B.1. Full review: [`gryff-epaxos-five-replicas-fast-quorum-rmw/review.md`](gryff-epaxos-five-replicas-fast-quorum-rmw/review.md). Plan:
`notes/epaxos-optimized-quorum-plan.md` §9 and §9.6. This entry merges the former
`nonissues/gryff-epaxos-thrifty-five-replicas-base-unrecoverable.md` (the argument) and
`issues/gryff-epaxos-thrifty-two-crashes-stall.md` (the stall and its test).

Earlier notes on the stall: Found 2026-12-02 by helper h131 of track i76, writing a deterministic test of plan §9.3's two runs
against upstream: upstream never reaches the dilemma §9.3 describes, because its recovery stops at
the Prepare in both runs (the survivors' states are identical, the test checks it). With the Prepare
forced to reach 3 and 4 (`TestGFiveThriftyRecoveryAliveAware`, which clears the survivors' `Alive`
flags itself, not upstream behavior), recovery takes the TryPreAccept branch (`preAcceptCount` 1 >=
(N/2+1)/2,
[`:1905`](https://github.com/matthelb/gryff/blob/faea8bf494c472d66f98c3701cd88b7c472c374f/src/gryff/epaxosrmwhandler.go#L1905))
with replica 1's copy (base t0): unfixed, 3 and 4 die on its type (`gryff-epaxos-trypreaccept-crash`);
with F1, F2, F3 they die refusing it for their newer base (`:1991`,
`gryff-epaxos-trypreaccept-base-refusal`); with F7, F9 as well, replica 1 restarts phase 1, which
upstream's `startPhase1` does in its own row (instance 1.0, not 0.0, which stays undecided), and 3
and 4 commit and execute that copy with base (0, t0) (the Accept carries no base: `bcastAccept`
never sets `ea.Base`, the lab's G3), in both runs: the CAS computes success and its overwrite is
dropped as older than the stored (1001, t1).

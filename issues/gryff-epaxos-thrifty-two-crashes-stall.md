---
upstream: none
checked: 2026-12-02
links: []
blocks-proof: no
---
# gryff: with thrifty replicas, a crashed replica blocks forever the RMWs (and their recovery) of the replicas that send to it

With thrifty replicas (Gryff's NSDI'20 configuration) and five replicas, an RMW never completes, and
its recovery never decides it, when one of the two replicas its leader sends to has crashed, although
a majority is up and every message between live replicas is delivered. A thrifty replica sends each
PreAccept to two fixed peers and each recovery Prepare to the next two replicas by id, and never
notices that a peer is gone, so it waits forever for the second reply. With replica 0 down, the RMWs
of replicas 3 and 4 block; with replicas 0 and 2 down, those of every survivor, and an RMW that
replica 0 committed (or not) just before crashing is never decided.

**Filing: held (Upamanyu decides).**

**Expected:** an RMW should complete, and a pending one be recovered, while at most f of n = 2f + 1
replicas have failed, as the paper states ("tolerates the failure of up to f out of n = 2f + 1
replicas", NSDI'20 §4), for the configuration its experiments use ("All of our experiments use the
thrifty optimization", §6.1).

**Impact:** deployments run with `-thrifty` (every NSDI'20 experiment configuration,
`experiments/nsdi20/*.json`: `server_thrifty: true`) and `-rmwHandler epaxos` (the
default): after one replica crash, the RMWs proposed at the replicas whose first two preferred peers
include it block, and so do the RMWs that depend on them; reads and writes, which do not go through
EPaxos, are unaffected. Not the default server flag (`-thrifty` is off by default). Found at
`faea8bf` (`master`).

**Reproduction:** `TestGFiveThriftyRecoveryStalls` and `TestGFiveThriftyOneCrash` in
[`issues/gryff-epaxos-thrifty-two-crashes-stall/fivestall_test.go`](gryff-epaxos-thrifty-two-crashes-stall/fivestall_test.go),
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

## Proof

no: liveness only, and our deployment (`gryffnet.go`) is not thrifty: it sends to every peer.
`gryff_robust` states safety, which a stall does not break. A restored optimized fast quorum (thrifty
fast path, `notes/epaxos-optimized-quorum-plan.md` §3.1) must keep sending to all peers (or fall back
to them), or this stall comes with it.

## Fix

Not on a branch. Either send PreAccept, Accept and Prepare to every peer and count the first N/2
replies (what non-thrifty does), or resend to the remaining peers when the chosen ones do not answer
in time, or clear `Alive[q]` when the connection to q breaks.

## Notes

Found 2026-12-02 by helper h131 of track i76, writing a deterministic test of plan §9.3's two runs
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

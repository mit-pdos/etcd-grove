---
upstream: none
checked: 2026-12-02
links: []
blocks-proof: no
---

# epaxos: a committed command that depends on an instance only a stopped replica knew is never executed

The executor (`examples/dsverify/epaxos-star/epaxos/epaxos.go`, `executeCommands`, l. 491) scans each
replica `q`'s instances from `ExecedUpTo[q] + 1` up to `crtInstance[q]` only, and starts a recovery
only for an instance in that range that is missing or not yet committed (l. 502). `crtInstance[q]` is
raised when this replica receives a PreAccept, Accept or Commit for one of `q`'s instances
(l. 1029-1030, 1224-1225, 1325-1326) or recovers one (l. 1630), never by the dependencies of a
command it commits.

So suppose replica `q` proposes instance `(q, k)`, its PreAccept reaches only some replicas, and `q`
then stops for good. A conflicting command proposed elsewhere picks up `(q, k)` among its dependencies
at a replica that saw the PreAccept, and commits. At a replica `p` that never heard of `(q, k)`,
`crtInstance[q] < k`: the executor never looks at `(q, k)`, never recovers it, and the committed
command that depends on it waits for it forever. Its client is never answered. Nothing executes out of
order and no replica diverges: this is liveness only.

The fix the lab's patch series carried (E5, `notes/epaxos-optimized-quorum-plan.md` §8.1: "committed
deps raise `crtInstance`") was dropped from the fork, because the deployment test does not need it.

**Measured** with the fault explorer (`epaxos/star_explore_faults_test.go`, crash-stop of up to f
replicas with no restart, knob `XNOE5` turning off the harness's E5 at heal): 4 stuck runs in 2,000 at
N = 3 and 6 in 10,000 at N = 5 (the M0 review: 14 in 5,000 at N = 3, 2 in 5,000 at N = 5); 0 with E5.
The verified `examples/dsverify/epaxos` copy has the same executor loop (l. 449), and so, by the copy's
provenance, does upstream swiftpaxos.

**Why not an issue:** liveness only; the evidence is a randomized explorer of this repository's fork,
with no failing test at an upstream commit. Filing research-system write-ups upstream is held
(coordinator-E, #76 7358214089).

## Proof

no: EPaxos*'s top level states `Robust`, a safety statement (no stuck thread, no panic): a client
waiting forever for a reply is not a stuck thread (as kvraft's and kvsimple's statements say). Upamanyu
decided E5 stays out of the fork for M3's statement (#76 7358214089, on 7342767162's caveat 2).

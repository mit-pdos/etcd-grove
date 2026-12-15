---
upstream: none
checked: 2026-12-15
links: []
blocks-proof: no
---

# checkNewSuccessor: a vnode whose known successors are all dead keeps the last one forever

When every successor a vnode knows of is dead, `checkNewSuccessor` keeps the last one ("Don't
eliminate the last successor we know of") and returns `All known successors dead!` every round. The
vnode has no other way back into the ring (its fingers, its predecessor and the host it joined
through are not consulted), so it stays cut off after the network and the other nodes have recovered;
and a host whose join needs a lookup through it cannot join.

**Why not an issue:** Chord's design assumes it away: a successor list of r entries is meant to
outlast any run of r failures in a row (Stoica et al., SIGCOMM 2001, the successor-list analysis,
with independent failures). Calls that time out make it likely: each drops a live successor, so lists shrink before a
real crash empties them. A liveness limitation, found by randomized fault injection.

## Proof

no: liveness.

## Notes

Seen in the stabilization experiment `TestStabilizeAfterChaos`
(`examples/dsverify/chord/stabilize_test.go`, `CHORD_STAB=1`) with 1 or 2 successors per vnode: runs
ended with vnodes whose first successor is a vnode of a host that crashed and could not rejoin, and
with hosts that could not rejoin after the faults stopped. A fallback when the list runs out (rejoin
through any vnode the vnode knows, a finger or the predecessor) would let it recover.

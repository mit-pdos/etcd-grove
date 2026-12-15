---
upstream: none
checked: 2026-12-15
links: []
blocks-proof: no
---

# Stabilization: after call failures and crashes, the ring can settle into a loop that winds around twice

After a period in which calls fail (as timed-out calls do) and nodes crash and restart, the ring can
settle into a state in which every vnode's successor is a live vnode, every successor's predecessor
agrees, and yet following successors goes around the identifier space twice before coming back: two
interleaved rings. Stabilization only compares a vnode with its successor and its successor's
predecessor, so it sees nothing to fix, and most lookups are wrong from then on (43 of 50 in the run
below), with no fault left.

**Why not an issue:** a liveness limitation of Chord's stabilization protocol, known in the
literature (Liben-Nowell, Balakrishnan, Karger, "Analysis of the evolution of peer-to-peer systems",
PODC 2002: "loopy" networks, which stabilization does not repair; Zave, "Reasoning about identifier
spaces: how to make Chord correct", IEEE TSE 2017, whose invariant excludes them under perfect failure
detection); found only by randomized fault injection, with no deterministic test.

## Proof

no: liveness. `chord_robust` says lookups that answer are well formed, not that they are the key's
true successors.

## Notes

Seen in the stabilization experiment `TestStabilizeAfterChaos`
(`examples/dsverify/chord/stabilize_test.go`, `CHORD_STAB=1`) on the fork, with go-chord's defaults (8
vnodes and 8 successors per host, 10 hosts) and calls failing half the time during 5 s of crashes and
restarts: 1 run of 20 ended, after 20 s without faults, with all 80 vnodes on one cycle winding twice,
no nil or dead successor. With the fix of `issues/go-chord-rejoin-no-successor.md`, the same split shows as two separate rings:
with the defaults and 90% of calls failing, 1 run of 20 ended with cycles of 78 and 2 vnodes, each
winding once, no nil or dead successor; in a scratch try with 2 successors, 1 of 10, every vnode on a
cycle. Not run at upstream, whose other failures
(`go-chord-rejoin-no-successor`) come first.

Repairing it takes a check that is not local (Liben-Nowell et al. discuss how a node can detect
that the ring it is on is loopy). MIT's
implementation keeps a table of known nodes in id order (`utils/locationtable.C`), which may make
these states rarer but has no such check either.

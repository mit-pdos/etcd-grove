---
upstream: none
checked: 2026-12-15
links: []
blocks-proof: no
---

# Ring.Lookup returns successor lists out of ring order, with repeated vnodes, under churn or call timeouts

With nodes leaving and rejoining, about a third of the answered lookups for several successors
return a list that is not in clockwise order from the key or names the same vnode twice
(`Lookup(8, "k614375")`: one vnode at positions 2 and 3). Without churn, none do.

**Why not an issue:** found by the workload's stress test (`TestStress` in
`examples/dsverify/chord/examples/chordnet`, with churn), not yet a test in go-chord's own harness.
The cause is likely `notifySuccessor`, which overwrites a prefix of the successor list with the
successor's list and keeps the stale tail.

**Without churn (2026-12-15).** The same happens with no node leaving or crashing when calls to
live nodes time out, as the network model of `chord_robust` allows at any time: `TestStress` with
`CHORD_NOCHURN=1` and `CHORD_TIMEOUT_US` (the transport's call timeout, shortened), 20 s, on the
fork after its fixes:

| timeout | nodes | answered | out of order | repeated vnode |
|---|---|---|---|---|
| 1 s (the workload's) | 5, 20, 50 | 9486, 38024, 93463 | 0 | 0 |
| 500 us | 20 | 35662 | 583 | 65 |
| 200 us | 20 | 36713 | 2748 | 209 |
| 200 us | 50 | 93338 | 32866 | 1323 |

A timed-out `Ping` makes `checkNewSuccessor` drop a live successor. Lists then wrap past the key
(`... ba1d3e 160c0d 1c5e10`: more than once around the ring), so the ring itself has lost its order,
the kind of failure Zave describes for the original protocol ("Reasoning about identifier spaces:
how to make Chord correct", 2017), here from transient call failures alone. Clearing the stale tail
in `notifySuccessor` does not help (at 200 us, 50 nodes: 36648 out of order of 93105).

## Proof

no: the workload's check (`LookupOk`) does not ask for order or distinct vnodes, only that each
returned vnode is one of the deployment's. It rules out a churn-free theorem that checks order or
distinctness: both fail in its model, where any call may time out.

## Notes

A user replicating data on a key's successors would place two replicas on one vnode.

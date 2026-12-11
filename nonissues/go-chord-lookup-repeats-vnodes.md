---
upstream: none
checked: 2026-12-11
links: []
blocks-proof: no
---

# Ring.Lookup returns successor lists out of ring order, with repeated vnodes, under churn

With nodes leaving and rejoining, about a third of the answered lookups for several successors
return a list that is not in clockwise order from the key or names the same vnode twice
(`Lookup(8, "k614375")`: one vnode at positions 2 and 3). Without churn, none do.

**Why not an issue:** found by the workload's stress test (`TestStress` in
`examples/dsverify/chord/examples/chordnet`, with churn), not yet a test in go-chord's own harness.
The cause is likely `notifySuccessor`, which overwrites a prefix of the successor list with the
successor's list and keeps the stale tail.

## Proof

no: the workload's check (`LookupOk`) does not ask for order or distinct vnodes, only that each
returned vnode is one of the deployment's.

## Notes

A user replicating data on a key's successors would place two replicas on one vnode.

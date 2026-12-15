---
upstream: none
checked: 2026-12-15
links: []
blocks-proof: yes
---

# Ring.Lookup: when transport calls fail, lookups return successors out of ring order or repeat a vnode

When some calls of the ring's `Transport` fail, as `TCPTransport`'s do when they time out, a lookup
for several successors returns a list that names the same vnode twice or is not in clockwise order
from the key. No node has to leave or fail: a live node that looks dead for one call is enough.

**Expected:** `Lookup(n, key)` returns the vnodes in ring order from the key, each at most once,
as it does when no call fails.

**Impact:** A user that keeps replicas of a key on its successors (`Lookup` is documented as "a key
lookup for up to N successors of a key") may place two replicas on one vnode, or skip the
first successor in favor of a later one. Any deployment over TCP sees call timeouts.

**Reproduction:** `TestLookupSuccessorOrder` in [`issues/go-chord-lookup-repeats-vnodes/lookup_order_test.go`](go-chord-lookup-repeats-vnodes/lookup_order_test.go),
copied into the root of armon/go-chord@725de0d9a646 (2017-01-03, with `go mod init
github.com/armon/go-chord`), go1.27.3: six rings in one process over go-chord's own test transport
(`MultiLocalTrans`, `chord_test.go`) whose `Ping` and `GetPredecessor` fail 30% of the time, then
lookups for 8 successors. It fails within a second in every run; with no failing calls (`fail: 0`)
it passes for its 20 seconds:

```
$ go test -vet=off -run TestLookupSuccessorOrder .
--- FAIL: TestLookupSuccessorOrder
    lookup_order_test.go:99: Lookup(8, "k378") repeats vnode 9119e2d667af4f2be700f07406700056b6a1291b: [...]
$ go test -vet=off -run TestLookupSuccessorOrder .
--- FAIL: TestLookupSuccessorOrder
    lookup_order_test.go:103: Lookup(8, "k1") is not in ring order at 7: [...]
```

**Cause:** The successor list is a fixed-length array updated by position. A failed `GetPredecessor`
and `Ping` make `checkNewSuccessor` drop a live first successor, so lists get shorter; then
[`notifySuccessor`](https://github.com/armon/go-chord/blob/725de0d9a6468d1a6b98ca0ed04781f8cf2f8547/vnode.go#L155-L183)
writes the successor's (shorter) list over positions 1.. and keeps the old entries after it, which may
repeat a copied entry or precede it on the ring. Once lists are disordered, stabilization copies the
disorder from node to node, and lists can wrap the ring more than once.

## Proof

yes: the fork's fix (commit "chord fork: the successor list is an ordered set, as MIT Chord's
location table", `examples/dsverify/chord/{vnode,chord,ring}.go`); the workload's check asks for
ring order from the key and no repeated vnode.

## Fix

Keep the successor list an ordered set, as MIT's Chord implementation does (sit/dht: its successors
are computed from a location table held in ID order, `utils/locationtable.C`'s `closestsuccloc`,
`chord/succ_list.C`'s `succs`): every change inserts an entry in its clockwise place (skipping the
vnode itself and entries already listed) or removes one, never writes by position; merging the
successor's list inserts its entries and pings, before removing, an entry the successor does not list
(as `stabilize_getsucclist_cb`). A lookup answers with the list of the vnode whose first successor
follows the key, so its answer is in order from the key.

With the fix, the test passes, and the workload's stress test (`TestStress` in
`examples/dsverify/chord/examples/chordnet`, 20 s, `CHORD_TIMEOUT_US` shortening the call timeout)
finds no answer out of order or with a repeated vnode:

| churn | timeout | nodes | answered, before the fix: out of order / repeated | answered, with it: out of order / repeated |
|---|---|---|---|---|
| no | 1 s | 50 | 93463: 0 / 0 | 93396: 0 / 0 |
| no | 500 us | 20 | 35662: 583 / 65 | (not run) |
| no | 200 us | 20 | 36713: 2748 / 209 | 31819: 0 / 0 |
| no | 200 us | 50 | 93338: 32866 / 1323 | 90617: 0 / 0 |
| no | 100 us | 20 | (not run) | 36072: 0 / 0 |
| yes | 1 s | 20 | about a third (2026-12-11) | 35886: 0 / 0 |
| yes | 200 us | 50 | (not run) | 77125: 0 / 0 |

and none under `-race` (10 nodes, churn, 200 us). go-chord's own tests pass but for `TestTCPLeave`, a timing test
(every vnode's first successor on the remaining node 100 ms after the other leaves: liveness), which is
flaky before and after the fix alike: before, 4 failures in 21 runs; after, 5 in 36.

## Notes

**Zave's corrected Chord** ("Reasoning about identifier spaces: how to make Chord correct", IEEE TSE
2017, arXiv:1610.01140) does not keep the list ordered by construction: it rebuilds it from the
successor's (§III-D) and proves order and no duplicates from an invariant (§IV, §VII) that rests on
(§II) reliable communication and "perfect detection of failures through timeouts", which §IX calls
"suspect". A timed-out call breaks that assumption, which is what the test does; the ordered set does
not depend on it.

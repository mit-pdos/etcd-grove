---
upstream: known
checked: 2026-12-11
links:
  - armon/go-chord#13 issue closed: localVnode races detected (closed, no fix in the tree)
  - armon/go-chord#2 issue closed: t.shutdown needs to be guarded by lock
blocks-proof: yes
---

# localVnode: successors, predecessor and fingers are read and written concurrently without synchronization

A vnode's successor list, predecessor and finger table are read and written with no lock by three
parties: its stabilization timer goroutine, the transport's connection handlers (Notify,
FindSuccessors, GetPredecessor, SkipSuccessor, ClearPredecessor), and the caller of `Ring.Lookup`.
`Lookup` also returns a slice of a vnode's live successor list.

**Expected:** a `Ring` should be safe to use from the goroutines go-chord itself starts and from a
caller of `Lookup`. Go's memory model gives a racy program no defined behavior.

**Impact:** Every ring: stabilization runs every 15-45 s by default and RPCs arrive at any time.

**Reproduction:** `TestLookupDuringStabilization` in [`issues/go-chord-vnode-state-data-race/lookup_race_test.go`](go-chord-vnode-state-data-race/lookup_race_test.go),
copied into the root of armon/go-chord@725de0d9a646 (2017-01-03), go1.27.3:

```
$ go test -race -vet=off -run TestLookupDuringStabilization .
WARNING: DATA RACE      (50 reports)
--- FAIL: TestLookupDuringStabilization (1.04s)
    testing.go:1865: race detected during execution of test
```

**Cause:** `localVnode` has no lock, and its methods are called from the stabilization timer
(`time.AfterFunc`) and from `TCPTransport.handleConn`'s goroutines. #13 reported this in 2017 and
was closed in 2020 with no change to the code.

## Proof

yes: the fork's fix (commit "chord fork: guard a vnode's state with a lock; Lookup returns a copy",
`examples/dsverify/chord/`). The proof's semantics, like Go's, gives a racy access no defined
behavior.

## Fix

A mutex per vnode, never held across an RPC. Answers and the lookup iterator work on copies. Updates
made after an RPC apply only if the state they read is unchanged. The ring's shutdown channel and the
transports' maps are read under their locks.

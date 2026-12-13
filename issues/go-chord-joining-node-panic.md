---
upstream: none
checked: 2026-12-11
links: []
blocks-proof: yes
---

# Join: a lookup that reaches a node while it is joining crashes that node

While `Join` waits for its first answer from the existing ring, the joining node's vnodes are already
registered with its transport but have no successor. A lookup that reaches one of them dereferences a
nil successor and crashes the node.

**Expected:** a vnode that cannot answer yet should return an error, as `FindSuccessors` does when it
has exhausted its candidates.

**Impact:** Any ring where lookups run while nodes join over the TCP transport. Other nodes learn of
the joining node's vnodes from its own Ping and Notify traffic, and the window lasts as long as one
round trip to the ring. Smaller cousins of the same nil successor: stabilization calls `panic("Node
has no successor!")` on a vnode left without successors, and `Ring.Lookup` indexes `[-1]` when an
answer is an empty list.

**Reproduction:** `TestLookupReachesJoiningNode` in [`issues/go-chord-joining-node-panic/joining_test.go`](go-chord-joining-node-panic/joining_test.go),
copied into the root of armon/go-chord@725de0d9a646 (2017-01-03), go1.27.3. The test registers a slow
remote vnode, so that the window stays open deterministically:

```
$ go test -vet=off -run TestLookupReachesJoiningNode .
panic: runtime error: invalid memory address or nil pointer dereference
github.com/armon/go-chord.(*localVnode).FindSuccessors(...)
	vnode.go:250
github.com/armon/go-chord.(*TCPTransport).handleConn(...)
```

**Cause:** [`Join`](https://github.com/armon/go-chord/blob/725de0d9a6468d1a6b98ca0ed04781f8cf2f8547/chord.go#L141) calls `ring.init`, which [registers](https://github.com/armon/go-chord/blob/725de0d9a6468d1a6b98ca0ed04781f8cf2f8547/vnode.go#L28) every
vnode with the transport, before it asks the ring for the vnodes' successors.
[`FindSuccessors`](https://github.com/armon/go-chord/blob/725de0d9a6468d1a6b98ca0ed04781f8cf2f8547/vnode.go#L248-L252) then reads `vn.successors[0].Id` with no nil check.

## Proof

yes: the fork's fix (commit "chord fork: a vnode with no successor answers with an error",
`examples/dsverify/chord/{vnode,chord}.go`).

## Fix

`FindSuccessors`, `checkNewSuccessor`, `notifySuccessor`, `leave` and `SkipSuccessor` check for a
nil first successor and return an error (or do nothing); `Ring.Lookup` returns an error for an empty
answer.

---
upstream: none
checked: 2026-12-11
links: []
blocks-proof: yes
---

# TCPTransport: joining through a node that has not created or joined its ring yet crashes that node

A node whose `TCPTransport` is listening but that has not yet called `Create` or `Join` crashes
with `index out of range [-1]` when another node calls `Join` through it. Two nodes started together,
each joining through the other while the other is still starting up, take each other down.

**Expected:** `Join` through a node with no vnodes should return an error, as `Join` already does when
the remote host lists no vnodes ("Remote host has no vnodes!").

**Impact:** Every deployment that starts several nodes at once over the TCP transport. The transport
starts serving in `InitTCPTransport`, before the ring exists, and the panic in a connection handler
kills the whole process.

**Reproduction:** `TestJoinStartingNode` in [`issues/go-chord-join-starting-node-panic/join_starting_test.go`](go-chord-join-starting-node-panic/join_starting_test.go),
copied into the root of armon/go-chord@725de0d9a646 (2017-01-03), go1.27.3 (`-vet=off`: two of the
package's own tests fail vet's format check):

```
$ go test -vet=off -run TestJoinStartingNode .
panic: runtime error: index out of range [-1]

goroutine 34 [running]:
github.com/armon/go-chord.trimSlice(...)
	net.go:820
github.com/armon/go-chord.(*TCPTransport).handleConn(...)
	net.go:698
```

**Cause:** The `ListVnodes` handler builds the list of the transport's registered vnodes, empty before the
ring registers any, and [`trimSlice`](https://github.com/armon/go-chord/blob/725de0d9a6468d1a6b98ca0ed04781f8cf2f8547/net.go#L813-L824) looks for the last non-nil element with
`for vn[idx] == nil { idx-- }` from `len(vn) - 1`: on an empty list it reads index -1. An all-nil list
fails the same way.

## Proof

yes: the fork's fix (commit "chord fork: a transport with no vnodes answers ListVnodes instead of
panicking", `examples/dsverify/chord/net.go`); the workload's nodes join through nodes that may be
starting.

## Fix

`trimSlice` stops at index 0: `for idx >= 0 && vn[idx] == nil`.

---
upstream: none
checked: 2026-12-11
links:
  - armon/go-chord#10 issue closed: a symptom (a nil Notify target in TestTCPLeave)
  - armon/go-chord#9 pr merged: drops the connection on a nil Notify target, not the cause
blocks-proof: yes
---

# TCPTransport: a Ping on a reused connection runs as the connection's previous request

A `Ping` sent on a pooled connection that carried another request before it is handled as that
request. After a `GetPredecessor` the Ping answers that a live vnode is dead. After a
`SkipSuccessor` or `ClearPredecessor`, the receiving node crashes with a nil pointer dereference.

**Expected:** a Ping of a live vnode should report it alive (`true, nil`) whatever the connection
carried before.

**Impact:** Every ring over the TCP transport. Stabilization pings successors and predecessors on
pooled connections all the time. A wrong "dead" makes a node drop live successors and forget its
predecessor, and the crash takes a node down when a neighbour leaves.

**Reproduction:** `TestPingAfterGetPredecessor` and `TestPingAfterSkipSuccessor` in
[`issues/go-chord-tcp-ping-misdispatched/ping_reuse_test.go`](go-chord-tcp-ping-misdispatched/ping_reuse_test.go),
copied into the root of armon/go-chord@725de0d9a646 (2017-01-03), go1.27.3:

```
$ go test -vet=off -run TestPingAfterGetPredecessor .
--- FAIL: TestPingAfterGetPredecessor
    ping_reuse_test.go:44: Ping of a live vnode after a GetPredecessor = false, <nil>; want true, nil
$ go test -vet=off -run TestPingAfterSkipSuccessor .
panic: runtime error: invalid memory address or nil pointer dereference
github.com/armon/go-chord.(*Vnode).String(...)
github.com/armon/go-chord.(*TCPTransport).get(...)
```

**Cause:** [`handleConn`](https://github.com/armon/go-chord/blob/725de0d9a6468d1a6b98ca0ed04781f8cf2f8547/net.go#L651-L657) decodes every request header into the same
`tcpHeader` value. gob does not transmit zero-valued fields, and [`tcpPing`](https://github.com/armon/go-chord/blob/725de0d9a6468d1a6b98ca0ed04781f8cf2f8547/net.go#L45) is
`ReqType` 0, so decoding a Ping's header leaves the previous request's type in place. The Ping's
body (one vnode) is then decoded as that request's body: a two-vnode body with a nil target, or a
`GetPredecessor` whose answer the client decodes as a Ping reply with `B` false. #9 stopped the
`Notify` case from crashing by dropping the connection.

## Proof

yes: the fork's fix (commit "chord fork: decode each request header into a fresh value",
`examples/dsverify/chord/net.go`).

## Fix

Decode each header into a fresh `tcpHeader{}` inside the loop. (Numbering the request types from 1
would also do it.)

---
upstream: none
checked: 2026-12-01
links: []
blocks-proof: no
---

# gryff: all requests of a client with a negative id map to one coordinator key

`gryffcommon.ShiftInts(a, b) = (int64(a) << 32) | int64(b)` (`src/gryffcommon/coordinator.go:219-221`)
sign-extends `b`; the coordinator keys its outstanding reads and writes by
`ShiftInts(requestId, clientId)` (`:253`, `:282`, `:335`, `:535`; `src/gryff/tupaq.go:550-632`), so
for a negative client id the high 32 bits are all ones whatever the request id, and every request of
that client collides on one key.

**Why not an issue:** unreachable in the fork, found by code reading: a client id is read from the
connection handshake as a `uint32` and a value with bit 31 set is a peer's handshake
(`PeerHandshake = 1 << 31`, `src/genericsmr/genericsmr.go:27`, `:493`), so client ids are
non-negative; the driver's ids are below 2^31 as well.

## Proof

no: client ids are non-negative in every run the proof covers.

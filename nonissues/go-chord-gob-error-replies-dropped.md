---
upstream: none
checked: 2026-12-11
links:
  - armon/go-chord#14 issue closed: gob decoder error (a different message)
blocks-proof: no
---

# TCPTransport: an error reply is never sent; the connection is closed instead

Every reply that carries an error (`Target VN not found!`, `Exhausted all preceeding nodes!`, ...)
fails to encode, with `gob: type not registered for interface: errors.errorString`: the handler logs
it and closes the connection, so the caller sees EOF instead of the error, and a pooled connection is
lost. In the workload's churn runs, 36,079 replies in 15 seconds.

**Why not an issue:** liveness and logging only: the caller gets an error either way.

## Proof

no: an error from a transport call is handled like any other error.

## Notes

The reply bodies hold the error in a field of interface type `error`, which gob encodes only for
registered concrete types.

The fork's wire format (`codec.go`, notes/chord-plain-plan.md Q1) sends an error as its message, so
the caller gets the error and the connection stays pooled (`TestErrorReplyDelivered`). With it, the
workload's churn stress test (20 s, 5 nodes, `-race`) returned 26 out-of-order answers of 926, where
it returned 493 of 1322 with gob.

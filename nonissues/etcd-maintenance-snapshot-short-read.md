---
upstream: none
checked: 2026-12-22
links: []
blocks-proof: no
---

# etcdserver: Maintenance Snapshot keeps sending empty responses after early EOF

If `snap.WriteTo` fails before writing `snap.Size()` bytes, the writer ignores the
error and closes the pipe normally. The handler accepts both `io.ErrUnexpectedEOF`
and `io.EOF`. After the last partial response, each read returns zero bytes.
The remaining count stays positive and the loop continues as long as sends succeed.

**Why not an issue:** the reproducer forcibly closes a private bbolt file descriptor during a live transaction. We have no reproducer using ordinary etcd operations.

## Proof

No. This prevents progress in the fault case. The loop never reaches the final
digest or a successful return on that path. The proof of a successful backup
needs the bytes offered to the pipe by the time the reader reaches the measured size.

## Notes

In `server/etcdserver/api/v3rpc/maintenance.go` at `a6650bcb13a0` and
`7231ab3594cd`, see the writer at lines 151–156 and the loop at lines 173–206.
With a 16,384-byte snapshot the injected error left 8,192 bytes outstanding.
The stream accepted an 8,192-byte response and two empty responses, then
returned cancellation on the next send. The control sent all 16,384 bytes
and the digest and returned successfully.

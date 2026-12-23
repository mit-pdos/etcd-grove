---
upstream: none
checked: 2026-12-22
links:
blocks-proof: no
---
# grpc-go: a receive after a "message larger than max" error can return a message the peer never sent

In grpc-go v1.84.0, when a message is over the receive limit (`MaxRecvMsgSize`, `MaxCallRecvMsgSize`),
`RecvMsg` returns `ResourceExhausted` after reading only the message's 5-byte header (`parser.recvMsg`,
`rpc_util.go:797`). A caller that receives again on the same stream gets the refused message's body parsed as a
new header and message: bytes the peer chose, returned with a `nil` error as a message it never sent. A unary
method's handler that calls `dec` again after an error sees the same (`dec` is the stream's `RecvMsg`,
`server.go:1283`).

**Why not an issue:** this is gRPC's behaviour, and etcd's handlers do not do it. The interfaces' comments say that
on an error other than `io.EOF` "the stream is aborted" (`ClientStream.RecvMsg`, `stream.go:141-144`;
`ServerStream.RecvMsg`, `stream.go:1706-1708`), so a caller that receives again is outside what they describe. They
do not say that a later call may succeed with other data, and nothing was found documenting `dec`
(`MethodHandler`'s comment, `server.go:98`, says only that it processes a call); that part is from the code and
measured. `TestCount`, `TestServerStreamRecvAgain` and `TestClientStreamRecvAgain` in
`examples/axiomcx/deccx` show it over TCP: about half of 1000 unary calls (probably because the status written
with the first error ends the stream under the later reads), and 200 of 200 streams on each side. In etcd (the pinned fork)
the generated handlers call `dec` once, and the watch, lease keep-alive and range stream loops return on the first
error; the client's stream wrapper retries on a new stream (`client/v3/retry_interceptor.go`).

## Proof

no: grpc's contracts here had promised the opposite, that receiving again was safe, which was a bug of ours, not of
grpc-go (`notes/axiom-review/grpc-dec-reuse.md`). Now `dec` is good for one call and an error ends the receiver's
token; no proof needed either, and no premise was added.

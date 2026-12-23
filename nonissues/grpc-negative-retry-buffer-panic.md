---
upstream: none
checked: 2026-12-22
links:
blocks-proof: no
---
# grpc-go: a negative `MaxRetryRPCBufferSize` makes every call panic

In grpc-go v1.84.0, a call with the option `MaxRetryRPCBufferSize(n)`, `n` negative, panics with a nil dereference before
it sends anything. `clientStream.bufferForRetryLocked` finds the empty replay buffer over the limit and calls `cleanup`
(`stream.go:1043-1049`), which is nil for the operation that opens the stream (`stream.go:508`). `CloseSend` passes nil
too, but with a limit of 0 or more its size of 0 cannot be what crosses the limit. The option's documentation gives no
range (`rpc_util.go`). grpc-go's `main` had the same code on 2026-12-22.

**Why not an issue:** etcd does not use the option: its name occurs nowhere in the sources at the pinned revision
`7231ab3594c`. Only a program that itself passes a negative size, for example through clientv3's `Config.DialOptions`,
reaches the panic. The panic is shown by `TestOutsideNewClient` in `examples/axiomcx/newstream` (case `retryBuffer`),
against grpc-go and against this repository's model of it, which keeps the code.

## Proof

no: the contracts of `ClientConn.NewStream` and `ClientConn.Invoke` exclude the option. It is not among the call options
they accept (`grpcScalarOptTys`, `Proof/google_golang_org/grpc/InvGrpc.lean`), and a connection has no default call options.

## Notes

Upstream search: five queries of `grpc/grpc-go`'s issues and pull requests (the option's name, the function's name, "negative
retry buffer size", the nil dereference), no match. Found by the axiom review of `NewStream`
(`notes/axiom-review/newstream.md`).

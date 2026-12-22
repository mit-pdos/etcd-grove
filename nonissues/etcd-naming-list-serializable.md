---
upstream: none
checked: 2026-12-22
links:
blocks-proof: no
---

# client/v3/naming: Manager.List may miss an endpoint whose registration returned

`endpoints.Manager.List` is documented as returning "all the endpoints for the current target", but it
reads with `WithSerializable`: a member that is behind answers with an older state, without an endpoint
whose `AddEndpoint` already returned (or with one already deleted). The documentation does not say so.
`NewWatchChannel`'s first read is the same, but its watch then catches up.

**Why not an issue:** documentation only, found by reading `client/v3/naming/endpoints/endpoints_impl.go`
at etcd-io/etcd@a859bf2eb4d58866d6f49ed07351cea9bfd41cc0; a serializable read is a reasonable choice for service discovery.

## Proof

no: the `naming` workload asks only that a `List` be the service's endpoints at some point of its
history.

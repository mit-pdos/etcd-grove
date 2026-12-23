# Finding: a request whose unknown fields encode a field of its own

2026-12-23 (#91). A wrong statement in this repository, not an etcd bug.

## The statement

`EtcdServer.Put.spec` (exported as `put_applied`), as lean has it at fdee370e0cd, takes the request as
`txn.putRequestIsU r op`: the message's fields as `op` says, and its unknown fields read-only at **any** bytes. Its
post says that the put `op` was applied.

protobuf-go's `Marshal` appends a message's unknown fields to its encoding as they are, and `Unmarshal` lets a later
field override an earlier one. So for a put of key `a` whose unknown bytes are the encoding of field 1 with content
`b`, the raft entry decodes to a put of key `b`: the server applies another put than `op`. The statement is false of
Go for such a request.

It was provable because the axiom it rests on is false for the same request: `proto.MarshalIRR.coreOk` promised bytes
that decode to `rq`, from a precondition (`apply.internalRaftRequestFullIs`) that also held the unknown fields at any
bytes. This cause is separate from the axiom's two others (the size caches it did not own; encodings of 2^48 bytes or
more).

## Go evidence

`examples/axiomcx/unknownknownfield` (protobuf-go at `examples/go.mod`'s pin), through an `InternalRaftRequest`, with
`Marshal` and `Unmarshal` only (the server itself is not run):

- `TestPut`: a put of `a` is applied as a put of `b`.
- `TestDeleteRange`: a delete of the key `a` is applied as a delete of the range `[b, z)`.
- `TestTxn`: a transaction's own unknown bytes add an operation; a comparison's, or a nested put's, change its key.
- `TestAllowed`: unknown bytes with a field number the message does not have, or with a known number at a wire type its
  field does not take, leave the request unchanged; the decoder itself keeps the second kind as unknown.

## Who is affected

`DeleteRange`, `Txn` and the other proposers' specs took their unknown fields at any bytes in the same way. Compared by
test: put, delete and transaction. For the other requests this is by reading.

A request that gRPC decoded never has such bytes, nor has one etcd builds itself, which has no unknown fields. The only
plausible caller is a Go program that embeds etcd, sets such bytes with `ProtoReflect().SetUnknown`, and calls
`EtcdServer.Put` directly. We know of none.

## The repair

The request's unknown fields are what the decoder leaves (`ufWire`, `Proof/google_golang_org/protobuf/proto/
UfWire.lean`): no known field number at a wire type the decoder accepts for that field. The approved registration
models give this fact at every level, and `proto.MarshalIRR`'s new precondition (`EtcdPb.irrRoC`) contains it. The
server's specs ask for it from their callers.

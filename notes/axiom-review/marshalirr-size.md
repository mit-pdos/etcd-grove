# Axiom review: `proto.MarshalIRR`, the encoding's size and the unknown fields (2026-12-04)

- **Axiom**: `proto.MarshalIRR.wp_proof` (`Proof/google_golang_org/protobuf/proto/MarshalIRR.lean`), its
  spec `Spec/google_golang_org/protobuf/proto/MarshalIRR.lean` (premises `apply.irrDepthOk rq` and
  `apply.internalRaftRequestIs p rq`; post: an error under `applyErrIs`, or a fresh slice whose bytes
  `irrDecode` to `rq`).
- **Found by**: the pb37 lead (lead 5), while planning #37's IRR step 2 (proving the axiom from
  `proto.MarshalPb` at `InternalRaftRequest`'s instance; #37 7413983201).
- **Revision**: etcd's `api/v3` at the server pin, protobuf-go v1.36.12, Go 1.27, linux/amd64.
- **Verdict: refuted in principle; latent in etcd.** Decision (coordinator-E, #37 7414013505,
  7414077260): kept, recorded as **known unsound in principle**. A precondition on `IRRModel` cannot
  fix it (attack 2), and the fix that can is #37's step 2b (below).

## Attack 1: an aliased value makes the encoding exceed `maxAlloc`

`proto.Marshal` sizes the message, then allocates its buffer at that size
(`proto/encode.go`, `MarshalOptions.marshal`: `make([]byte, len(b), growcap(cap(b), len(b)+size))`).
Above Go's `maxAlloc` (`2^48` on amd64) that `make` panics with `runtime error: makeslice: cap out of
range`. The axiom has no size premise:
- `internalRaftRequestIs` holds every field as a persistent `↦□`, so slices may be shared;
- `irrDepthOk` bounds the transaction's depth, not its width.

**Witness** (`marshalirr-size-gotest/size_test.go.txt`): an `InternalRaftRequest` whose `Txn` has
`2^18` `RequestOp`s. Each is a `PutRequest` with key `"k"` and the same 1 GiB `Value` slice.
- Every field is public, and the request is 3 messages deep. So both premises hold, of a heap that
  1 GiB of memory holds.
- The encoding is above `2^48` bytes, and `proto.Marshal` panics
  (`marshalirr-size-gotest/test-output.txt`). The axiom's triple says it returns.

## Attack 2: aliased unknown fields, which `IRRModel` does not see

`internalRaftRequestIs` does not own the messages' `unknownFields`, at the top level or in any
sub-message, yet `Marshal` emits them.

**Witness** (`marshalirr-size-gotest/unk_test.go.txt`):
1. `proto.Unmarshal` one `LeaseCheckpoint` from bytes holding a 256 MiB unknown field (field 99,
   type bytes).
2. Copy the struct by value `2^20` times. The copies share the unknown-fields slice.
3. Put them in `LeaseCheckpoint.Checkpoints`.

The request's model (`IRRModel.leaseCheckpoint`: each checkpoint's `ID` and `Remaining_TTL`) is a
few megabytes; the encoding is `2^48` bytes, and `proto.Marshal` panics as in attack 1.
- So no bound stated on `IRRModel` (a pure `irrModelSizeOk rq`, coordinator-E's option (i)) excludes
  it: the size depends on heap contents the model forgets.
- The same gap would let malformed unknown fields through (`Marshal` copies them verbatim, so the
  bytes would not decode). We found no way to build those in Go: unknown fields are unexported, the
  decoder keeps only well-formed ones, and `ProtoReflect().SetUnknown` is stuck in the model. Real Go
  reaches such heaps through the public `ProtoReflect().SetUnknown`, and then the decoding differs, not only the size
  (`irr2a-gotest/`, `TestUnknownKnownField`: an unknown field 1 = `"b"` on `PutRequest{Key: "a"}` decodes as key
  `"b"`; `TestUnknownGarbage`: `[0xff]` makes `Unmarshal` fail). No operation with a spec builds such a heap, and
  etcd marshals only requests gRPC decoded, so this is the same latent gap, fixed by step 2b's `roC`.

## Why it is latent in etcd

Every request `processInternalRaftRequestOnce` marshals is built from a request gRPC decoded. That
decode is bounded by the receive limit (`v3rpc.etcdMaxRecvMsgSize`, from `MaxRequestBytes`) and by
`maxTxnOps`, and it allocates every field afresh: protobuf-go copies unknown fields out of the
input. The only shared piece is `processInternalRaftRequestOnce`'s own `Header`. So no request
etcd marshals is aliased, and none is near `2^48` bytes.

## The fix (#37 IRR step 2b, parked)

Prove the axiom from `proto.MarshalPb` at `InternalRaftRequest`'s `PbCodecOk` instance. That spec
takes:
- the frozen `roC p c`, which owns every level's unknown fields and size caches;
- `size c < 2^48`;
- `marshals` (proto3 UTF-8 and the depth).

So `MarshalIRR`'s pre becomes `roC p c ∗ ⌜irrOfC c = rq⌝` with those premises. The request
predicates up to gRPC's decode (`UnmarshalPb`'s `decC`, #81's K-a) then carry `roC`, and the size
premise comes from the decode's `size c ≤ 2·len`. It is a server-spec refactor, parked as its own
track (#37 7414013505).

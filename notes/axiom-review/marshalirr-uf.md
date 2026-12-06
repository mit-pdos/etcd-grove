# `proto.MarshalIRR`: the presence-only sub-messages' `unknownFields`, written by a proved spec

2026-12-06, kvscw-r1d (#84). Found by the non-author review of kvscw-r1c (`/shared/tmp/zeldovich-coordinator/kvscw/
review-r1c.md`, F1), of `proto.MarshalIRR.spec` with the precondition `apply.internalRaftRequestFullIs` as kvscw-r1
(`2a131423c0`) left it. Pins: etcd fork `a86c6b48653c` (`etc/goose.py`'s etcd pin, as `examples/go.mod` replaces
it), protobuf-go v1.36.12, Go 1.27.3. Go evidence: `marshalirr-uf-gotest/` (module `marshalirruf`; `uf_test.go.txt`,
`go.mod.txt`, `go.sum`: rename to run; `GOTOOLCHAIN=go1.27.3 GOPROXY=off go test -count=1 -v -run
'TestConcurrent|TestControl' .`), output `marshalirr-uf-gotest/test-output.txt`. No Lean run.

## Verdict

**FALSE at `2a131423c0`, fixed in kvscw-r1d.** kvscw-r1's precondition owned every exported field `Marshal` reads,
but five sub-messages have none: `AuthEnableRequest`, `AuthDisableRequest`, `AuthStatusRequest`,
`AuthUserListRequest`, `AuthRoleListRequest`. Of them it owned only whether the pointer is nil (`apply.presentIs`).
`proto.Marshal` reads each one's hidden `unknownFields` (a three-word slice header) and copies the bytes
(`impl.appendMessageInfo` → `MessageInfo.marshalAppendPointer`). `proto.UnmarshalPbReuse.spec` is a theorem, at every
type with `PbCodecOk`/`PbOwnedOk` (both proved for the five), over the whole struct (`anyC`): it stores the zero
struct, then the decoded unknown bytes. A program allocates `ae := &AuthEnableRequest{}`, builds
`&InternalRaftRequest{ID: 1, AuthEnable: ae}` with its fields read-only, forks a loop of `proto.Unmarshal` into `ae`
(the forked thread owns all of `ae`), and marshals the request in a loop: both threads verify, and the axiom says
`Marshal` returns.

## The run

`TestConcurrentUnmarshalFaultsMarshal` (10 child processes, each alternating a 1 MiB and an empty unknown field
into `ae` while marshalling 200000 times): 9/10 died in the recorded run (`unexpected fault address 0xfff85`, or
`panic: runtime error: invalid memory address or nil pointer dereference`), `proto.Marshal` on the faulting stack in
every one (`runtime.memmove` ← `MessageInfo.marshalAppendPointer` ← `appendMessageInfo` ← ... ← `proto.Marshal`);
an earlier run of the same test: 10/10; the reviewer's: 5/5 and 6/6. `TestControlSequential` (the same alternation
in one goroutine, 2000 times): every output decodes, with `AuthEnable` set. The race is on a multi-word value the
axiom had no footprint over, undefined in Go's memory model and no race in the model: the standard of
`marshalirr-errarm.md`'s follow-up (3).

## The fix (kvscw-r1d)

`apply.irrMarshalExtraIs` (the part of `internalRaftRequestFullIs` beyond `internalRaftRequestIs`) also owns, for
each of the five fields, `apply.presentUfIs T l b`: `nil` unless set, and if set `apply.ufRoIs T l` =
`∃ u, EtcdPb.pbUfRo T l u` (the `unknownFields` cell read-only at some value, and its bytes). The post is unchanged:
it claims less. Every reachable message now has an owned cell, so no whole-struct writer can run on one
concurrently. The proposers supply it: the 18 that leave the five fields `nil` from `irrEmpty` (`⌜l = null⌝`); the
five entry points that pass the caller's request (`EtcdServer.AuthEnable`, `AuthDisable`, `AuthStatus`, `UserList`,
`RoleList`, `&pb.InternalRaftRequest{AuthEnable: r}`: not fresh) from a new conjunct of their precondition,
`apply.ufRoIs etcdserverpb.<T> r` (and `EtcdServer.AuthEnable.specOn`'s). No proof applies the other four (their
gRPC callers take them as contracts, `authInnerOk`). `AuthEnable`'s gRPC path does (`v3rpc.authEnable_end_to_end_on`,
whose pre gains the same conjunct, and `etcd_authEnableHandlerOk`, unchanged): it gets the cell from the decoded
request, whose wire model `pbAuthEnableRequest.recv` now says the `unknownFields` are read-only at some value (proved
of the decoder's store: the fresh struct's nil slice, persisted). That moves one axiom: `pbAuthEnableRequestT_reg`,
the model's registration, through which grpc's trusted `grpcDecOk` now claims the decoded request's `unknownFields`
read-only; its obligation `ReqSat` is re-proved, and it is true of Go (a fresh struct, written only by the decoder).

Why not `apply.irrUfIs` (the review's "uniform" option, which the `Warn*` axioms take): it also covers every
level's unknown fields of the KV requests, which the proposers' public specs (`EtcdServer.Put`'s `txn.putRequestIs`,
...) do not own; taking it would move those specs too.

Left (the review's condition, as before): the `unknownFields` of every message with an owned exported field, and
the `state`/`sizeCache` cells, are not owned. A grep found no spec of this repository that writes an `etcdserverpb`
request's `unknownFields` without the whole struct. The `Warn*` axioms take `irrUfIs`, which owns the five's
`unknownFields`: this hole does not reach them (their own, `Ver`, is `warn-torn-ver.md`).

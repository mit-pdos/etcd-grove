# `pbAuthEnableRequestT_reg`: the decoded `AuthEnableRequest`'s `unknownFields`, read-only for the handler

2026-12-06, fresh non-author review (axiom skill) of branch `kvscw-r1/2026-12-06` at `fd02a43004` against
`origin/lean`. Pins: etcd fork `a86c6b48653c` (`examples/go.mod`), grpc-go v1.84.0, protobuf-go v1.36.12,
github.com/golang/protobuf v1.5.4, Go 1.27.3. Go evidence: `review-authreg-gotest/` beside this file
(`authreg_test.go.txt`: put it in `examples/axiomcx/authreg/authreg_test.go`; `go.mod.diff`: the one line
`examples/go.mod` needs, `github.com/golang/protobuf` direct; output `test-output.txt`). No Lean run (none on this
machine), so no counterexample theorem was attempted.

## Target

- `axiom pbAuthEnableRequestT_reg : grpcReqModelOf GF etcdserverpb.AuthEnableRequest.ty = some pbAuthEnableRequestT`
  (`Proof/go_etcd_io/etcd/client/v3/PerTypeAuth.lean:657`). The equation is unchanged; what changed is its right
  side's `recv` (`client/v3/InvAuthConn.lean`), from `⌜r ≠ null⌝` to
  `⌜r ≠ null⌝ ∗ ∃ u us, r.unknownFields ↦□ us ∗ us ↦*□ u`. Through the registry, grpc's trusted server side
  (`grpcDecOk dec Req m`, `grpc/InvGrpcBase.lean:727`, reached via `InvGrpcRun`/`InvGrpc`'s registry premises) now
  claims: after `dec(in)` succeeds, the `unknownFields` slice header of `in` and its bytes are never written again,
  by anyone. `recvOwn` stays the default `True`.
- Its consumer: `v3rpc/Results.lean:1253` turns the cell into `apply.ufRoIs etcdserverpb.AuthEnableRequest r`, the
  new precondition conjunct of `EtcdServer.AuthEnable`'s path, which `proto.MarshalIRR` needs
  (`notes/axiom-review/marshalirr-uf.md`'s fix).

## Verdict

**Survives (not refuted).** The claim is true of Go at the pins: the decoded request is the generated handler's
fresh `new(AuthEnableRequest)`, the decoder copies the unknown bytes into a fresh slice, and nothing in grpc, etcd's
codec, interceptors, stats handler or `AuthEnable` path writes that cell afterwards. The program-side writers that
the repository has proved specs for (`proto.UnmarshalPbReuse`, `PbModelUnmarshal`/`PbModelDecode`/`PbModelMergeFrom`
of `AuthEnableRequest`) all require ownership of the whole struct or a decoding state (`anyC`, `authEnableReqAny`,
`authEnableReqDecSt`), which a handler cannot obtain from `recv` (a `↦□` cell, `recvOwn = True`).

## What was tried

1. **Decoder aliasing a pooled buffer** (the bytes `us ↦*□ u` changing under the handler). grpc's default codec
   v2 decodes from `MaterializeToBuffer(mem.DefaultBufferPool())` and frees the buffer after `Unmarshal`
   (`grpc@v1.84.0/encoding/proto/proto.go`, `codecV2.Unmarshal`), so aliasing would be fatal; but protobuf-go copies:
   `impl/decode.go:226-229`, `*u = protowire.AppendTag(*u, ...)`; `*u = append(*u, b[:n]...)` on a fresh (nil)
   slice. etcd's server does not even use that path: `v3rpc.Server` installs `grpc.CustomCodec(&codec{})`
   (`v3rpc/grpc.go:46`), a v1 codec run through `codecV0Bridge.Unmarshal`, which passes `data.Materialize()` (a fresh
   copy) to golang/protobuf's `proto.Unmarshal` (`Reset` then merge, same copying decoder). Go test: 4000 concurrent
   AuthEnable calls with 1..3000-byte unknown fields of varying content (so pool buffers are reused across calls),
   etcd's codec copied, otelgrpc's server stats handler, an interceptor calling `proto.Size` (as etcd's log
   interceptor does), the handler running etcd's own `proto.Marshal(&pb.InternalRaftRequest{AuthEnable: r})` and
   snapshotting `r`'s unknown bytes; after all calls every request's unknown bytes still equal the snapshot.
   `-race -count=3`: `requests=4000 changed-after-handler=0`, PASS, no race report (`test-output.txt`). Also PASS
   with grpc's default codec (no `CustomCodec`).
2. **grpc writing `in` after the handler** (reuse of the decoded message, `Reset`): `in` is allocated per call by
   the generated `_Auth_AuthEnable_Handler`; grpc's `processUnaryRPC` only hands it to stats handlers
   (`InPayload.Payload`, read by otelgrpc via `proto.Size`, which writes `sizeCache`, not `unknownFields`) and keeps
   no reference after the call.
3. **etcd's own path writing it**: `AuthServer.AuthEnable` → `EtcdServer.AuthEnable` → `raftRequest(&pb.
   InternalRaftRequest{AuthEnable: r})`; `processInternalRaftRequestOnce` writes only the outer request's `Header`
   and marshals it (reads `r.unknownFields`); apply decodes a new `InternalRaftRequest` from the entry bytes (no
   sharing). `grep` of the fork's `server/v3` for `AuthEnableRequest`: no writer. Interceptors
   (`newLogUnaryInterceptor`, `serverMetrics`, `newUnaryInterceptor`): `proto.Size` only.
4. **A proved spec letting the handler write it**: `proto.UnmarshalPbReuse.spec` (the writer of
   `marshalirr-uf.md`'s crash) and the `AuthEnableRequest__PbModel{Unmarshal,Decode,MergeFrom}` specs need the
   whole struct (`anyC`/`authEnableReqAny`/`authEnableReqDecSt`); `PbModelMergeFrom`'s source side is read-only
   (`authEnableReqRoC`), compatible with `↦□`. `recvOwn` is `True`, so the handler owns nothing to frame them with.
5. **Consistency of the registry**: `AuthEnableRequest.ty` is `go.GoType.Named "…etcdserverpb.AuthEnableRequest"`
   (distinct from the structurally identical empty `AuthDisableRequest` etc.), and this is the only
   `grpcReqModelOf` equation at it in the repository (all parts searched, `old/` excluded). `recv` has no opaque
   pure conclusion over a pointer (no cross-world shape).
6. **Wire content**: real clients may send unknown fields although the model's `send` fixes them `nil`; `recv`
   quantifies `u` existentially, so non-empty unknown bytes are covered (the test sends them).

## Findings (ranked)

1. (observation, no action needed for this axiom) **`ReqSat` is a satisfiability check, not a justification of
   the Go claim.** Its proof (`PerTypeAuth.lean:337-367`) persists the `unknownFields` cell of the zero struct the
   model's `storeInto` wrote, starting from an exclusively owned `blank`; it would equally let a registration persist
   `sizeCache` or `state`, which real Go writes after decode (`proto.Size` in etcd's log interceptor and otelgrpc;
   `ProtoReflect`'s `MessageState`). So the truth of a `recv` that persists a hidden cell rests on the per-cell
   argument in the model's docstring ("the decoder's fresh struct ... written only by the decoder"), checked here for
   `unknownFields`; the obligation does not check which cells Go leaves alone. Worth a sentence in `ReqSat`'s
   docstring (and in the review checklist for future `recv`s that persist hidden cells: `sizeCache`/`state` must
   never be persisted).
2. (scope) The claim holds for `Server.Serve`'s HTTP/2 transport with etcd's codec or grpc's default codec, the
   configurations `grpcProtoCodec`/`Server.Serve`'s axiom cover. A program-registered codec that aliased its input
   buffer would break it, but `CustomCodec.spec` requires `grpcProtoCodec c` (an opaque axiom Prop, not reviewed
   here): its meaning should include "unmarshals by copying" if it does not already.
3. (docstring) `pbAuthEnableRequest`'s docstring says "the decoder's fresh struct": accurate for grpc's generated
   handler (`new(AuthEnableRequest)`), which is what makes the persistence true; fine as is.

## README row (for `notes/axiom-review/README.md`, if committed as `authenable-reg-uf.md`)

```
| [authenable-reg-uf](authenable-reg-uf.md) | `pbAuthEnableRequestT_reg` with kvscw-r1d's `pbAuthEnableRequest.recv` (`fd02a43004`: the decoded request's `unknownFields` `↦□` at some value, so grpc's trusted `grpcDecOk` claims them never written after `dec`) | **survives** (2026-12-06, fresh non-author review; Go `examples/axiomcx/authreg`, 4000 concurrent calls with 1..3000-byte unknown fields, etcd's `CustomCodec` codec, otelgrpc stats handler, `proto.Size` interceptor, etcd's `proto.Marshal(InternalRaftRequest{AuthEnable: r})`: 0 changed, PASS ×3 `-race`, go1.27.3; no Lean run): the decoders copy the bytes (`impl/decode.go:226-229`; `codecV0Bridge` materializes), the handler's `in` is fresh, no grpc/etcd code writes it after `dec`, and every proved writer spec needs the whole struct; note: `ReqSat` only checks satisfiability, it would also accept persisting `sizeCache`/`state`, which Go writes |
```

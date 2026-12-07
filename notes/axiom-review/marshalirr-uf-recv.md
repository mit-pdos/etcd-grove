# Is a server-decoded request's `unknownFields` a fresh cell at every level? (F1's fix, the `_reg` claims)

Non-author review (2026-12-06, for coordinator-E's condition on #84 7460644362) of what the gRPC request models'
`recv` now claim (`notes/specs-only/ledger.md`, "every level's `unknownFields` in `proto.MarshalIRR`'s pre"): the
server-side decoded message owns, read-only forever, its `unknownFields` cell and bytes at every level.

**Verdict: holds**, at the pins (grpc v1.84.0, protobuf-go v1.36.12, golang/protobuf v1.5.4, the etcd fork
`a86c6b48653c`; `examples/go.mod`), as long as nothing writes a decoded request afterwards (etcd's server never writes
`unknownFields`: no `SetUnknown`, `proto.Merge` or `Reset` on request messages; `DiscardUnknown` only in the HTTP JSON
gateway, `embed/serve.go:349`).

1. **Buffer reuse: no aliasing.** etcd's server uses its own codec (`grpc.CustomCodec(&codec{})`,
   `server/v3/etcdserver/api/v3rpc/grpc.go:46`; `Unmarshal` is golang/protobuf's `proto.Unmarshal`, `v3rpc/codec.go:27-29`),
   which grpc's `codecV0Bridge.Unmarshal` feeds `data.Materialize()` (grpc `codec.go:78`): a fresh `make([]byte, l)` and
   copy (`mem/buffer_slice.go:89-96`); the pooled buffer is freed after (`rpc_util.go:1061`). protobuf-go copies unknown
   fields into the message's own slice (`*u = append(*u, b[:n]...)` on a slice `Reset` made nil:
   `internal/impl/decode.go:226-229`, `codec_message.go:220-229`); `UnmarshalAliasBuffer` is set only for lazy decoding
   (`decode.go:46,63`), which no etcd proto uses. grpc's default codec would be safe for the same reason.
2. **No message pooling.** The generated handlers allocate each request (`in := new(PutRequest); dec(in)`,
   `etcdserverpb/rpc_grpc.pb.go:247`, every method alike); no `sync.Pool`/`RecvBufferPool`/`SharedBufferPool` in server/v3
   or api/v3.
3. **Nested messages fresh.** Singular message fields `reflect.New` when nil (`internal/impl/codec_field.go:183-184`),
   repeated elements each `reflect.New` (`codec_field.go:446`), oneofs `reflect.New(ot)` unless set by this decode
   (`codec_field.go:56-59`); each level appends into its own nil slice.

**Test** (`marshalirr-uf-recv-gotest/`, files suffixed `.txt` to keep them out of the Go build): a real grpc server
over TCP with etcd's `etcdserverpb`, two unknown fields at every level (payloads 3, 200 and 20000 bytes, the last over
grpc's 1 KiB pooling threshold), `TxnRequest`s nested 4 deep and `PutRequest`s, 16 goroutines × 200 requests; the
handler retains every message and a snapshot, and at the end every level's bytes equal the snapshot and no two cells
share a backing array; both etcd's codec and grpc's default; `-race` clean (`test-output.txt`). No positive control
(an aliasing codec) was built: the code reading is the main evidence.

**What would make it false**: a codec using `UnmarshalAliasBuffer`/lazy decoding without the copy, or message pooling.

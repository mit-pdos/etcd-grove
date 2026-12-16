# #94 pinC (helper grpc): the translate-closure rows of the grpc axioms (2026-12-16, zeldovich-proving-2)

The `closure` rows of `etc/pin-baseline.txt` (lean `321e2475bd5`) whose KEY is a grpc-family function: a
translated body that a class of the axiom pins (`via`) calls KEY, which was names-only. Each KEY below is now
translated (goose `translate`) or a trusted `opaque` (goose `trusted`, `TrustedCode/<pkg>.lean`), in a package
of the axioms' goose import closure, so that the axioms' own classes pin it (a package's `Assumptions` holds
its imports' `Assumptions`): no axiom's binders changed, no statement changed, no spec change.

Sources: the grpc model `models/grpc` (grpc-go v1.84.0, the files used here unchanged from upstream but
`mem/buffer_slice.go`'s `ReadAll`, its `MODEL:` label removal), go1.27.3 `compress/gzip`, the etcd fork
(`etc/goose.py`'s pin) `client/v3/credentials`.

| KEY | via | outcome | Go | new frontier |
|---|---|---|---|---|
| `grpc/internal/status.FromProto` | `grpc/status.FromError` | translated | `internal/status/status.go:86` | `proto.Clone` (translated, the protobuf model) |
| `*grpc/internal/status.Status.Proto` | `grpc/status.FromError` | translated | `internal/status/status.go:117` | `proto.Clone` |
| `grpc/internal/status.NewWithProto` | `*grpc.clientTransportStream.operateHeaders` | translated | `internal/status/status.go:49` | `proto.Unmarshal` (model), `fmt.Sprintf` (Perennial) |
| `grpc/encoding.GetCodec` | `grpc.getCodec` | translated | `encoding/encoding.go:147` | none (map lookup, type assertion) |
| `grpc/encoding.GetCodecV2` | `grpc.getCodec` | translated | `encoding/encoding_v2.go:78` | none |
| `grpc/internal/metadata.Validate` | `grpc.newClientStream` | translated | `internal/metadata/metadata.go:80` | `ValidatePair` (already translated) |
| `grpc/mem.NewWriter` | `grpc.compress` | translated | `mem/buffer_slice.go:237` | none |
| `grpc/mem.ReadAll` | `grpc.decompress` | translated | `mem/buffer_slice.go:249` | `NewWriter`, `NewBuffer`; `r.Read`, `pool.Get/Put`, `wt.WriteTo` are interface calls |
| `*grpc/mem.BufferSlice.Reader` | `grpc.decompress` | translated | `mem/buffer_slice.go:121` | `BufferSlice.Ref`/`Len` (translated) |
| `*grpc/mem.Reader.Close` | `grpc.decompress` | translated | `mem/buffer_slice.go:160` | `BufferSlice.Free` (translated) |
| `compress/gzip.NewReader` | `*grpc.gzipDecompressor.doWithMaxSize` | translated | `gunzip.go:92` | `Reader.Reset` (opaque) |
| `*compress/gzip.Reader.Reset` | same | **trusted opaque** | `gunzip.go:103` | itself |
| `*compress/gzip.Reader.Close` | same | **trusted opaque** | `gunzip.go:290` | itself |
| `*grpc/internal/backoff.Exponential.Backoff` | `*grpc.ClientConn.getTransportConn` | **trusted opaque** | `internal/backoff/backoff.go:56` | itself |
| `etcd/client/v3/credentials.NewTransportCredential` | `v3rpc.Server` | translated | `client/v3/credentials/credentials.go:29` | `grpc/credentials.NewTLS` (opaque) |
| (`grpc/credentials.NewTLS`, its callee) | | **trusted opaque** | `credentials/tls.go:222` | itself |

**Why the opaques.** `gzip.Reader.Reset` parses the gzip header (`readHeader`, `gunzip.go:174`, over `bufio`,
`hash/crc32` and `compress/flate`), and `Reader.Close` closes the `flate` decompressor held in a field of
`Reader`, whose struct type is not translated (its `Header` and `flate.Reader` fields; `compress/flate` is not
translated): decompression is `compress/flate`'s whole inflater. `Exponential.Backoff`'s only call is
`rand.Float64()` of `math/rand/v2` (`backoff.go:70`), which neither Perennial nor this repository translates
(the alternative frontier, `math/rand/v2.Float64` opaque in Perennial, is a std-lib change). `credentials.NewTLS`
copies and edits a `*tls.Config` (`applyDefaults`, `credinternal.CloneTLSConfig`, `tls.go:237`), and
`crypto/tls` is names only here. No axiom is about any of them.

**Not fixed here: the gate misclassifies two named interface types** (calls through an interface, which the
translate-closure rule does not count as entries; reported to the lead, not worked around):

- `grpclog.DepthLoggerV2.{Warningf,Infof,Error}` (5 rows): `logger` is `grpclog.Component(...)`'s result, of
  type `grpclog.DepthLoggerV2` (`models/grpc/grpclog/component.go:115`, `server.go:101`, `health/logging.go:23`), declared
  `type DepthLoggerV2 internal.DepthLoggerV2` (`grpclog/loggerv2.go:97`), an interface. Goose's fact is
  `UnderlyingDirectedEq grpclog.DepthLoggerV2.ty internal.DepthLoggerV2.ty` (a named type), and the interface
  literal is one step further (`internal.DepthLoggerV2.TypeAssumptions.underlying`); `etc/PinCheck.lean`'s
  `ulyIfaceFact?` takes only a right-hand side that renders as `InterfaceType`, so the chain is not followed.
- `grpc.BidiStreamingClient[WatchRequest, WatchResponse].{Send,Recv}` (6 rows): `wc pb.Watch_WatchClient`
  (`client/v3/watch.go:518`, `:781`), `type Watch_WatchClient = grpc.BidiStreamingClient[WatchRequest,
  WatchResponse]` (`api/etcdserverpb/rpc_grpc.pb.go:391`), a generic interface (`stream_interfaces.go`). Goose's
  fact is `∀ Req Res, UnderlyingDirectedEq (BidiStreamingClient.ty Req Res) (InterfaceType …)`; after
  `stripForalls` the key renders with `?` arguments, which `ulyIfaceFact?` refuses.

**Perennial keys** (`sync/atomic.OrUint64`, `strings.CutPrefix`, pinned by helper pstd in Perennial): no binder
added. The axioms already take them: `bridge.Assumptions` holds `sync.Assumptions`, which holds
`sync.atomic.Assumptions` (`Perennial/Code/sync.lean`, `import_atomic_Assumption`); `grpc.Assumptions` holds
`strings.Assumptions` (`Code/google_golang_org/grpc.lean`); the rows' `via` entries are pinned through those
same classes. They clear with the Perennial pin bump.

## Trusted changes

Four goose `trusted` entries, each an `opaque X.impl [GooseExts] [GoGlobalContext] : val` with no axiom about
it (the toml comments and docstrings are in the files):

- `Code/compress/gzip.toml`: `trusted = ["Reader.Reset", "Reader.Close"]` (`TrustedCode/compress/gzip.lean`);
- `Code/google_golang_org/grpc/internal/backoff.toml`: `trusted = ["Exponential.Backoff"]`
  (`TrustedCode/google_golang_org/grpc/internal/backoff.lean`);
- `Code/google_golang_org/grpc/credentials.toml`: `trusted = ["NewTLS"]`
  (`TrustedCode/google_golang_org/grpc/credentials.lean`).

Each with its empty `ManualProof/<pkg>.lean`. `client/v3/credentials` now imports `crypto/tls` (names only, the
type of `NewTransportCredential`'s parameter): its initializer proof and the deployments' package tables are
regenerated (`etc/gen-init.py`).

## Result (full run on the VM, 2026-12-16)

`lake build` green; `etc/pin-check.py --check`: 0 new findings, 44 stale `closure` baseline lines (the rows
above but the 11 gate-misclassified interface rows and the 6 Perennial-key rows); `etc/tcb-report.py --check`:
the four new opaques (`compress.gzip.Reader.{Reset,Close}.impl`,
`google_golang_org.grpc.credentials.NewTLS.impl`, `google_golang_org.grpc.internal.backoff.Exponential.Backoff.impl`)
NEW in the trust base, no axiom or `sorry` changed. Baselines not updated here (the lead's).

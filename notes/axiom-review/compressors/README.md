# Does leaving out gzip's registration change what a deployment does?

`google.golang.org/grpc/encoding/gzip`'s initializer registers a compressor in grpc's global table. The model leaves it out
(`etc/omitted-inits.txt`). Coordinator-E asked for the registration in the model, or for the compressor shown unreachable (#102, comment 8044798399).

**Answer: no program of the deployments asks grpc for a compressor, so the entry is never used.** Two steps are not mechanical (below).

grpc (v1.84.0) uses the table in two ways:

1. *It looks a name up* (`encoding.GetCompressor`, `IsCompressorNameRegistered`). The name is one the program gave (a call or connection option, a server
   option, `SetSendCompressor`), or one received in a `grpc-encoding` header, which grpc sends only when its own side was given a name.
2. *A client sends the registered names* in `grpc-accept-encoding` with each request. A grpc server reads them only in `SetSendCompressor` and
   `ClientSupportedCompressors`.

`etc/global-readers/run-compressors.sh member|k8s|etcdmain` (go1.27.3, the pins of `examples/go.mod` and `examples/k8s/dist/go.mod`, 2026-12-24) checks, for every
function reached from the entry points and from the package initializers:

- none is `UseCompressor`, `WithCompressor`, `WithDecompressor`, `RPCCompressor`, `RPCDecompressor`, `SetSendCompressor` or `ClientSupportedCompressors`;
- none writes a field that holds a compressor or its name, but eight functions of grpc, named in the script, that copy the name from such a field or from the
  header.

| run | entry points | result |
|---|---|---|
| `member` | etcd's members, orchestrators, client machines, the read-launch programs | none |
| `k8s` | the same members, k8s's orchestrators and nodes | none |
| `etcdmain` | etcd's own `etcdmain.Main`, all its subcommands included | none, outside `embed.newTracingExporter` |

The outputs are beside this file. The controls (`SetSendCompressor`; the option's own method) are reported. `go test` runs the check on toy packages: a
direct call, a goroutine, an option, an interface, a literal, a whole struct, a conversion, an option made at initialization.

**Not mechanical:**

- `embed.newTracingExporter` does reach `UseCompressor("gzip")` (OTLP's exporter). It is called only under `if srvcfg.EnableDistributedTracing`
  (`embed/etcd.go:242`), a flag that is false by default and that `Args` does not give. Read, not checked.
- That no `grpc-encoding` header arrives from elsewhere: the network extension's world is closed (no process outside the deployment dials a member). A
  foreign client that compresses is outside every theorem. There the real server answers, and the model's would refuse.

**Not covered:** writes and calls through reflection, `unsafe`, assembly and `linkname`; a program that reads `grpc-accept-encoding` out of a request's metadata
itself (etcd's own reads of metadata were searched as text: they take named keys, none of them this one); the single-process programs (`examples/etcd/all`, `examples/k8s/all`).

**A difference that stays.** The real k8s client programs link gzip, so their requests carry `grpc-accept-encoding: gzip`, and the model's do not. By the
check above no member's code reads the header, so no answer differs. The same holds of today's k8s theorems, before any of the start-up work.

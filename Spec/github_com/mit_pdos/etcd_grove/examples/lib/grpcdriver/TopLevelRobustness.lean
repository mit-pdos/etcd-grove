/- Lean-first (no Rocq counterpart).

# `lib/grpcdriver`: the top-level robustness result, stated

**gRPC's driver, closed** (`examples/lib/grpcdriver`, notes/library-drivers.md): two machines,
neither of which crashes -- the server (`cmd/server`: registers the driver's service `svc.Driver`,
written as protoc-gen-go-grpc generates one over protobuf's `StringValue`, on a `grpc.NewServer()`
and serves it at `Addr`) and the client (`cmd/client`: one `ClientConn`, unary calls and streams of
every kind from random goroutines with random payloads, metadata and contexts, then `Close` and a
call after it; it panics if an outcome contradicts what gRPC guarantees: the driver's sections
error-set, unary-reply, status-roundtrip, metadata, ctx-canceled, server-stream, client-stream,
bidi-stream, concurrent-calls, close) -- deployed at `grpcAddrs` (`DistDeploy`: the address valid, no
connection, no listener). In every execution of fewer than `grpcSteps` steps along which every
machine keeps fewer than `grpcThreads` live threads (the two bounds, with why, in
`TopLevelDefs.lean`), no thread of either machine is stuck and none has a top-level panic (`Robust`,
`Robustness/Statement.lean`), each machine a fresh Go process (`Robust`'s premise). Since the client
panics when a property of gRPC fails, this says each holds, under every fault the net extension
allows (cut, reset or delayed connections, refused dials).

**Premises**: the deployment's start (`DistDeploy`), an initial-state assumption (a plain condition on
the machines' initial state, written in the statement: `GRPC_BINARY_LOG_FILTER` empty on both, the Linux
extension's `(extLocal Fs.fsExt σ.world).env` (#80; env80 2026-12-02: gRPC's binary logging off, the path on
which grpc's `internal/binarylog` `init` is proved), the machines running over `[netExt, fsExt, reflectExt, clockExt]`
(`NetFs.kvraftExts`: the environment is the file extension's, so each machine's files start as `Fs.FsInit`
says, `Robust`'s initial-state premise)) and the
program's typing facts (the
commands' `Assumptions`, `go.BasicIntoValInj`; `net.FieldAssumptions` went with the Go-model net). What it rests on beyond the
proofs, besides the net extension's semantics and the grpc model's trusted claims: the trust-base
collection `etc/tcb-collections/grpcdriver.txt`.
Proved in `Proof/github_com/mit_pdos/etcd_grove/examples/lib/grpcdriver/TopLevelRobustness.lean`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.grpcdriver.TopLevelDefs

@[expose] public section

noncomputable section

set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Net

namespace github_com.mit_pdos.etcd_grove.examples.lib.grpcdriver

attribute [local instance] NetFs.kvraftExts NetFs.kvraftExtsSemantics NetFs.kvraftExtsInterp
  NetFs.kvraftExts_hasNet NetFs.kvraftExts_hasFs NetFs.kvraftExts_hasClock

/-- See the file header. -/
def grpcdriver_robust.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [srv_sem : cmd.server.Assumptions] [cli_sem : cmd.client.Assumptions]
    [go.BasicIntoValInj]
    (σs σc : state) (g : GlobalState),
    DistDeploy grpcAddrs (system σs σc) g →
    -- initial-state assumption: on every machine, the environment does not set `GRPC_BINARY_LOG_FILTER` (gRPC's binary logging off)
    (∀ m ∈ system σs σc, (extLocal Fs.fsExt m.2.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"") →
    Robustness.Robust [] (system σs σc) g grpcThreads grpcSteps

end github_com.mit_pdos.etcd_grove.examples.lib.grpcdriver
end Perennial

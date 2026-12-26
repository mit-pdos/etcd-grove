/-
Package initialization of `google_golang_org.grpc`
(item 8, 2026-10-17): its facts and trust-boundary axioms; its `wp_initialize'` is in
`InitLinked.lean` (2026-11-19: the proof applies other packages' `wp_initialize'` and
functions' proofs, so it is a linking module, CLAUDE.md "Import tiers").

Its fact (`grpcInit`, `cache/v3/Base.lean`): `EnableTracing` holds `false`, set at the program's start only (`EtcdGrove.fixCell`; #102, 2026-12-25); (#81 grpc
registry, 2026-12-03) (#81 nc, 2026-12-03) `logger` holds a
`*componentData` (`Component`'s result), read-only for good; (#81 group C, 2026-12-04)
`transportFailureCodes` holds its literal's codes (`grpcTransportFailureCodes`) and `errTransportClosing` its
`connectionError`, read-only for good; (#81 group C, 2026-12-04,
second) `errStreamDone`, `errHeaderListTooLarge`, `errMalformedFrame` hold their `*errorString`s,
`http2ErrConvTab` its literal's codes (`grpcHttp2ErrConvTab`) and `grpcStatusDetailsBinHeader` its constant,
read-only for good; (#81 stage A11, 2026-12-04)
`errIllegalHeaderWrite` holds a non-nil `*status.Error` with a gRPC status, read-only for good;
(#81 group C, 2026-12-04,
third) `http2ErrCodeNames` holds its literal's names (`grpcHttp2ErrCodeNames`), read-only for good;
(#81 group C, 2026-12-04,
fourth) `errConnClosing` holds its `*errorString` (with its message) and `ErrClientConnClosing` a non-nil
`*status.Error` with a gRPC status, read-only for good; `resolver`'s registry is frozen (`resolverRegistry`, `regFrozen`): its initializer
calls `internal/resolver/passthrough`'s and `unix`'s through their `_done` forms and, at its end, takes the
map out of `resolver`'s init-time invariant for good (`resolver_freeze`); and (W1,
2026-11-26) `metadataFromOutgoingContextRaw` holds `metadata.fromOutgoingContextRaw`,
`globalServerOptions` the nil slice and `defaultServerOptions` its literal (`grpcDefaultSrvOpts`), each
read-only for good. It runs `defaultServerOptions`' translated initializer, a struct literal of
constants (until then a goose `[[skip]]`). Its
initializer initializes its imports, allocates `EnableTracing` (`var EnableTracing bool`,
`trace.go:33` at v1.84.0: translated, no initializer, so its cell holds `false`), runs the
translated initializers of `errMalformedFrame`, `errStreamDone` and `errHeaderListTooLarge`
(`errors.New` of a constant: Perennial's `errors.wp_New_errorString`), `ErrClientConnClosing`
(`status.Error` of `codes.Canceled` and a constant: `status.Error.wp_linked`) and the slice literals of
codes `transportFailureCodes` and `http2ErrConvTab` (phase 7 S2 core, 2026-11-23: until then not
translated, goose `[[skip]]`), runs the
translated initializer of `metadataFromOutgoingContextRaw` (the type assertion of
`internal.FromOutgoingContextRaw`, which `metadata`'s fact says holds `metadata.fromOutgoingContextRaw`:
`grpc/internal/FromOutRaw.lean`, `wp_load_fromOutRaw`; phase 7 S2 core, 2026-11-23, until then a goose
`[[skip]]`), runs the untranslated initializers of its other variables (`X.init`, axioms of the translation), which the
trust-boundary axiom `opaqueInitsOk` says run without panicking, and its three translated `init`
functions (`dialoptions.go`, `rpc_util.go`, `server.go`; phase7-inits, 2026-11-25, until then the
trust-boundary axiom `initFuncsOk`), which store function values and closures in `internal`'s hook
variables, through `internal`'s invariants (`grpc/internal/Hooks.lean`); it allocates the slices the
closures append to (`globalDialOptions`, `globalPerTargetDialOptions`, `globalServerOptions`). (Until 2026-11-19 the cell
came from the trust-boundary axiom `DefaultBackoffConfig_init`.) Of the translated code only
etcd's `main` writes `EnableTracing` in a proof: `false`, before any package of `EtcdGrove.grpcFixers` is initialized and before its start is
over; a program that writes `true` (etcd's `embed` at log level debug, grpc-proxy `--debug`) gets no proof; it runs its translated initializer of `logger`, `grpclog.Component(...)` (phase7-inits batch 2,
2026-11-25, until then the trust-boundary axiom `opaqueInitsOk`; `Component`'s proof, through
`grpclog`'s fact). Since the grpc model's whole package is translated with its
bodies (grpc-model, 2026-12-02, #81 G0), it also runs the translated initializers of its other
variables: `errors.New` of constants (Perennial's `errors.wp_New_errorString`), `status.Error` of
constant codes other than `OK` (`status.Error.wp_linked`; the messages of `context.Canceled` and
`context.DeadlineExceeded` from `context`'s fact), `status.New(codes.OK, "")` (`status.New.wp_proofStatusAt`),
and literals.
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Perennial.Proof.bytes.Link
public import Perennial.Proof.context.Link
public import Perennial.Proof.encoding.binary.Link
public import Perennial.Proof.errors.Link
public import Perennial.Proof.fmt.Link
public import Perennial.Proof.io.Link
public import Perennial.Proof.math.Link
public import Perennial.Proof.strconv.Link
public import Perennial.Proof.strings.Link
public import Perennial.Proof.sync.Link
public import Perennial.Proof.sync.atomic.Link
public import Perennial.Proof.time.Link
public import Perennial.Proof.unicode.utf8.Link
public import Proof.compress.gzip.Init
public import Proof.encoding.base64.Init
public import Proof.go_etcd_io.raft.v3.Init
public import Proof.google_golang_org.grpc.backoff.Init
public import Proof.google_golang_org.grpc.channelz.Init
public import Proof.google_golang_org.grpc.codes.Init
public import Proof.google_golang_org.grpc.connectivity.Init
public import Proof.google_golang_org.grpc.credentials.Init
public import Proof.google_golang_org.grpc.credentials.insecure.Init
public import Proof.google_golang_org.grpc.encoding.Init
public import Proof.google_golang_org.grpc.encoding.proto.Init
public import Proof.google_golang_org.grpc.grpclog.Init
public import Proof.google_golang_org.grpc.internal.Init
public import Proof.google_golang_org.grpc.internal.backoff.Init
public import Proof.google_golang_org.grpc.internal.binarylog.Init
public import Proof.google_golang_org.grpc.internal.grpcsync.Init
public import Proof.google_golang_org.grpc.internal.grpcutil.Init
public import Proof.google_golang_org.grpc.internal.metadata.Init
public import Proof.google_golang_org.grpc.internal.resolver.passthrough.Init
public import Proof.google_golang_org.grpc.internal.resolver.unix.Init
public import Proof.google_golang_org.grpc.internal.serviceconfig.Init
public import Proof.google_golang_org.grpc.internal.stats.Init
public import Proof.google_golang_org.grpc.internal.status.Init
public import Proof.google_golang_org.grpc.internal.transport.networktype.Init
public import Proof.google_golang_org.grpc.keepalive.Init
public import Proof.google_golang_org.grpc.mem.Init
public import Proof.google_golang_org.grpc.metadata.Init
public import Proof.google_golang_org.grpc.peer.Init
public import Proof.google_golang_org.grpc.resolver.Init
public import Proof.google_golang_org.grpc.resolver.dns.Init
public import Proof.google_golang_org.grpc.serviceconfig.Init
public import Proof.google_golang_org.grpc.stats.Init
public import Proof.google_golang_org.grpc.status.Init
public import Proof.google_golang_org.grpc.tap.Init
public import Proof.net.Init
public import Proof.net.url.Init
public import Proof.os.Init
public import Perennial.Proof.errors.NewVar
public import Proof.google_golang_org.grpc.internal.FromOutRaw
public import Proof.google_golang_org.grpc.resolver.Registry
public import Proof.google_golang_org.grpc.internal.Hooks
public import Proof.google_golang_org.grpc.internal.status.Methods

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option linter.iris.dupNamespace false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial

/-- `x ∈ [a, ..., x, ...]`, linear in the list (`simp` overflows on the long ones). -/
local macro "mem_tac" : tactic =>
  `(tactic| repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

end Perennial

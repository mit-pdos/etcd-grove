/-
Package initialization of `go_etcd_io.etcd.client.v3`
(item 8, 2026-10-17): its facts and trust-boundary axioms; its `wp_initialize'` is in
`InitLinked.lean` (2026-11-19: the proof applies other packages' `wp_initialize'` and
functions' proofs, so it is a linking module, CLAUDE.md "Import tiers").

Its fact (`clientv3Init`, `cache/v3/Base.lean`): `noPrefixEnd` (`op.go`, translated:
`[]byte{0}`) and `defaultOptions` (`retry_interceptor.go`, translated since 2026-11-22: `&options{...}`
whose backoff function, `backoffLinearWithJitter`'s, returns; until then the trust-boundary axiom
`defaultOptions_init`), and its translated
`valCtxCh`, `zeroTime` (`time.Unix(0, 0)`, `time.Unix.wp_proof`: proved over Perennial's translation since
2026-11-20, until then a trust-boundary axiom) and
`maxBackoff`, and `LeaseResponseChSize` (`lease.go`, translated: `16`; until 2026-11-19 the
trust-boundary axiom `LeaseResponseChSize_init`), and the translated constants
`defaultUnaryMaxRetries`, `defaultStreamMaxRetries` and `defaultBackoffWaitBetween`
(`options.go`). (prove-smallinits, 2026-11-20) Its other variables' initializers are translated
too: the three `errors.New` errors, the call options (grpc's `WaitForReady`, `MaxCallSendMsgSize`,
`MaxCallRecvMsgSize`), `defaultCallOpts` (their slice) and `defaultBackoffJitterFraction` (until then
`opaqueInitsOk` and the trust-boundary axioms `defaultCallOpts_init`,
`defaultBackoffJitterFraction_init`). Its `init` function (`logger.go`: with `ETCD_CLIENT_DEBUG` set,
`grpclog.SetLoggerV2` of a zap logger) is trusted, its model an `opaque` body, `init.«0».impl`
(`TrustedCode/go_etcd_io/etcd/client/v3.lean`), which the trust-boundary axiom `init_0_implOk` says
returns (etcd-grove#94, 2026-12-15; until then names-only, the trust-boundary axiom `initFuncsOk`).
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Perennial.Proof.context.Link
public import Perennial.Proof.errors.Link
public import Perennial.Proof.fmt.Link
public import Perennial.Proof.io.Link
public import Perennial.Proof.log.Link
public import Perennial.Proof.math.rand.Link
public import Perennial.Proof.strings.Link
public import Perennial.Proof.sync.Link
public import Perennial.Proof.sync.atomic.Link
public import Perennial.Proof.time.Link
public import Proof.crypto.tls.Init
public import Proof.github_com.golang.protobuf.proto.Init
public import Proof.go_etcd_io.etcd.api.v3.authpb.Init
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.Init
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.Init
public import Proof.go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Init
public import Proof.go_etcd_io.etcd.api.v3.version.Init
public import Proof.go_etcd_io.etcd.client.pkg.v3.logutil.Init
public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.Init
public import Proof.go_etcd_io.etcd.client.v3.credentials.Init
public import Proof.go_etcd_io.etcd.client.v3.internal.endpoint.Init
public import Proof.go_etcd_io.etcd.client.v3.internal.resolver.Init
public import Proof.go_etcd_io.raft.v3.Init
public import Proof.go_uber_org.zap.Init
public import Proof.go_uber_org.zap.zapcore.Init
public import Proof.google_golang_org.grpc.Init
public import Proof.google_golang_org.grpc.codes.Init
public import Proof.google_golang_org.grpc.credentials.Init
public import Proof.google_golang_org.grpc.credentials.insecure.Init
public import Proof.google_golang_org.grpc.keepalive.Init
public import Proof.google_golang_org.grpc.metadata.Init
public import Proof.google_golang_org.grpc.peer.Init
public import Proof.google_golang_org.grpc.status.Init
public import Proof.os.Init
public import Perennial.Proof.errors.NewVar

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

section opaqueInits
namespace go_etcd_io.etcd.client.v3
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The trust boundary: `go_etcd_io.etcd.client.v3`'s `init` (`init.«0»`) returns.** Its body is the
`opaque` `init.«0».impl` (`TrustedCode/go_etcd_io/etcd/client/v3.lean`: with `ETCD_CLIENT_DEBUG` set, `grpclog.SetLoggerV2` of a zap logger, untranslated), an uninterpreted constant the same in every
semantics instance, to which the package's `Assumptions` pin the function table (`init.«0»_unfold`).
Go runs it at program start, and etcd starts, so it returns without panicking: without
`ETCD_CLIENT_DEBUG` it does nothing; with it, `ClientLogLevel` falls back to `info` on an invalid level
(`log.Print`), `CreateDefaultZapLogger` builds zap's JSON logger over `stderr` (no file opened, so no
error), and `grpclog.SetLoggerV2` stores in `grpclog/internal`'s logger variables, write-only hook cells
(`grpclogInternalInit`). The axiom mentions no table entry, so no instance can refute it by binding `init.«0»` to another
body (as vasnesterov/etcd-grove `Audit/NoGoSemantics.lean` refuted `initFuncsOk`, its form until
2026-12-15, etcd-grove#94); `init_0_implOk_witness` is its model. -/
axiom init_0_implOk [sem : go.Semantics] :
    {{ (True : IProp GF) }} (App (Val init.«0».impl) (Val #())) {{ RET #(); True }}

/-- **`init_0_implOk` has a model.** The same triple, of the witness body `λ: <>, #()` in place
of the `opaque` `init.«0».impl`, holds in every instance: interpreting the opaque as the witness
turns the axiom into this theorem. -/
theorem init_0_implOk_witness :
    {{ (True : IProp GF) }} (App (Val (λ: <>, #() : val)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ
  itrivial

end go_etcd_io.etcd.client.v3
end opaqueInits

end Perennial

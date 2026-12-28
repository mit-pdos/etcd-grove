/-
The proof of `Spec/google_golang_org/grpc/Server__Serve.lean`: a trust-boundary axiom (phase 7 S2's
interface, 2026-11-24; per-type stage B, B1b, to then a theorem over the trusted model
`Server.Serve.impl := model.Serve` and its leaves' axioms, `acceptRun`, `acceptRunConns`, `respond`,
`finishStream`, now retired). Reviewed in `notes/axiom-review/s2-interface.md`.
-/
module

public import Spec.google_golang_org.grpc.Server__Serve

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **Trust boundary**. grpc-go v1.84's `Serve(lis)` (the model's
`Serve` → `handleRawConn` → `serveStreams` → `HandleStreams` → `handleStream` → `processRPC`) serves
every connection accepted on `lis`, and every byte it writes on a connection to `a` meets `a`'s
acceptor protocol (`grpcSrvPI Svc`) given that the dialer met `grpcCliPI Svc`. (2026-12-01, the
wildcard form `grpcServeTokOn`, quepaxa-plain plan §9 axiom 10: `lis` listens at `la`, a valid
address or a wildcard such as `"0.0.0.0:p"`, and every valid address `b` it takes, `lisAccepts la b`,
serves `Svc`, `grpcLisAt la Svc`; the claim is then on every connection to such a `b`, which is every
connection `lis` accepts: grpc's `Serve` serves what `lis.Accept()` returns whatever local address it
was dialed to, which it records only in the handler's `peer.LocalAddr` and in channelz's listener
name, never dispatching on it; Go test `examples/stdlib/grpcwild`.) A unary call of a
method with an entry `e` runs Go's handler for it (`grpcServes`) on the request the call's deposit
holds, with the deposit `e.spec md m Φ Ψe` at the run's incoming metadata, and the reply's `Φ m'`
(or `Ψe d` for a handler's description `d`) is what the attempt gets back; a method without an entry
gets `Unimplemented`. A stream of a method with a
stream entry `e` runs Go's stream handler for it (`grpcServes`' stream clause) as `ClientConn.NewStream`'s
axiom pairs it: both ends share the stream's names `γ`; the dispatched metadata is an attempt's; the
client learns the dispatch `(a, md)` with each response (`streamDispIs`), and the handler is given `md`
through its context; the handler is given its specification at its content family, and its
responses' content converts to the entry's `dn₀ md γ`, which the client receives; messages are
delivered in order, intact, once; a server `SendMsg` after the status may return `nil` undelivered
(R3). A unary call of a stream's name and a stream of a unary method's name are excluded by the kind
clauses (C3 and its mirror). One run per deposit or stream: one stream per connection, dispatched
once; transparent retry only of a refused, undispatched first attempt; no retry policy
(`grpcResolverAt`). A head naming no entry is written only by `Invoke`/`NewStream`, which take an
entry. Both protocols are opaque: no program but grpc's transport writes more on a connection to `a` than a prefix
of the client preface, or learns more of what it reads than `grpcCliPI_first` says, which is the model's claim "both ends run the model" (`models/README.md`). Under
`grpcRepliesFit`, or (grpc-trusted-T, T9, 2026-11-24; retired by decision B's W3) with every reply a
handler of `Svc` can send bounded by the model it sends it through (`SendBounded`: a reply a handler
sends is one its reply model's `send` holds of, `grpcServes`, `grpcRunOkMd`, the stream run's `SendMsg`;
below `grpcReplyMax` it marshals). On a machine of at most `2 ^ 30` threads (the spec's
`ThreadBoundLe GF (2 ^ 30)`, 2026-12-03, review r14: the model's `serveWG`/`handlersWG` counters stay
below `2 ^ 31`, `handlersWG`'s since F4 (2026-12-04) because the run contracts give a run its token
without the top level, which backs the goroutine's unit, `InvGrpcHandlersWG.lean`;
`notes/specs-only/ledger.md`). (pinE grpcerr, 2026-12-16, #94) The errors grpc itself hands a handler
or a stats handler carry their dynamic types: `dec`'s and the raw stream's `RecvMsg`/`SendMsg` errors
are of `srvStreamErrTy`'s types (`*status.Error`, `*errors.errorString`, the model's
`connectionError`), a stream error's tree is the error alone (`streamErr`), and `stats.End`'s error is
a `*status.Error` (`rpcEvIs`); the model's file:line are in those definitions' docstrings and in
`notes/axiom-review/pinE-grpcerr.md`.
(2026-12-23, #91) It takes the reflection and clock extensions: the translated body's operations on them have
no step without them (`notes/specs-only/ledger.md`). Its spec asks for grpc's package initialization since the same
day. (Real start-up, T2b, 2026-12-24, the contract form `grpcServeTokLis`: `lis` may be a listener of any type that meets
`lisServe`. grpc uses it only as `Proof/net/ListenerOk.lean`'s header lists. An `Accept` error that is temporary is retried,
another returned; a close by another thread makes `Accept` fail, and `Serve` return. Case by case:
`notes/axiom-review/serve-any-listener.md`. **Not covered: a client address that also serves HTTP/1 clients** (etcd's client port
behind cmux, `embed/serve.go:207,213`): an address has one protocol, so the claim is of an address whose clients are all gRPC's.)
(2026-12-26, approved, #102 8088818225) Stated over `grpc.Server.Serve.specStop`: once `Serve` has returned, `gs.Stop()` may be called once. The
statement until then, `grpc.Server.Serve.spec`, is the theorem `grpc.Server.Serve.wp_proofSpec`.
**Not covered: `Stop` or `GracefulStop` while `Serve` still runs**, which is how a server is usually stopped.
`Stop` runs the connections' `Close` on its caller's goroutine, holding the server's lock. The listener contract allows it (`connMethodsOk`: any
thread, any number of times). Handlers and stats handlers may still run after `Stop` returns; they see what a lost connection gives.
Partial correctness: `Stop` waits for every connection's goroutine, and does not return if one never ends (a handler that calls `Stop` under
`WaitForHandlers`; a call that arrives through `ServeHTTP` meanwhile).
(2026-12-28, K-a2) Its message premises let a model's bytes be tied to one marshal's calls in their order, not to each call alone
(`ProtoMsg.CodecOk`, `StreamMsg.CodecOk`, its third alternative). So this axiom also assumes that grpc marshals a reply and each message a handler sends by
`PbModelSize(false)`, `PbModelSize(true)`, `PbModelAppend(b, true)`, on one goroutine, on a message nobody changes in between: `codecV2.Marshal`
(grpc v1.84.0 `encoding/proto/proto.go:43-83`) over `modelMarshal` (`models/protobuf-go/proto/model.go:106-124`), and binary
logging's own `proto.Marshal` (`internal/binarylog/method_logger.go:243,283`), which starts with its own size pass. -/
axiom grpc.Server.Serve.wp_proof [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [_root_.Perennial.context.Assumptions] [_root_.Perennial.google_golang_org.grpc.Assumptions] : grpc.Server.Serve.specStop (GF := GF) (hG := hG)

open Iris.ProofMode in
/-- `grpc.Server.Serve.spec` from the axiom: the call of `Stop` is dropped. -/
theorem grpc.Server.Serve.wp_proofSpec [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [_root_.Perennial.context.Assumptions] [_root_.Perennial.google_golang_org.grpc.Assumptions] :
    grpc.Server.Serve.spec (GF := GF) (hG := hG) := by
  intro _ gs lis a Svc
  iintro %Φ Hp HΦ
  iapply grpc.Server.Serve.wp_proof gs lis a Svc $$ Hp
  inext
  iintro %err -
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial

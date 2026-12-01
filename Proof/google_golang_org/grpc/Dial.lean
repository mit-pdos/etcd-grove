/-
Proof of `Spec/google_golang_org/grpc/Dial.lean`: a trust-boundary axiom (`notes/quepaxa-plain-plan.md`
§9, axiom 9; pending Upamanyu's approval and an `axiom`-skill review). Lean-first (no Rocq counterpart).
-/
module

public import Spec.google_golang_org.grpc.Dial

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

/-- **Trust boundary**: grpc's `Dial` (`clientconn.go`, v1.84.0; the model `models/grpc` keeps it,
`clientconn.go:195-260`).

*What the Go does.* `Dial(target, opts...)` is `DialContext(context.Background(), target, opts...)`,
which prepends `withDefaultScheme("passthrough")` and `WithLocalDNSResolution()` to the options, calls
`NewClient`, then `cc.exitIdleMode()`, and returns at once unless `WithBlock` was given (no
`GrpcDialOpt` sets it). `NewClient` applies the options in order, parses the target and looks its
scheme up: a target whose first byte is a digit has no scheme for `url.Parse` (a scheme starts with a
letter; `"127.0.0.1:7627"` fails to parse, its first path segment holding a colon), so grpc retries
with the default scheme, `passthrough:///target`, whose builder is the global one
`internal/resolver/passthrough` registers at init (no `WithResolvers` option, which would be looked up
first) and whose endpoint is `target` itself (`passthroughByteOk` bytes: `url.Parse` keeps the path
verbatim); the passthrough resolver reports the one address `target` and no service config. Its error
paths: no transport credentials (`errNoTransportSecurity`; excluded: `.transportCreds ∈ ds`), per-RPC
credentials requiring transport security with insecure ones (excluded: `credsOfDial ds = []`), an
unparsable or unresolvable target, an empty endpoint (excluded by the target's form), a credentials
bundle conflict (no `GrpcDialOpt` sets a bundle), and `exitIdleMode` on a closed connection (the
connection is fresh). So the error is `nil`, unconditionally, and the connection is `NewClient`'s
success at `addrs = [target]` (`grpc.NewClient.spec`, `dialPassthrough`'s form with the default
scheme in place of the explicit one), with no per-RPC credentials (`connCredsOk conn []`).

*Why an axiom, not a proof over the model.* `Dial`'s body calls `NewClient`, itself the axiom
`grpc.NewClient.wp_proof`, whose post (the opaque `grpcConn`) gives no points-to of `cc`, so neither
`exitIdleMode`'s body nor the read of `cc.dopts.block` can be run in a proof. It becomes a theorem when
`NewClient` is proved over the model (`grpcConn` defined from `cc`'s fields).

*Evidence.* `examples/dsverify/quepaxa/examples/raxospb/dial_test.go`, against grpc-go v1.84.0 and
against the model (`models/grpc/gomodel.py examples/dsverify/quepaxa test ./examples/raxospb -run
TestDial`, `GOWORK=off`): `Dial(t, WithInsecure())` returns a nil error and a connection at once with
nobody listening, for targets `127.0.0.1:<free port>`, `127.0.0.1:7627`, `10.255.255.1:9`,
`1.2.3.4:65535`, `127.0.0.1:1`, keeping the target (`Target()`) and resolving it through
`passthrough:///t` (`CanonicalTarget()`); a connection dialed before the server listens carries a call
of QuePaxa's `Consensus.ESP` once a server serves at `t`. -/
axiom grpc.Dial.wp_proof : grpc.Dial.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial

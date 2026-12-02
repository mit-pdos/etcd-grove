/-
**Trust boundary**: `(*ClientConn).exitIdleMode()` builds the connection's resolver, without error on a
passthrough dial (an axiom; see `Spec/google_golang_org/grpc/ClientConn__exitIdleMode.lean`;
quepaxa-dial, 2026-12-01, `notes/quepaxa-plain-plan.md` §8, `grpc.Dial` per option (b); review notes
`notes/axiom-review/grpc-exitIdleMode.md`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.google_golang_org.grpc.ClientConn__exitIdleMode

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

/-- **Trust boundary**: grpc's `(*ClientConn).exitIdleMode()` (v1.84.0, the version etcd's `go.mod`
pins: `clientconn.go:392-421`; the model `models/grpc/model_clientconn.go:158-189`, which grpc is
translated from).

*What the Go does.* It returns `errConnClosing` if the connection is closed (grpc-go: `cc.conns ==
nil`; the model: `cc.streams == nil`, which `Close` sets and nothing resets); the model returns `nil`
at once if the connection is no longer idle (an earlier call built its resolver); otherwise it sets
the connectivity state to `Connecting` and builds the resolver: `cc.resolverBuilder.Build(
cc.parsedTarget, wrapper, opts)` (grpc-go: `ccResolverWrapper.start`, through its serializer, and
through the proxy-delegating resolver `delegatingresolver.New` unless `WithNoProxy` or a custom
dialer), returning `"failed to start resolver: " + err` if that fails. No panic: the locks are the
connection's own, the state manager is `NewClient`'s, and the builder is the one `NewClient` found.

*Why no error when `noErr`.* `grpcConnFresh conn noErr` is made only by `NewClient`'s axiom, with
`noErr := dialNoErr ds target`, and is held until the connection's facts (`grpcConn`, which
`ClientConn.Close` takes) are released: so `Close` has not run, and `errConnClosing` is excluded.
`dialNoErr` says the builder is grpc's global `passthrough` (`internal/resolver/passthrough`,
`passthrough.go:33-43`), whose `Build` fails only on an empty endpoint (`target.Endpoint() == ""`
with no custom dialer), excluded by `dialPassthrough`/`dialDefaultPassthrough` (a non-empty address of
bytes `url.Parse` keeps), and otherwise starts a resolver that reports the one address and returns
`nil`. Called again, it returns `nil` (the model: not idle; grpc-go: the builder is rebuilt, `nil`
again). In grpc-go with the proxy on (no `WithNoProxy`), `delegatingresolver.New` also reads the
process environment's proxy variables (`proxyURLForTarget`, `HTTPS_PROXY`/`https_proxy`, `NO_PROXY`),
which never fails: go1.27.3's `golang.org/x/net/http/httpproxy` (`config.init`, vendored) drops a
proxy value that does not parse (`if parsed, err := parseProxy(..); err == nil`), so `ProxyFunc`
returns no error (h64 measured `Dial` with `HTTPS_PROXY` set to `"http://[bad"` and `"::"`: no error).
The model reads no proxy variable (as `NewClient`'s axiom, `.noProxy`); a valid proxy variable still
re-routes grpc-go's connections, which is about `grpcConn`'s addresses, not about this error.

*Evidence.* `examples/dsverify/quepaxa/examples/raxospb/dial_test.go` (`TestDialExitIdle`), against
grpc-go v1.84.0 and the model (`models/grpc/gomodel.py examples/dsverify/quepaxa test
./examples/raxospb`, `GOWORK=off`): `Dial`/`DialContext` (which return `exitIdleMode`'s error,
wrapped) return no error for passthrough targets, explicit and by the default scheme, with nobody
listening, and the error `"passthrough: received empty target in Build()"` for an empty endpoint;
and the model's package test `models/grpc/model_exitidle_test.go` calls `exitIdleMode` directly:
`nil` on a fresh connection to `passthrough:///127.0.0.1:1` and to `127.0.0.1:1` with the default
scheme `passthrough`, `nil` again on a second call, the build error on `passthrough:///`, and
`errConnClosing` after `Close` (which `grpcConnFresh` excludes). -/
axiom grpc.ClientConn.exitIdleMode.wp_proof : grpc.ClientConn.exitIdleMode.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial

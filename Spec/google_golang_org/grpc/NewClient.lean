/-
`grpc.NewClient(target, opts...)` (grpc's `clientconn.go`, names only; item 5, client construction): a
client connection, the producer of `grpcConn` (`Proof/google_golang_org/grpc/InvDial.lean`).
Lean-first (no Rocq counterpart).
-/
module

public import Proof.google_golang_org.grpc.InvDial
public import Proof.net.url.ParseDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- Under `NewClient`'s precondition, a target that parses and options that set insecure
transport credentials with no per-RPC credentials rule out both sources of errors. This
covers etcd's manual resolver, including the fresh one used by Maintenance. -/
def dialTargetNoErr (ds : List GrpcDialOpt) (target : GoString) : Prop :=
  (∃ r, net.url.parseURL target = .ok r) ∧ credsOfDial ds = [] ∧
    ∃ tc, (ds.filterMap GrpcDialOpt.credsSetOf).getLast? = some (some tc) ∧ insecureCredsIs tc

/-- **`grpc.NewClient(target, opts...)`** with dial options doing `ds` (`dialOptsAt`), whose target
resolves to the addresses `addrs` (`dialTargetOk`: through the dial's one resolver `rb`, which resolves
the target's scheme to `addrs`, `grpcResolverAt`, taken: the resolver's state is the connection's from
then on; or through grpc's `passthrough` resolver to the one address of a `passthrough:///a` target),
returns a connection that reaches the servers at `addrs` (each attempt one of them) with the unary
interceptor chain the options set (`unaryIcsOf ds`: the last `WithUnaryInterceptor`'s) and no default
call options (`grpcConn`), dialed with the options `connOptsOf ds` (`grpcConnOpts`: its unary and stream
interceptors and per-RPC credentials, from which `ClientConn.NewStream` states its streams), or an error
(an unparsable target, no transport credentials, ...). Since the auth plan's C1 (2026-10-28): given the
contract `Q` of the per-RPC credentials the options add (`perRPCCredsOk`, for each of `credsOfDial ds`),
what they return to the connection's attempts (`connCredsOk`; every attempt is after the dial, so after
the contract holds). Since 2026-11-23 (#24's S2 signatures): the credentials' contract holds for the
resources of a family `Ok`, and the connection's calls take one of them from their callers
(`grpcConn … Ok`). (grpc-trusted-T, T7, 2026-11-24) Any stream interceptor (until then etcd's, and one,
`dialOk`), the passthrough resolver, and the connection's options in the post. (quepaxa-dial,
2026-12-01, `grpc.Dial` per option (b): what `DialContext`'s proof needs of `NewClient`) A third form
of target, a passthrough one by the dial's default scheme (`dialDefaultPassthrough`); no error when
the dial is `dialNoErr` (insecure credentials, no per-RPC credentials, a passthrough target with a
non-empty endpoint); the connection's `dopts.block` field, read-only, `false` (no descriptor sets it,
and only `NewClient` writes `dopts`); and the connection's facts are released by giving up the token
`grpcConnFresh conn addrs (dialNoErr ds target)`, which `ClientConn.exitIdleMode` takes before (so that it
runs on a connection nothing else holds, which cannot have been closed). (#81 group D, 7368216112,
2026-12-03) The release is an update: as a plain wand to persistent facts it gave no exclusivity (`F ∗
(F -∗ G) ⊢ G ∗ F`), so a client could `Close` the connection and still call `exitIdleMode` with the token. (2026-12-02,
`notes/axiom-review/grpc-creds-peer.md`) Only with grpc's insecure transport credentials (`dialCredsInsecure`: the
last option setting them is `WithInsecure()` or `WithTransportCredentials(c)` of
`insecure.NewCredentials()`'s `c`): the peer `ClientConn.Invoke` writes (`grpcWrotePeer`) is theirs;
until then a dial with any credentials was covered. (#81 nc2, 2026-12-03, ledger "`grpc.NewClient.spec` is
unprovable for … a default scheme `url.Parse`'s model excludes", the standing rule, 7392126015) Every default
scheme the options set (`withDefaultScheme(s)`, `.defaultScheme s`) is a lower-case scheme (`grpcSchemeOk`):
`NewClient` parses `s + ":///" + target` when the target does not parse, and for a scheme such as `http://[`
`url.Parse` reaches its IP-literal branch, which the translation leaves out (stuck); grpc's only caller of
`withDefaultScheme` passes `"passthrough"`. A target and options satisfying `dialTargetNoErr`
also exclude failure at construction, without any promise that a later RPC succeeds. (#102, 2026-12-25) The dial
uses no proxy (`grpcDialDirect`: `WithNoProxy()`, a loopback literal, or no proxy variable in the environment);
until then the spec said nothing of it, and a proxied connection's `CONNECT` was not grpc's client protocol. (#102, 2026-12-25) grpc's `EnableTracing` is `false`
for good (`tracingOff`). -/
abbrev grpc.NewClient.spec : Prop :=
  ∀ (target : GoString) (sl : GoSlice) (ds : List GrpcDialOpt) (rb : GoInterface)
    (scheme : GoString) (addrs : List GoString) (Ok : IProp GF → Prop) (Q : GrpcMd → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ tracingOff ∗ dialOptsAt sl ds ∗
      ⌜dialCredsInsecure ds⌝ ∗ ⌜∀ s, GrpcDialOpt.defaultScheme s ∈ ds → grpcSchemeOk s⌝ ∗
      dialTargetOk ds target rb scheme addrs ∗
      ([∗list] pc ∈ credsOfDial ds, perRPCCredsOk pc Ok Q) ∗ grpcDialDirect ds target }}
    (App (App (Val (@! google_golang_org.grpc.NewClient)) (Val #target)) (Val #sl))
  {{ (conn : Loc) (err : GoInterface), RET (PairV #conn #err);
      (⌜err = GoInterface.nil⌝ ∗ grpcConnFresh conn addrs (dialNoErr ds target) ∗
          (grpcConnFresh conn addrs (dialNoErr ds target) ={↑grpcConnN}=∗
            grpcConn conn addrs (unaryIcsOf ds) [] Ok ∗
            connCredsOk conn (credsOfDial ds) Q ∗ grpcConnOpts conn (connOptsOf ds)) ∗
          conn.[google_golang_org.grpc.ClientConn, go!"dopts"].[google_golang_org.grpc.dialOptions,
            go!"block"] ↦□ false) ∨
        ⌜err ≠ GoInterface.nil ∧ ¬ dialNoErr ds target ∧ ¬ dialTargetNoErr ds target⌝ }}

end spec

end EtcdGrove
end Perennial

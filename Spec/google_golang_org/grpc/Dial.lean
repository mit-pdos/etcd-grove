/-
`grpc.Dial(target, opts...)` (grpc's `clientconn.go`, names only; deprecated in grpc-go, supported
throughout 1.x: QuePaxa's `setupgRPC` dials its recorders with it). Lean-first (no Rocq counterpart).
-/
module

public import Proof.google_golang_org.grpc.InvDial
public import Proof.google_golang_org.grpc.InvGrpc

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

/-- **`grpc.Dial(target, opts...)`, non-blocking, to a target grpc resolves to itself**: dial options
doing `ds` (`dialOptsAt`) that set transport credentials, no resolver (`WithResolvers` would be looked
up first) and no per-RPC credentials, and a target of `passthroughByteOk` bytes whose first byte is a
digit (`url.Parse` finds no scheme in it, so `Dial`'s default scheme applies: grpc dials
`passthrough:///target`, whose resolver reports the one address `target`). Returns no error and a
connection that reaches the server at `target` with the unary interceptor chain the options set
(`unaryIcsOf ds`) and no default call options, whose attempts carry no per-RPC credentials
(`connCredsOk … []`), dialed with the options `connOptsOf ds`: `grpc.NewClient.spec`'s success at
`addrs = [target]`, without its error branch. -/
abbrev grpc.Dial.spec : Prop :=
  ∀ (target : GoString) (sl : GoSlice) (ds : List GrpcDialOpt) (Ok : IProp GF → Prop),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ dialOptsAt sl ds ∗
      ⌜(∀ rbs, GrpcDialOpt.resolvers rbs ∉ ds) ∧ GrpcDialOpt.transportCreds ∈ ds ∧
        credsOfDial ds = [] ∧ (∀ b ∈ target, passthroughByteOk b) ∧
        ∃ (b : w8) (rest : GoString), target = b :: rest ∧ 48 ≤ b.toNat ∧ b.toNat ≤ 57⌝ }}
    (App (App (Val (@! google_golang_org.grpc.Dial)) (Val #target)) (Val #sl))
  {{ (conn : Loc) (err : GoInterface), RET (PairV #conn #err);
      ⌜err = GoInterface.nil⌝ ∗ grpcConn conn [target] (unaryIcsOf ds) [] Ok ∗
      connCredsOk conn [] (fun _ => iprop(True)) ∗ grpcConnOpts conn (connOptsOf ds) }}

end spec

end EtcdGrove
end Perennial

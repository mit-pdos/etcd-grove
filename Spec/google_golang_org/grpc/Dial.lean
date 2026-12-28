/-
`grpc.Dial(target, opts...)` (grpc's `clientconn.go`, translated with its body since 2026-12-01,
quepaxa-dial: `grpc.Dial` per option (b), `notes/quepaxa-plain-plan.md` §8; until then names only, and
this spec an axiom; deprecated in grpc-go, supported throughout 1.x: QuePaxa's `setupgRPC` dials its
recorders with it). Lean-first (no Rocq counterpart).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcDialOk
public import Proof.google_golang_org.grpc.InvGrpc

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- **`grpc.Dial(target, opts...)`, non-blocking, to a target grpc resolves to itself**: dial options
doing `ds` (`dialOptsAt`) with grpc's insecure transport credentials (`dialInsecure`: the last option
setting them is `WithInsecure()`; until 2026-12-01 `.transportCreds ∈ ds`, which `WithTransportCredentials(nil)`
met, and with which grpc returns `errNoTransportSecurity`), no resolver (`WithResolvers` would be looked
up first), no default scheme of their own (only the unexported `withDefaultScheme` sets one) and no
per-RPC credentials, and a target of `passthroughByteOk` bytes whose first byte is a
digit (`url.Parse` finds no scheme in it, so `Dial`'s default scheme applies: grpc dials
`passthrough:///target`, whose resolver reports the one address `target`). Returns no error and a
connection that reaches the server at `target` with the unary interceptor chain the options set
(`unaryIcsOf ds`) and no default call options, whose attempts carry no per-RPC credentials
(`connCredsOk … []`), dialed with the options `connOptsOf ds`: `grpc.NewClient.spec`'s success at
`addrs = [target]`, without its error branch. The target's protocols admit gRPC's client preface
(`ccDialOk target`; #81's F1, 2026-12-04, ledger: `Dial` connects at once, as `DialContext`). The dial uses no proxy (`grpcDialDirect`; #102, 2026-12-25). (#102, 2026-12-25) grpc's `EnableTracing` is `false`
for good (`tracingOff`). -/
abbrev grpc.Dial.spec : Prop :=
  ∀ (target : GoString) (sl : GoSlice) (ds : List GrpcDialOpt) (Ok : IProp GF → Prop),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ tracingOff ∗ dialOptsAt sl ds ∗
      ⌜(∀ rbs, GrpcDialOpt.resolvers rbs ∉ ds) ∧ (∀ s, GrpcDialOpt.defaultScheme s ∉ ds) ∧
        dialInsecure ds ∧ credsOfDial ds = [] ∧ (∀ b ∈ target, passthroughByteOk b) ∧
        ∃ (b : w8) (rest : GoString), target = b :: rest ∧ 48 ≤ b.toNat ∧ b.toNat ≤ 57⌝ ∗
      ccDialOk target ∗ grpcDialDirect ds target }}
    (App (App (Val (@! google_golang_org.grpc.Dial)) (Val #target)) (Val #sl))
  {{ (conn : Loc) (err : GoInterface), RET (PairV #conn #err);
      ⌜err = GoInterface.nil⌝ ∗ grpcConn conn [target] (unaryIcsOf ds) [] Ok ∗
      connCredsOk conn [] (fun _ => iprop(True)) ∗ grpcConnOpts conn (connOptsOf ds) }}

end spec

end EtcdGrove
end Perennial

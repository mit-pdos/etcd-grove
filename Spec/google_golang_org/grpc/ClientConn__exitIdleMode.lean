/-
`(*grpc.ClientConn).exitIdleMode()` (grpc's `clientconn.go`, unexported, names only; quepaxa-dial,
2026-12-01, `grpc.Dial` per option (b): `DialContext` calls it on `NewClient`'s connection). The trust
boundary (an axiom, `Proof/google_golang_org/grpc/ClientConn__exitIdleMode.lean`). Lean-first (no Rocq
counterpart).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcDialOk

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

/-- **`conn.exitIdleMode()`** on a connection `NewClient` returned and nothing else holds yet
(`grpcConnFresh conn noErr`, given back): returns, with no error if `noErr` (the dial is
`dialNoErr`: its resolver builder is grpc's `passthrough`, with a non-empty endpoint), any error
otherwise. Since #81's F1 (2026-12-04; ledger) the model's resolver wrapper connects at once to each
address the resolver reports (`eagerDial`, as grpc-go's balancer), so the connection's addresses must
admit the client preface (`ccDialOk`), and `dialAddr` needs `errMalformedFrame`'s value: the premise
says it of the addresses of every view of the connection (`grpcConnCore`), as `grpcConnFresh` names
none (interim form: with `grpcConnFresh` exposing them, `[∗list] a ∈ addrs, ccDialOk a`). -/
abbrev grpc.ClientConn.exitIdleMode.spec : Prop :=
  ∀ (conn : Loc) (noErr : Prop) (mm : GoString),
  {{ grpcConnFresh (GF := GF) conn noErr ∗
      errors.newVar (GF := GF) google_golang_org.grpc.errMalformedFrame mm ∗
      □ (∀ (γ : GrpcConnNames) (addrs : List GoString) (ics : List GoFunc) (dopts : List GoInterface)
          (Ok : IProp GF → Prop),
        grpcConnCore conn γ addrs ics dopts Ok -∗ [∗list] a ∈ addrs, ccDialOk a) }}
    (App (Val (conn @!! go.GoType.PointerType google_golang_org.grpc.ClientConn.ty @!!
      go!"exitIdleMode")) (Val #()))
  {{ (err : GoInterface), RET #err; ⌜noErr → err = GoInterface.nil⌝ ∗ grpcConnFresh conn noErr }}

end spec

end EtcdGrove
end Perennial

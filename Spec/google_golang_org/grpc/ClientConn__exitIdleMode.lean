/-
`(*grpc.ClientConn).exitIdleMode()` (grpc's `clientconn.go`, unexported, names only; quepaxa-dial,
2026-12-01, `grpc.Dial` per option (b): `DialContext` calls it on `NewClient`'s connection). The trust
boundary (an axiom, `Proof/google_golang_org/grpc/ClientConn__exitIdleMode.lean`). Lean-first (no Rocq
counterpart).
-/
module

public import Proof.google_golang_org.grpc.InvDial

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

/-- **`conn.exitIdleMode()`** on a connection `NewClient` returned and nothing else holds yet
(`grpcConnFresh conn noErr`, given back): returns, with no error if `noErr` (the dial is
`dialNoErr`: its resolver builder is grpc's `passthrough`, with a non-empty endpoint), any error
otherwise. -/
abbrev grpc.ClientConn.exitIdleMode.spec : Prop :=
  ∀ (conn : Loc) (noErr : Prop),
  {{ grpcConnFresh (GF := GF) conn noErr }}
    (App (Val (conn @!! go.GoType.PointerType google_golang_org.grpc.ClientConn.ty @!!
      go!"exitIdleMode")) (Val #()))
  {{ (err : GoInterface), RET #err; ⌜noErr → err = GoInterface.nil⌝ ∗ grpcConnFresh conn noErr }}

end spec

end EtcdGrove
end Perennial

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
(`grpcConnFresh conn addrs noErr`, given back): returns, with no error if `noErr` (the dial is
`dialNoErr`: its resolver builder is grpc's `passthrough`, with a non-empty endpoint), any error
otherwise. Since #81's F1 (2026-12-04; ledger) the model's resolver wrapper connects at once to each
address the resolver reports (`eagerDial`, as grpc-go's balancer), so the connection's addresses must
admit the client preface (`ccDialOk`). -/
abbrev grpc.ClientConn.exitIdleMode.spec : Prop :=
  ∀ (conn : Loc) (addrs : List GoString) (noErr : Prop),
  {{ grpcConnFresh (GF := GF) conn addrs noErr ∗ [∗list] a ∈ addrs, ccDialOk a }}
    (App (Val (conn @!! go.GoType.PointerType google_golang_org.grpc.ClientConn.ty @!!
      go!"exitIdleMode")) (Val #()))
  {{ (err : GoInterface), RET #err; ⌜noErr → err = GoInterface.nil⌝ ∗ grpcConnFresh conn addrs noErr }}

/-- **`conn.exitIdleMode()`** on any connection at the names `γ` (`grpcConnCore`; c7, 2026-12-04: beside the
fresh-connection spec above, for `onCallBegin`, whose connection may have been closed since): returns `nil`,
the value of `errConnClosing` (a closed connection: `cc.streams` is `nil`), or a fresh `*errorString`
whose message is not `errConnClosing`'s (a failed `Build`: `"failed to start resolver: "`
and its error's message; not reached since `connBuilderOk`'s `Build` does not fail, 2026-12-22). The addresses must admit the client preface (`ccDialOk`), as above. -/
abbrev grpc.ClientConn.exitIdleMode.specCore : Prop :=
  ∀ (conn : Loc) (γ : GrpcConnNames) (addrs : List GoString) (ics : List GoFunc)
    (dopts : List GoInterface) (Ok : IProp GF → Prop),
  {{ grpcConnCore conn γ addrs ics dopts Ok ∗ [∗list] a ∈ addrs, ccDialOk a }}
    (App (Val (conn @!! go.GoType.PointerType google_golang_org.grpc.ClientConn.ty @!!
      go!"exitIdleMode")) (Val #()))
  {{ (err : GoInterface), RET #err; ⌜err = interface.nil⌝ ∨
      globalAddr google_golang_org.grpc.errConnClosing ↦□ err ∨
      ∃ (x : Loc) (msg : GoString), ⌜err = interface.mkOk
          (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x ∧
        msg ≠ (go!"grpc: the connection is closing" : GoString)⌝ ∗
        x.[_root_.Perennial.errors.errorString, go!"s"] ↦□ msg }}

end spec

end EtcdGrove
end Perennial

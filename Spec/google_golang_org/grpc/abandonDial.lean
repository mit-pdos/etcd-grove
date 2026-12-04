/-
`abandonDial(ch)` (the grpc model's `model_clientconn.go`): the attempt's result channel `ch`, a
future (`isFuture`, Perennial's `Chan/Idioms/Future`) with one pending contract `P` (the dialer
goroutine's `Fulfill`), whose reader is now `abandonDial` (`getTransportConn` stopped waiting): it
receives the result and closes its connection, if any. `P`'s result gives a connection that can be
closed (`dialConnOk`, `InvGrpcDialAddr.lean`).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcDialAddr
public import Perennial.Golang.Theory.Chan.Idioms.Future

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- See the file header. -/
abbrev grpc.abandonDial.spec : Prop :=
  ∀ (ch : Loc) (γ : FutureNames) (P : google_golang_org.grpc.dialResult → IProp GF),
  {{ isFuture (GF := GF) google_golang_org.grpc.dialResult γ ch ∗ Await γ [P] ∗
      (∀ r, P r -∗ dialConnOk (GF := GF) r.conn') }}
    (App (Val (@! google_golang_org.grpc.abandonDial)) (Val #ch))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial

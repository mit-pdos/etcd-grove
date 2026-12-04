/-
`modelChoose()` (the grpc model's `model_choose.go`, a choice point: its GooseLang body is the trusted
`modelChoose.impl`, `TrustedCode/google_golang_org/grpc.lean`): any boolean.
-/
module

public import Proof.google_golang_org.grpc.HeaderFields

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev grpc.modelChoose.spec : Prop :=
  {{ (True : IProp GF) }}
    (App (Val (@! google_golang_org.grpc.modelChoose)) (Val #()))
  {{ (b : Bool), RET #b; True }}

end spec

end EtcdGrove
end Perennial

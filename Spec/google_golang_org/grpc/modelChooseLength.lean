/-
`modelChooseLength(n)` (the grpc model's `model_choose.go`, a choice point: its GooseLang body is the
trusted `modelChooseLength.impl`, `TrustedCode/google_golang_org/grpc.lean`): the length the model
reports where grpc-go reports one of its HTTP/2 encoding (a head's HPACK size, `operateHeaders`'
`headerWireLength`).
-/
module

public import Proof.google_golang_org.grpc.HeaderFields

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `modelChooseLength(n)` returns some non-negative `int`. -/
abbrev grpc.modelChooseLength.spec : Prop :=
  ∀ (n : w64),
  {{ (True : IProp GF) }}
    (App (Val (@! google_golang_org.grpc.modelChooseLength)) (Val #n))
  {{ (i : w64), RET #i; ⌜0 ≤ sint.Z i⌝ }}

end spec

end EtcdGrove
end Perennial

/-
`modelChooseN(n)` (the grpc model's `model_choose.go`, a choice point: its GooseLang body is the
trusted `modelChooseN.impl`, `TrustedCode/google_golang_org/grpc.lean`): any index below `n` when
`n > 0`, else `0`.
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
abbrev grpc.modelChooseN.spec : Prop :=
  ∀ (n : w64),
  {{ (True : IProp GF) }}
    (App (Val (@! google_golang_org.grpc.modelChooseN)) (Val #n))
  {{ (i : w64), RET #i;
      ⌜(0 < sint.Z n → 0 ≤ sint.Z i ∧ sint.Z i < sint.Z n) ∧ (sint.Z n ≤ 0 → i = W64 0)⌝ }}

end spec

end EtcdGrove
end Perennial

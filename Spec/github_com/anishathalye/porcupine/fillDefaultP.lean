/- Lean-first (no Rocq counterpart).

`fillDefault(model)` (checker.go) of a model with a `Partition` (`isModelP`): it keeps the
`Partition`, and the filled model is `isModelFilled` as `fillDefault.spec`'s.
-/
module

public import Proof.github_com.anishathalye.porcupine.PartDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace porcupine

open Iris Iris.BI github_com.anishathalye.porcupine

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.anishathalye.porcupine.Assumptions]

/-- See the file header. -/
abbrev fillDefault.specP : Prop :=
  ∀ (σ : Type) (S : ModelSpec GF σ) (m : Model),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.anishathalye.porcupine ∗ isModelP S m }}
    (App (Val (@! github_com.anishathalye.porcupine.fillDefault)) (Val #m))
  {{ (m' : Model), RET #m'; isModelFilled S m' ∗ partSpec S m'.Partition' }}

end spec

end porcupine
end EtcdGrove
end Perennial

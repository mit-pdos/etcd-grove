/- Lean-first (no Rocq counterpart).

`CheckOperationsVerbose(model, history, timeout)` (porcupine.go) of a model with a `Partition`
(`isModelP`, `PartDefs.lean`): it answers `Illegal` only on a history that is not linearizable,
and `Unknown` only with a timeout (`checkOperations.specP`).
-/
module

public import Proof.github_com.anishathalye.porcupine.PartDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace porcupine

open Iris Iris.BI github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.anishathalye.porcupine.Assumptions]

/-- See the file header. -/
abbrev CheckOperationsVerbose.specP : Prop :=
  ∀ (σ : Type) (S : ModelSpec GF σ) (m : Model) (sl : GoSlice) (ops : List Operation)
    (dq : DFrac) (dur : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.anishathalye.porcupine ∗ context.isClosedchanInit ∗
      isModelP S m ∗ sl ↦*{dq} ops ∗ opsIoOk S ops ∗ ⌜HistOk ops⌝ }}
    (App (App (App (Val (@! github_com.anishathalye.porcupine.CheckOperationsVerbose))
      (Val #m)) (Val #sl)) (Val #dur))
  {{ (r : GoString) (info : LinearizationInfo), RET (PairV #r #info);
      ⌜r = go!"Ok" ∨ (r = go!"Illegal" ∧ ¬ Linearizable S.M (histOf ops)) ∨
        (r = go!"Unknown" ∧ 0 < sint.Z dur)⌝ }}

end spec

end porcupine
end EtcdGrove
end Perennial

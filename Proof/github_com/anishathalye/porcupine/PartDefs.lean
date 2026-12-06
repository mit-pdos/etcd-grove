/-
Lean-first (no Rocq counterpart).

# Porcupine: a model with a `Partition` (2026-12-06)

`isModel` asks `Partition = nil` (porcupine then checks the history as one partition). A model
whose `Partition` is not `nil` (`examples/etcd/dist/leasetiming`'s, by key) satisfies `isModelP`
instead: everything `isModel` asks of `Init`, `Step`/`StepContext`, `Equal`, `Hash`, and of
`Partition` its spec `partSpec`: it returns fresh slices, one per part, each part a history
`HistOk` (fewer than `2^32` parts, `checkParallel`'s goroutines) whose operations own what the model's `Step` needs, and **the parts are linearizable when
the history is** (the half of locality a split needs, `Restrict.lean`'s `linearizable_restrict`
for a keyed model). Then porcupine's `Illegal` still means the history is not linearizable
(`checkOperations.specP`); its `Ok` says only that every part is.
-/
module

public import Proof.github_com.anishathalye.porcupine.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace github_com.anishathalye.porcupine

open Iris Iris.BI Theory

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.anishathalye.porcupine.Assumptions]
variable {σ : Type}

/-- **`Partition(history)`'s spec** (see the file header). -/
def partSpec (S : ModelSpec GF σ) (f : GoFunc) : IProp GF :=
  iprop(∀ (sl : GoSlice) (ops : List Operation) (dq : DFrac),
    {{ sl ↦*{dq} ops ∗ opsIoOk S ops ∗ ⌜HistOk ops⌝ }}
      (App (Val #f) (Val #sl))
    {{ (r : GoSlice), RET #r; ∃ (psls : List GoSlice) (parts : List (List Operation)),
        r ↦* psls ∗ sl ↦*{dq} ops ∗
        ⌜psls.length = parts.length ∧ (∀ p ∈ parts, HistOk p) ∧
          (Linearizable S.M (histOf ops) → ∀ p ∈ parts, Linearizable S.M (histOf p)) ∧
          (parts.length : Int) < 2 ^ 32⌝ ∗
        [∗list] i ↦ psl ∈ psls, ∃ p, ⌜parts[i]? = some p⌝ ∗ psl ↦* p ∗ opsIoOk S p }})

instance partSpec_persistent (S : ModelSpec GF σ) (f : GoFunc) :
    Persistent (partSpec S f) := by unfold partSpec; infer_instance

/-- **A model with a `Partition`** (see the file header). -/
def isModelP (S : ModelSpec GF σ) (m : Model) : IProp GF :=
  iprop(⌜m.Partition' ≠ func.nil⌝ ∗ partSpec S m.Partition' ∗ initSpec S m.Init' ∗
    ((⌜m.StepContext' ≠ func.nil⌝ ∗ stepCtxSpec S m.StepContext') ∨
      (⌜m.StepContext' = func.nil ∧ m.Step' ≠ func.nil⌝ ∗ stepSpec S m.Step')) ∗
    isEqHash S m)

instance isModelP_persistent (S : ModelSpec GF σ) (m : Model) :
    Persistent (isModelP S m) := by unfold isModelP; infer_instance

end defs

end github_com.anishathalye.porcupine
end Perennial

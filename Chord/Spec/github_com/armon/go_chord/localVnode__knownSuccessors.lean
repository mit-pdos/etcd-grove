/- Lean-first (no Rocq counterpart).

`localVnode.knownSuccessors`'s spec (its caller holds `vn.mu`): reading the successors' field and slice,
the count `knownOf succs`: one past the last non-nil entry (0 if none).
-/
module

public import Chord.Proof.github_com.armon.go_chord.Defs


@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Net

namespace github_com.armon.go_chord

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

local notation "pkg" => pkg_id.github_com.armon.go_chord

/-- The count of the first \`i\` entries of \`l\` up to the last non-nil one: \`knownSuccessors\` after
\`i\` rounds. -/
def knownUpTo (l : List Loc) : Nat → Nat
  | 0 => 0
  | i + 1 => if l[i]? = some null then knownUpTo l i else i + 1

/-- One past the last non-nil entry of \`l\` (0 if none). -/
def knownOf (l : List Loc) : Nat := knownUpTo l l.length

theorem knownUpTo_le (l : List Loc) (i : Nat) : knownUpTo l i ≤ i := by
  induction i with
  | zero => simp [knownUpTo]
  | succ i ih => unfold knownUpTo; split <;> omega

theorem knownOf_le (l : List Loc) : knownOf l ≤ l.length := knownUpTo_le l l.length

/-- See the file header. -/
abbrev localVnode.knownSuccessors.spec : Prop :=
  ∀ (lv : Loc) (succS : GoSlice) (succs : List Loc) (dq dq' : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ lv.[localVnode, go!"successors"] ↦{dq} succS ∗
      succS ↦*{dq'} succs }}
    (App (Val (lv @!! go.GoType.PointerType github_com.armon.go_chord.localVnode.ty @!!
      go!"knownSuccessors")) (Val #()))
  {{ RET #(W64 (knownOf succs : Int)); lv.[localVnode, go!"successors"] ↦{dq} succS ∗
      succS ↦*{dq'} succs }}

end spec

end github_com.armon.go_chord

end Perennial

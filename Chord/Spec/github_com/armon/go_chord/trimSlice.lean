/- Lean-first (no Rocq counterpart).

`trimSlice`'s spec: the slice cut after its last non-nil entry (a prefix `take k`, the rest nil).
-/
module

public import Chord.Proof.github_com.armon.go_chord.ErrMsg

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

/-- See the file header. -/
abbrev trimSlice.spec : Prop :=
  ∀ (sl : GoSlice) (ps : List Loc) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ sl ↦*{dq} ps }}
    (App (Val (@! github_com.armon.go_chord.trimSlice)) (Val #sl))
  {{ (sl' : GoSlice), RET #sl'; ∃ k : Nat, sl' ↦*{dq} ps.take k ∗
      ⌜k ≤ ps.length ∧ (∀ p ∈ ps.drop k, p = null) ∧ (0 < k → ps[k - 1]? ≠ some null)⌝ }}

end spec

end github_com.armon.go_chord

end Perennial

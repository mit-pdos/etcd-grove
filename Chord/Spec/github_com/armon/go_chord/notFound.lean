/- Lean-first (no Rocq counterpart).

`notFound`'s spec: a non-nil `fmt.Errorf` error (with a message: `errOk`).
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

/-- See the file header. -/
abbrev notFound.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (vn : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ ⌜okSmall ok⌝ ∗ optVnodePtr ok vn }}
    (App (Val (@! github_com.armon.go_chord.notFound)) (Val #vn))
  {{ (err : GoInterface), RET #err; ⌜err ≠ interface.nil⌝ ∗ errOk err }}

end spec

end github_com.armon.go_chord

end Perennial

/- Lean-first (no Rocq counterpart).

`Vnode.String`'s spec: `fmt.Sprintf("%x", vn.Id)` of a read-only vnode; nothing is promised of the
string (the transports' map keys: safety never rests on them).
-/
module

public import Chord.Proof.github_com.armon.go_chord.Api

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
abbrev Vnode.String.spec : Prop :=
  ∀ (p : Loc) (v : github_com.armon.go_chord.Vnode) (id : List w8),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ p ↦□ v ∗ v.Id' ↦*□ id }}
    (App (Val (p @!! go.GoType.PointerType github_com.armon.go_chord.Vnode.ty @!! go!"String"))
      (Val #()))
  {{ (s : GoString), RET #s; True }}

end spec

end github_com.armon.go_chord

end Perennial

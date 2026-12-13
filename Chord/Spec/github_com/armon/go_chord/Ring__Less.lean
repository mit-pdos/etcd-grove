/- Lean-first (no Rocq counterpart).

`Ring.Less`'s spec (`sort.Interface`): whether the `i`th vnode's id is below the `j`th's.
-/
module

public import Chord.Proof.github_com.armon.go_chord.RingInitDefs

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
abbrev Ring.Less.spec : Prop :=
  ∀ (r : Loc) (vsl : GoSlice) (l : List (Loc × List w8)) (i j : w64) (a b : Loc × List w8),
  0 ≤ sint.Z i → 0 ≤ sint.Z j → l[sint.nat i]? = some a → l[sint.nat j]? = some b →
  {{ isPkgInit (PROP := IProp GF) pkg ∗ ringSortOwn r vsl l }}
    (App (App (Val (r @!! go.GoType.PointerType github_com.armon.go_chord.Ring.ty @!! go!"Less"))
      (Val #i)) (Val #j))
  {{ (res : Bool), RET #res; ringSortOwn r vsl l ∗ ⌜res = true ↔ idLt a b⌝ }}

end spec

end github_com.armon.go_chord

end Perennial

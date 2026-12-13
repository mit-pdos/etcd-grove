/- Lean-first (no Rocq counterpart).

`powerOffset`'s spec: a fresh byte slice (`(id + 2^exp) mod 2^mod`; nothing is promised of its
value), for a non-negative `exp`; the id read.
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
abbrev powerOffset.spec : Prop :=
  ∀ (id : GoSlice) (I : List w8) (d : DFrac) (exp mod : w64),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ id ↦*{d} I ∗ ⌜0 ≤ sint.Z exp⌝ }}
    (App (App (App (Val (@! github_com.armon.go_chord.powerOffset)) (Val #id)) (Val #exp)) (Val #mod))
  {{ (s : GoSlice), RET #s; id ↦*{d} I ∗ ∃ bs : List w8, s ↦* bs }}

end spec

end github_com.armon.go_chord

end Perennial

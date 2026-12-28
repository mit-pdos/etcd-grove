/-
`pbtext.length(n, ok)`: `n` if `ok`, else `-1`.
-/
module

public import Net.Proof.models_lab.pbtext.Defs

@[expose] public section

set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace models_lab.pbtext

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.pbtext.Assumptions]

/-- See the file header. -/
abbrev length.spec : Prop :=
  ∀ (n : w64) (ok : Bool),
  {{ (True : IProp GF) }}
    (App (App (Val (@! models_lab.pbtext.length)) (Val #n)) (Val #ok))
  {{ RET #(if ok then n else W64 (-1)); True }}

end spec

end models_lab.pbtext
end Perennial

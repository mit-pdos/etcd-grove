/-
`pbcodec.cont(c)`: whether `c` is a UTF-8 continuation byte (`0x80..0xbf`, `utf8Cont`). Lean-first (#37 S5).
-/
module

public import Net.Proof.models_lab.pbcodec.Utf8Defs

@[expose] public section

set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace models_lab.pbcodec

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.pbcodec.Assumptions]

/-- See the file header. -/
abbrev cont.spec : Prop :=
  ∀ (c : w8),
  {{ (True : IProp GF) }}
    (App (Val (@! models_lab.pbcodec.cont)) (Val #c))
  {{ RET #(utf8Cont c); True }}

end spec

end models_lab.pbcodec
end Perennial

/-
`pbcodec.CopyBytes(v)`: a fresh copy of `v`'s bytes, owned with its capacity, and never nil (an
empty `v` too: the real `Unmarshal`'s value of a present `bytes` field with explicit presence).
`v` is only read. Lean-first (#37 stage S3c).
-/
module

public import Net.Proof.models_lab.pbcodec.ReadDefs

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
abbrev CopyBytes.spec : Prop :=
  ∀ (v : GoSlice) (dq : DFrac) (vs : List w8),
  {{ (v ↦*{dq} vs : IProp GF) }}
    (App (Val (@! models_lab.pbcodec.CopyBytes)) (Val #v))
  {{ (s : GoSlice), RET #s; s ↦* vs ∗ ownSliceCap w8 s (DFrac.own 1) ∗ ⌜s ≠ slice.nil⌝ ∗
      v ↦*{dq} vs }}

end spec

end models_lab.pbcodec
end Perennial

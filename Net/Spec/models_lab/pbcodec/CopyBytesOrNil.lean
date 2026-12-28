/-
`pbcodec.CopyBytesOrNil(v)`: a fresh copy of `v`'s bytes, owned with its capacity (nil if `v` is empty: the real
`Unmarshal`'s value of a proto3 `bytes` field, which has no presence: the post says so, `vs = [] → s = slice.nil`). `v` is only read. Lean-first
(#37 S4.1).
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
abbrev CopyBytesOrNil.spec : Prop :=
  ∀ (v : GoSlice) (dq : DFrac) (vs : List w8),
  {{ (v ↦*{dq} vs : IProp GF) }}
    (App (Val (@! models_lab.pbcodec.CopyBytesOrNil)) (Val #v))
  {{ (s : GoSlice), RET #s; s ↦* vs ∗ v ↦*{dq} vs ∗ ⌜vs = [] → s = slice.nil⌝ ∗
      ownSliceCap w8 s (DFrac.own 1) }}

end spec

end models_lab.pbcodec
end Perennial

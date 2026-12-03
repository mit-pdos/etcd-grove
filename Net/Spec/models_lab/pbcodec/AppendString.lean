/-
`pbcodec.AppendString(b, s)`: `b` with the string `s` appended length-delimited (its length as the minimal
varint, then its bytes: `EtcdGrove.Wire.FVal.payload (.len s)`; `protowire.AppendString`), as
`AppendBytes`. `b`'s array is kept (`sliceKeep`). Lean-first (#37 S5).
-/
module

public import Net.Proof.models_lab.pbcodec.WireDefs
public import Net.Proof.models_lab.pbcodec.SliceKeep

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
abbrev AppendString.spec : Prop :=
  ∀ (b : GoSlice) (bs : List w8) (s : GoString),
  {{ (b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) : IProp GF) }}
    (App (App (Val (@! models_lab.pbcodec.AppendString)) (Val #b)) (Val #s))
  {{ (b' : GoSlice), RET #b'; b' ↦* (bs ++ EtcdGrove.Wire.FVal.payload (.len s)) ∗
      ownSliceCap w8 b' (DFrac.own 1) ∗ EtcdGrove.sliceKeep w8 b b' }}

end spec

end models_lab.pbcodec
end Perennial

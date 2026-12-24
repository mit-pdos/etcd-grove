module

public import Spec.encoding.hex.Encode

@[expose] public section

noncomputable section

namespace Perennial.encoding.hex

open Iris Iris.BI Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

abbrev EncodeToString.spec : Prop :=
  ∀ (src : GoSlice) (d : List w8) (dq : DFrac),
  2 * d.length < 2 ^ 63 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.hex ∗ src ↦*{dq} d }}
    (App (Val (@! EncodeToString)) (Val #src))
  {{ RET #(encoded d); src ↦*{dq} d }}

end Perennial.encoding.hex

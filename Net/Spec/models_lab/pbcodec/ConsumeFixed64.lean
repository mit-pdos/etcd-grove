/-
`pbcodec.ConsumeFixed64(b)`: the little-endian 8-byte value at the start of `b`
(`EtcdGrove.Wire.readFixed 8`, `protowire.ConsumeFixed64`): its value, its length 8 and `true`, or
`false` if `b` is shorter. `b` is only read. Lean-first (#37 stage S3c).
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
abbrev ConsumeFixed64.spec : Prop :=
  ∀ (b : GoSlice) (dq : DFrac) (bs : List w8),
  {{ (b ↦*{dq} bs : IProp GF) }}
    (App (Val (@! models_lab.pbcodec.ConsumeFixed64)) (Val #b))
  {{ (v n : w64) (ok : Bool), RET (PairV (PairV #v #n) #ok); b ↦*{dq} bs ∗
      ⌜match EtcdGrove.Wire.readFixed 8 bs with
        | none => ok = false
        | some (x, _) => ok = true ∧ uint.nat v = x ∧ uint.nat n = 8⌝ }}

end spec

end models_lab.pbcodec
end Perennial

/-
`pbcodec.ConsumeVarint(b)`: the varint at the start of `b`, as `protowire.ConsumeVarint` reads it
(`EtcdGrove.Wire.readVarint`: at most 10 bytes, the 10th 0 or 1): its value and length and `true`, or
`false` where `readVarint` fails (`b` ends first, or a 10th byte above 1). `b` is only read.
Lean-first (#37 stage S3c).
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
abbrev ConsumeVarint.spec : Prop :=
  ∀ (b : GoSlice) (dq : DFrac) (bs : List w8),
  {{ (b ↦*{dq} bs : IProp GF) }}
    (App (Val (@! models_lab.pbcodec.ConsumeVarint)) (Val #b))
  {{ (v n : w64) (ok : Bool), RET (PairV (PairV #v #n) #ok); b ↦*{dq} bs ∗
      ⌜match EtcdGrove.Wire.readVarint bs with
        | none => ok = false
        | some (x, r) => ok = true ∧ uint.nat v = x ∧ uint.nat n = bs.length - r.length⌝ }}

end spec

end models_lab.pbcodec
end Perennial

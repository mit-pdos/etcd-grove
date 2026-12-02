/-
`pbcodec.ConsumeFieldTag(b)`: the tag of a message's field at the start of `b`, as the real
`Unmarshal` reads it (`EtcdGrove.Wire.readTag (2^29)`: a varint, its field number in
`1 .. 2^29 - 1`): the field number, the wire type, the length and `true`, or `false` where `readTag`
fails. `b` is only read. Lean-first (#37 stage S3c).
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
abbrev ConsumeFieldTag.spec : Prop :=
  ∀ (b : GoSlice) (dq : DFrac) (bs : List w8),
  {{ (b ↦*{dq} bs : IProp GF) }}
    (App (Val (@! models_lab.pbcodec.ConsumeFieldTag)) (Val #b))
  {{ (num typ n : w64) (ok : Bool), RET (PairV (PairV (PairV #num #typ) #n) #ok); b ↦*{dq} bs ∗
      ⌜match EtcdGrove.Wire.readTag (2 ^ 29) bs with
        | none => ok = false
        | some (num', wt, r) => ok = true ∧ uint.nat num = num' ∧ uint.nat typ = wt ∧
            uint.nat n = bs.length - r.length⌝ }}

end spec

end models_lab.pbcodec
end Perennial

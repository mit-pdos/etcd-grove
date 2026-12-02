/-
`pbcodec.skipScalar(typ, b)`: the length of the value of wire type `typ` (not a group) at the
start of `b` and `true`, or `false` (`EtcdGrove.Wire.skipScalar`: a varint, 8 bytes, a
length-delimited value, 4 bytes; any other wire type is an error). `b` is only read. Lean-first (#37
stage S3c).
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
abbrev skipScalar.spec : Prop :=
  ∀ (typ : w64) (b : GoSlice) (dq : DFrac) (bs : List w8),
  {{ (b ↦*{dq} bs : IProp GF) }}
    (App (App (Val (@! models_lab.pbcodec.skipScalar)) (Val #typ)) (Val #b))
  {{ (n : w64) (ok : Bool), RET (PairV #n #ok); b ↦*{dq} bs ∗
      ⌜match EtcdGrove.Wire.skipScalar (uint.nat typ) bs with
        | none => ok = false
        | some r => ok = true ∧ uint.nat n = bs.length - r.length⌝ }}

end spec

end models_lab.pbcodec
end Perennial

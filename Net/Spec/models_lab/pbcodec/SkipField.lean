/-
`pbcodec.SkipField(num, typ, b)`: the length of the value of field `num` of wire type `typ` at
the start of `b` (after its tag) and `true`, or `false`, as `protowire.ConsumeFieldValue` skips it
(`EtcdGrove.Wire.skip` at the nesting a message's level allows, 10001: a group read to its matching
end-group tag, at most 10000 groups nested inside it, inner field numbers below `2^31`). `b` is only
read. Lean-first (#37 stage S3c).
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
abbrev SkipField.spec : Prop :=
  ∀ (num typ : w64) (b : GoSlice) (dq : DFrac) (bs : List w8),
  {{ (b ↦*{dq} bs : IProp GF) }}
    (App (App (App (Val (@! models_lab.pbcodec.SkipField)) (Val #num)) (Val #typ)) (Val #b))
  {{ (n : w64) (ok : Bool), RET (PairV #n #ok); b ↦*{dq} bs ∗
      ⌜match EtcdGrove.Wire.skipE 10001 (uint.nat num) (uint.nat typ) bs with
        | none => ok = false
        | some r => ok = true ∧ uint.nat n = bs.length - r.length⌝ }}

end spec

end models_lab.pbcodec
end Perennial

/-
`pbcodec.ConsumeBytes(b)`: the length-delimited value at the start of `b`, as
`protowire.ConsumeBytes` reads it (`EtcdGrove.Wire.readLen`): its contents, a subslice of `b` (held
at `b`'s fraction until given back), its total length and `true`; or `false` where `readLen` fails.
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
abbrev ConsumeBytes.spec : Prop :=
  ∀ (b : GoSlice) (dq : DFrac) (bs : List w8),
  {{ (b ↦*{dq} bs : IProp GF) }}
    (App (Val (@! models_lab.pbcodec.ConsumeBytes)) (Val #b))
  {{ (s : GoSlice) (n : w64) (ok : Bool), RET (PairV (PairV #s #n) #ok);
      match EtcdGrove.Wire.readLen bs with
      | none => ⌜ok = false⌝ ∗ b ↦*{dq} bs
      | some (body, r) => ⌜ok = true ∧ uint.nat n = bs.length - r.length⌝ ∗ s ↦*{dq} body ∗
          (s ↦*{dq} body -∗ b ↦*{dq} bs) }}

end spec

end models_lab.pbcodec
end Perennial

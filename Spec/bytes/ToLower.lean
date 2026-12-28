/-
`bytes.ToLower(s)`: a new slice; what it holds is left open. Not proved: Perennial has only the function's name.
-/
module

public import Perennial.Proof.bytes.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]


/-- See the file header. -/
abbrev bytes.ToLower.spec : Prop :=
  ∀ (s : GoSlice) (xs : List w8) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.bytes ∗ s ↦*{dq} xs }}
    (App (Val (@! _root_.Perennial.bytes.ToLower)) (Val #s))
  {{ (r : GoSlice) (ys : List w8), RET #r; s ↦*{dq} xs ∗ r ↦* ys }}

end spec

end EtcdGrove
end Perennial

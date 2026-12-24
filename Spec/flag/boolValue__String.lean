/-
`(*boolValue).String()`: the variable's value as text.
Lean-first (real start-up, 2026-12-24; no Rocq counterpart).
-/
module

public import Proof.flag.Values

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI map

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev flag.boolValue.String.spec : Prop :=
  ∀ (p : Loc) (v : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.flag ∗ p ↦ v }}
    (App (Val (p @!! go.GoType.PointerType _root_.Perennial.flag.boolValue.ty @!! go!"String")) (Val #()))
  {{ RET #(if v then go!"true" else go!"false"); p ↦ v }}

end spec

end EtcdGrove
end Perennial

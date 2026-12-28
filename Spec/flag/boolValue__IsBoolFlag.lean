/-
`(*boolValue).IsBoolFlag()`: true.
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
abbrev flag.boolValue.IsBoolFlag.spec : Prop :=
  ∀ (p : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.flag }}
    (App (Val (p @!! go.GoType.PointerType _root_.Perennial.flag.boolValue.ty @!! go!"IsBoolFlag")) (Val #()))
  {{ RET #true; True }}

end spec

end EtcdGrove
end Perennial

/-
`(*uint64Value).String()`: the variable's value as text.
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
abbrev flag.uint64Value.String.spec : Prop :=
  ∀ (p : Loc) (v : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.flag ∗ p ↦ v }}
    (App (Val (p @!! go.GoType.PointerType _root_.Perennial.flag.uint64Value.ty @!! go!"String")) (Val #()))
  {{ RET #(_root_.Perennial.internal.strconv.fmtUint v (W64 10)); p ↦ v }}

end spec

end EtcdGrove
end Perennial

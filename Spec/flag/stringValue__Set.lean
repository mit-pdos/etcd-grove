/-
`(*stringValue).Set(s)`: nil, and the variable is `s`.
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
abbrev flag.stringValue.Set.spec : Prop :=
  ∀ (p : Loc) (v s : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.flag ∗ p ↦ v }}
    (App (Val (p @!! go.GoType.PointerType _root_.Perennial.flag.stringValue.ty @!! go!"Set")) (Val #s))
  {{ RET #(GoInterface.nil); p ↦ s }}

end spec

end EtcdGrove
end Perennial

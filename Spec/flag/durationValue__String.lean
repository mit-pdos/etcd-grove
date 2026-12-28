/-
`(*durationValue).String()`: some text (weaker than `time.Duration.String`'s spec, which says which).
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
abbrev flag.durationValue.String.spec : Prop :=
  ∀ (p : Loc) (v : _root_.Perennial.time.Duration),
  {{ isPkgInit (PROP := IProp GF) pkg_id.flag ∗ p ↦ v }}
    (App (Val (p @!! go.GoType.PointerType _root_.Perennial.flag.durationValue.ty @!! go!"String")) (Val #()))
  {{ (t : GoString), RET #t; p ↦ v }}

end spec

end EtcdGrove
end Perennial

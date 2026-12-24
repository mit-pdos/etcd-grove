/-
`(*durationValue).Set(s)` of the text `d.String()` of a duration that is not negative: nil, and the variable is `d`.
Lean-first (real start-up, 2026-12-24; no Rocq counterpart).
-/
module

public import Proof.flag.Values
public import Spec.time.ParseDuration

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
abbrev flag.durationValue.Set.spec : Prop :=
  ∀ (p : Loc) (v d : _root_.Perennial.time.Duration), 0 ≤ sint.Z d →
  {{ isPkgInit (PROP := IProp GF) pkg_id.flag ∗ p ↦ v }}
    (App (Val (p @!! go.GoType.PointerType _root_.Perennial.flag.durationValue.ty @!! go!"Set")) (Val #(time.durationText (sint.nat d))))
  {{ RET #(GoInterface.nil); p ↦ d }}

end spec

end EtcdGrove
end Perennial

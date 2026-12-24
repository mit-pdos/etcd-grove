/-
`(*boolValue).Set(s)` of a text `strconv.ParseBool` accepts: nil, and the variable is the value.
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
abbrev flag.boolValue.Set.spec : Prop :=
  ∀ (p : Loc) (v v' : Bool) (s : GoString), _root_.Perennial.internal.strconv.parseBool s = some v' →
  {{ isPkgInit (PROP := IProp GF) pkg_id.flag ∗ p ↦ v }}
    (App (Val (p @!! go.GoType.PointerType _root_.Perennial.flag.boolValue.ty @!! go!"Set")) (Val #s))
  {{ RET #(GoInterface.nil); p ↦ v' }}

end spec

end EtcdGrove
end Perennial

/-
`s.IncNonDefault()` of a setting net/url reads (the Go model `models/internal/godebug/model.go`): nothing. Proved in `Proof/internal/godebug/Setting__IncNonDefault.lean`.
Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Proof.internal.godebug.PkgInit

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace internal.godebug

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.godebug.Assumptions]

/-- Of one of net/url's two settings: it returns. -/
abbrev Setting.IncNonDefault.spec : Prop :=
  ∀ (s : Loc) (name : GoString),
  (name = go!"urlmaxqueryparams" ∨ name = go!"urlstrictcolons") →
  {{ isPkgInit (PROP := IProp GF) pkg_id.internal.godebug ∗
      structFieldRef internal.godebug.Setting go!"name" s ↦□ name }}
    (App (Val (s @!! go.GoType.PointerType internal.godebug.Setting.ty @!! go!"IncNonDefault")) (Val #()))
  {{ RET #(); True }}

end spec

end internal.godebug
end Perennial

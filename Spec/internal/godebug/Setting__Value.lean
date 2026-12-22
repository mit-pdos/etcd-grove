/-
`s.Value()` of a setting net/url reads (the Go model `models/internal/godebug/model.go`): some string. Proved in `Proof/internal/godebug/Setting__Value.lean`.
Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Proof.internal.godebug.PkgInit
public import GooseLang.Ext.Fs.Specs

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace internal.godebug

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : internal.godebug.Assumptions]

/-- Of one of net/url's two settings (the model covers no other): some string, whatever `$GODEBUG` the program was launched
with; two calls may differ (a `value#pattern` setting is enabled per call stack). -/
abbrev Setting.Value.spec : Prop :=
  ∀ [_S : ExtSemantics Fs.fsExt] [_ok : Fs.FsSemOk] [_hX : HasExt Fs.fsExt] (s : Loc) (name : GoString),
  (name = go!"urlmaxqueryparams" ∨ name = go!"urlstrictcolons") →
  {{ isPkgInit (PROP := IProp GF) pkg_id.internal.godebug ∗
      structFieldRef internal.godebug.Setting go!"name" s ↦□ name }}
    (App (Val (s @!! go.GoType.PointerType internal.godebug.Setting.ty @!! go!"Value")) (Val #()))
  {{ (r : GoString), RET #r; True }}

end spec

end internal.godebug
end Perennial

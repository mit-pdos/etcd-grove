/-
`modelSetting(env, name)` (the Go model `models/internal/godebug/model.go`). Proved in `Proof/internal/godebug/modelSetting.lean`.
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

/-- The setting's value in a `$GODEBUG` string: some string (no caller needs which: net/url's two settings only bound what it
accepts, and every caller's spec holds at any bound). In particular the scan never indexes out of range. -/
abbrev modelSetting.spec : Prop :=
  ∀ (env name : GoString),
  {{ (True : IProp GF) }}
    (App (App (Val (@! internal.godebug.modelSetting)) (Val #env)) (Val #name))
  {{ (r : GoString), RET #r; True }}

end spec

end internal.godebug
end Perennial

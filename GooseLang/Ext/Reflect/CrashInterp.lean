/-
The crash interpretation of Perennial's reflection extension (`reflectExt`,
`Perennial/GooseLang/Ext/Reflect/Impl.lean`), for the closed lists of extensions here that run
with crashes: the extension has no state and no ghost state (`reflect_interp`), so a crash keeps
nothing and gives nothing (`crashStart` is `emp`). Untrusted. (A general fact about Perennial's
extension: `notes/perennial-changes.md`, to move there.)
-/
module

public import Perennial.GooseLang.CrashAdequacy
public import Perennial.GooseLang.Ext.Reflect.Specs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

/-- A crash: the reflection extension's ghost state (none) stays none. -/
instance reflect_crash_interp : ExtCrashInterp reflectExt where
  crashStart _ _ := iprop(emp)
  local_crash _ _ _ _ _ _ := by
    unfold ExtInterp.localCtx reflect_interp
    simp only
    iintro -
    imodintro
    iexists ()
    isplitl [] <;> itrivial

end Perennial

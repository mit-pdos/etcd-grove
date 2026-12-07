/- Lean-first (no Rocq counterpart).

# Go's own extensions: reflection and the clock

Perennial's semantics runs a program against a closed list of GooseLang extensions
(`GooseLang/Ext.lean`). Go's reflection is one (`reflectExt`, Perennial's
`GooseLang/Ext/Reflect/Impl.lean`): stateless, it steps only on `internal/reflectcore`'s primitive
calls, which the Go models of `reflect`, `internal/reflectlite` and `errors` make (`errors`'
initializer among them, so every program that imports `errors` reaches it). A program that calls no
other extension operation is stated against this list: GooseLang's semantics with Go's reflection,
no extension state and no extension ghost state. A statement made at this list says, without a
reader having to check which operations the program calls, that nothing beyond GooseLang and Go's
reflection (and the trusted models of the Go packages it imports, its `Assumptions`) is assumed.
(Until the reflection primitives became an extension, 2026-11-28, this was the empty list,
`noExts`.)

The clock is the other (`clockExt`, Perennial's `GooseLang/Ext/Clock/Impl.lean`, since 2026-12-06):
the runtime's clock reading `time.now`, behind `time.Now`, `Since`, `Until` and the timers, which
`time`'s initializer reads (`startNano`), so every program that imports `time` reaches it. Each
machine has a monotonic clock that does not go back within a boot, with any wall clock, and keeps
its boot's last reading with the real time it was taken at (a `Nat` of nanoseconds, in the shared
state); nothing bounds the clocks' drift. Its state is the model's only (`initLocal`: no reading
yet; any real time), so it assumes nothing about the real machines.
-/
module

public import Perennial.GooseLang.Adequacy
public import Perennial.GooseLang.Ext.Reflect.Specs
public import Perennial.GooseLang.Ext.Clock.Specs

@[expose] public section

noncomputable section

namespace Perennial
namespace Robustness

/-- **Go's own extensions**: reflection and the clock. -/
@[reducible] def goExts : GooseExts := ⟨[reflectExt, clockExt]⟩

attribute [local instance] goExts

/-- Their semantics: reflection's and the clock's. -/
@[reducible] def goExtsSemantics : GooseSemantics := ⟨(reflect_semantics, clock_semantics, ⟨⟩)⟩

/-- Their ghost state: reflection's (none) and the clock's (a monotone counter per machine). -/
@[reducible] def goExtsInterp : GooseInterp := ⟨(reflect_interp, clock_interp, ⟨⟩)⟩

attribute [local instance] goExtsSemantics goExtsInterp

set_option linter.defProp false in
/-- The programs have Go's reflection extension (by computation). -/
@[reducible] def goExts_hasReflect : HasExt reflectExt where
  registered := rfl
  sem_eq := rfl
  interp_eq := rfl

set_option linter.defProp false in
/-- The programs have the clock extension (`clockExt`, Perennial's: the machines' monotonic
clocks, which `time.now` reads; by computation). -/
@[reducible] def goExts_hasClock : HasExt clockExt where
  registered := rfl
  sem_eq := rfl
  interp_eq := rfl

end Robustness
end Perennial

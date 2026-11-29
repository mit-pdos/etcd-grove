/- Lean-first (no Rocq counterpart).

# Go's own extensions: reflection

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
-/
module

public import Perennial.GooseLang.Adequacy
public import Perennial.GooseLang.Ext.Reflect.Specs

@[expose] public section

noncomputable section

namespace Perennial
namespace Robustness

/-- **Go's own extensions**: reflection. -/
@[reducible] def goExts : GooseExts := ⟨[reflectExt]⟩

attribute [local instance] goExts

/-- Their semantics: reflection's. -/
@[reducible] def goExtsSemantics : GooseSemantics := ⟨(reflect_semantics, ⟨⟩)⟩

/-- Their ghost state: reflection's (none). -/
@[reducible] def goExtsInterp : GooseInterp := ⟨(reflect_interp, ⟨⟩)⟩

attribute [local instance] goExtsSemantics goExtsInterp

set_option linter.defProp false in
/-- The programs have Go's reflection extension (by computation). -/
@[reducible] def goExts_hasReflect : HasExt reflectExt where
  registered := rfl
  sem_eq := rfl
  interp_eq := rfl

end Robustness
end Perennial

/-
Trusted code for `go.uber.org/zap`, in namespace `go_uber_org.zap` like the generated package
(`Code/go_uber_org/zap.toml`): the functions goose `trusted` lists, each an `opaque` body (etcd-grove#94 N8).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace go_uber_org.zap

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-! (etcd-grove#94 N8, 2026-12-15, coordinator-E 7742572960) goose `trusted` (`Code/go_uber_org/zap.toml`): not translated.
Each is an `opaque` body, the same in every `go.Semantics` instance (it takes no `GoLocalContext` and no
`GoSemanticsFunctions`), to which the package's `Assumptions` pin the table entry (`FuncUnfold`/`MethodUnfold`). -/

/-- `field.go:367` (zap v1.28.0) `func Stack(key string) Field`: `StackSkip(key, 1)`, a `String` field of the current goroutine's stack trace (`stacktrace.Take`, through the runtime's `runtime.Callers`).

**An `opaque` body, not a model.** Nothing here says what it does; the claim made about it is the
trust-boundary axiom `zap.Stack.implOk`, which has a model witness `zap.Stack.implOk_witness` (in the axiom's file). -/
opaque Stack.impl [GooseExts] [GoGlobalContext] : val

end code
end

end go_uber_org.zap

end Perennial

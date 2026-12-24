/-
Trusted code for `go.uber.org/zap`, in namespace `go_uber_org.zap` like the generated package
(`Code/go_uber_org/zap.toml`): the functions goose `trusted` lists: `Stack`, an `opaque` body (etcd-grove#94 N8), and
`Config.Build`, a weak model (a known limitation, `notes/known-limitations.md`).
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

/-- `config.go` (zap v1.28.0) `func (cfg Config) Build(opts ...Option) (*Logger, error)`: `NewNop()` and a nil error.

**A weak model: the logger it returns writes nothing** (approved by coordinator-E, #102 8046781140, by zeldovich's ruling on printing and
logging, CLAUDE.md "Top-level results and trust"; `notes/known-limitations.md`). Go builds an encoder, opens the outputs
and returns a logger that writes entries at `cfg.Level` and above. `cfg` and `opts` are ignored here. The model hides:

1. a panic while an entry is formatted: an `ObjectMarshaler`, or a value logged through reflection, that panics (zap itself
   recovers a panic of an `Error` or a `String` method);
2. a data race between the encoder, which reads the logged values during the call, and another goroutine that writes them;
3. standard error, or whatever the outputs are: the text, a write that fails or blocks, the time it takes;
4. an error of `Build` (an unknown encoding, an output that does not open, no level): `Build` succeeds here.

A `Fatal` still ends the process, and `Panic` still panics: `Logger.check` gives both an entry whatever the core.

**Valid only for a level above `Debug`.** etcd asks a logger whether `DebugLevel` is on in three places
(`v3rpc/interceptor.go`, `auth/jwt.go`, `auth/store.go`), and at `--log-level=debug` `embed` makes other calls. A program that
builds its logger at `debug` takes branches that this model never takes. The deployments pass `--log-level=error`. -/
noncomputable def Config.Build.impl [GooseExts] [GoGlobalContext] : val :=
  (LamV "cfg" (Lam "opts"
  (Let "l" (App (App (Val (GoInstruction (FuncResolve go!"go.uber.org/zap.NewNop" []))) (Val #())) (Val #()))
  (Pair (Var "l") (Val #(interface.nil : GoInterface))))))

end code
end

end go_uber_org.zap

end Perennial

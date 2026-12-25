/-
`zap.ReplaceGlobals(logger)` (`go.uber.org/zap`, `global.go:59`): makes `logger` the global logger (what `zap.L()` and `zap.S()` return), under
zap's own mutex, and returns the function that restores the previous one. Any goroutine may call it, with any zap logger. The spec says nothing
of the function returned, which no verified code calls.
The function is translated by name only, and zap's package fact says nothing of its global loggers (`Code/go_uber_org/zap.toml`,
`Proof/go_uber_org/zap/PkgInit.lean`), so the spec has no proof here yet: `SetupGlobalLoggers`' proof takes it as a hypothesis.
(p2-su-main, 2026-12-24) Lean-first.
-/
module

public import GeneratedProof.go_uber_org.zap
public import Spec.go_uber_org.zap.Defs
public import Proof.go_uber_org.zap.PkgInit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev zap.ReplaceGlobals.spec : Prop :=
  ∀ (l : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗ zapLoggerOk l }}
    (App (Val (@! go_uber_org.zap.ReplaceGlobals)) (Val #l))
  {{ (restore : GoFunc), RET #restore; True }}

end spec

end EtcdGrove
end Perennial

/-
zap's `AddCallerSkip(skip)` (zap v1.28.0 `options.go:108-112`: `optionFunc(func(log *Logger) {
log.callerSkip += skip })`): an `Option` whose `apply` only moves the logger's `callerSkip`
(`zap.callerSkipOpt`). What etcd's `NewRaftLoggerZap` and the backend's `newBoltLoggerZap` pass to
`WithOptions` (pinS boot, 2026-12-16, etcd-grove#94). Lean-first.
-/
module

public import GeneratedProof.go_uber_org.zap
public import Spec.go_uber_org.zap.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_uber_org

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev zap.AddCallerSkip.spec : Prop :=
  ∀ (k : w64),
  {{ (True : IProp GF) }}
    (App (Val (@! zap.AddCallerSkip)) (Val #k))
  {{ (o : GoInterface), RET #o; zap.callerSkipOpt o }}

end spec

end EtcdGrove
end Perennial

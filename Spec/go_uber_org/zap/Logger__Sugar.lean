/-
zap's `(*Logger).Sugar()` (zap v1.28.0 `logger.go:146-150`: `core := log.clone(); core.callerSkip += 2;
return &SugaredLogger{core}`): of a `zapLoggerN` logger, a sugared logger over a clone of it
(`zap.sugarOk`) (pinS boot, 2026-12-16, etcd-grove#94; etcd's `NewRaftLoggerZap` and the backend's
`newBoltLoggerZap`). Lean-first.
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
abbrev zap.Logger.Sugar.spec : Prop :=
  ∀ (l : Loc),
  {{ zapLoggerN (GF := GF) l }}
    (App (Val (l @!! go.GoType.PointerType zap.Logger.ty @!! go!"Sugar")) (Val #()))
  {{ (s : Loc), RET #s; zap.sugarOk s }}

end spec

end EtcdGrove
end Perennial

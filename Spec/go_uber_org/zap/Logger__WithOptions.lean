/-
zap's `(*Logger).WithOptions(opts...)` (zap v1.28.0 `logger.go:169-175`: `c := log.clone()`, each option's
`apply(c)`, `return c`), for options that only move `callerSkip` (`zap.callerSkipOpt`, as `AddCallerSkip`
returns): a `zapLoggerN` logger's clone is one (pinS boot, 2026-12-16, etcd-grove#94; etcd's
`NewRaftLoggerZap` and the backend's `newBoltLoggerZap`). Lean-first.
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
abbrev zap.Logger.WithOptions.spec : Prop :=
  ∀ (l : Loc) (s : GoSlice) (os : List GoInterface) (dq : DFrac),
  {{ zapLoggerN (GF := GF) l ∗ s ↦*{dq} os ∗ [∗list] o ∈ os, zap.callerSkipOpt o }}
    (App (Val (l @!! go.GoType.PointerType zap.Logger.ty @!! go!"WithOptions")) (Val #s))
  {{ (l' : Loc), RET #l'; zapLoggerN l' ∗ s ↦*{dq} os }}

end spec

end EtcdGrove
end Perennial

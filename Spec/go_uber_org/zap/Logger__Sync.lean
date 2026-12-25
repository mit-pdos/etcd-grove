/-
`(*zap.Logger).Sync` (zap v1.28.0 `logger.go:302`), of a logger that writes nothing. (p2-su-close, 2026-12-25) Lean-first. Proved over zap's code in
`Proof/go_uber_org/zap/Logger__Sync.lean`.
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
variable [package_sem : go_uber_org.zap.Assumptions]

/-- **`l.Sync()`**: a logger as `zap.NewNop()` builds it (`zapLoggerOk`) has nothing to flush, and no error. -/
abbrev zap.Logger.Sync.spec : Prop :=
  ∀ (l : Loc),
  {{ zapLoggerOk (GF := GF) l }}
    (App (Val (l @!! go.GoType.PointerType zap.Logger.ty @!! go!"Sync")) (Val #()))
  {{ RET #GoInterface.nil; True }}

end spec

end EtcdGrove
end Perennial

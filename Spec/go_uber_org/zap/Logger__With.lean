/-
`(*zap.Logger).With(fields...)` (`logger.go`): a child logger with the fields. Lean-first (discovery, 2026-12-28).
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.Base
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

/-- `l.With(fields...)` of a zap logger (`zapLoggerOk`): a zap logger, `l` itself if there are no fields (logging has
no effect here, so the fields are not kept). -/
abbrev zap.Logger.With.spec : Prop :=
  ∀ (l : Loc) (sl : GoSlice) (fs : List go_uber_org.zap.zapcore.Field) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗ zapLoggerOk l ∗ sl ↦*{dq} fs }}
    (App (Val (l @!! go.GoType.PointerType zap.Logger.ty @!! go!"With")) (Val #sl))
  {{ (l' : Loc), RET #l'; zapLoggerOk l' }}

end spec

end EtcdGrove
end Perennial

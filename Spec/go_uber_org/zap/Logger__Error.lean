/-
`zap.Logger.Error`: proved over zap's code and `Logger.check`'s spec since 2026-11-20 (until then the trust boundary). Lean-first (no Rocq counterpart).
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

/-- `l.Error(msg, fields...)` (a zap logger, `zapLoggerOk l`; premise fixes 6: a zero `&zap.Logger{}` panics) returns: logging has no effect here. The
fields are encoded when the logger's core writes, so each must be `fieldOk` (`zapcore.fieldsOk`, given back). -/
abbrev zap.Logger.Error.spec : Prop :=
  ∀ (l : Loc) (msg : GoString) (fields : GoSlice) (fs : List zap.zapcore.Field) (dq : DFrac) (R : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗ zapLoggerOk l ∗
      zapcore.fieldsOk R dq fields fs }}
    (App (App (Val (l @!! go.GoType.PointerType zap.Logger.ty @!! go!"Error")) (Val #msg)) (Val #fields))
  {{ RET #(); zapcore.fieldsOk R dq fields fs }}

end spec

end EtcdGrove
end Perennial

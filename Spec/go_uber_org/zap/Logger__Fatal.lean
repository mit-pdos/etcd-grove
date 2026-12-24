/-
`zap.Logger.Fatal`: proved over zap's code (`Proof/go_uber_org/zap/Logger__Fatal.lean`; zap-z2, 2026-11-23:
until then the trust boundary). Lean-first (no Rocq counterpart).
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

/-- `l.Fatal(msg, fields...)` (a zap logger, `zapLoggerOk l`; premise fixes 6: a zero `&zap.Logger{}` panics) logs, then exits the process (`os.Exit(1)`):
it never returns. As Perennial models an exit (`AngelicExit`), the call diverges: any
postcondition. It is the one method that writes, so each field must be `fieldOk` (`zapcore.fieldsOk`): encoding a bad one panics
in place of the exit (p2-su-zapfatal, 2026-12-24). -/
abbrev zap.Logger.Fatal.spec : Prop :=
  ∀ (l : Loc) (msg : GoString) (fields : GoSlice) (fs : List zap.zapcore.Field) (dq : DFrac) (R : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗ zapLoggerOk l ∗ zapcore.fieldsOk R dq fields fs }}
    (App (App (Val (l @!! go.GoType.PointerType zap.Logger.ty @!! go!"Fatal")) (Val #msg)) (Val #fields))
  {{ (r : val), RET r; False }}

end spec

end EtcdGrove
end Perennial

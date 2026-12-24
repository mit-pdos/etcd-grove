/-
`zap.Logger.Fatal` on a logger whose core writes (p2-su-zapfatal, 2026-12-24).
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.Base
public import GeneratedProof.go_uber_org.zap
public import Spec.go_uber_org.zap.LoggerAt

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

/-- `l.Fatal(msg, fields...)` on a logger that writes nothing below level `m` writes an entry at `FatalLevel` (when it is enabled),
then exits: it neither returns nor panics, given fields that can be encoded. A case of `Fatal.spec`, for a logger's constructor. -/
abbrev zap.Logger.Fatal.specWrites : Prop :=
  ∀ (m : Int) (B : Nat) (l : Loc) (msg : GoString) (fields : GoSlice) (fs : List zap.zapcore.Field) (dq : DFrac)
    (R : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗ ⌜l ≠ null⌝ ∗ zap.loggerW m B l ∗ zapcore.fieldsOk R dq fields fs }}
    (App (App (Val (l @!! go.GoType.PointerType zap.Logger.ty @!! go!"Fatal")) (Val #msg)) (Val #fields))
  {{ (r : val), RET r; False }}

end spec

end EtcdGrove
end Perennial

/-
`(*zapcore.ioCore).Write` as the core contract asks for it (p2-su-zap, 2026-12-24). Not proved: the function is names-only.
-/
module

public import Spec.go_uber_org.zap.zapcore.CoreWrites
public import Proof.go_uber_org.zap.PkgInit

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
variable [package_sem : go_uber_org.zap.zapcore.Assumptions]

/-- `(*ioCore).Write` as the contract asks for it: over an encoder and a sink that meet their
contracts, whatever the entry, it encodes and writes fields that are `fieldsOk`, and returns nil or an error `fmt` can print. -/
abbrev zapcore.ioCore.Write.spec : Prop :=
  ∀ (c : Loc) (enc out : GoInterface) (ent : zap.zapcore.Entry) (fields : GoSlice) (fs : List zap.zapcore.Field)
    (dq : DFrac) (R : IProp GF),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap.zapcore ∗ ⌜c ≠ null⌝ ∗
        c.[zap.zapcore.ioCore, go!"enc"] ↦□ enc ∗ zapcore.encoderOk enc ∗
        c.[zap.zapcore.ioCore, go!"out"] ↦□ out ∗ zapcore.errSinkOk out ∗ zapcore.fieldsOk R dq fields fs }}
      (App (App (Val (c @!! go.GoType.PointerType zap.zapcore.ioCore.ty @!! go!"Write")) (Val #ent)) (Val #fields))
    {{ (err : GoInterface), RET #err; zapcore.fieldsOk R dq fields fs ∗ fmtErrorOkOrNil err }}

end spec

end EtcdGrove
end Perennial

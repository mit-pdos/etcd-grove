/-
`zapcore.NewCore` gives a core that meets the core contract (p2-su-zap, 2026-12-24).
-/
module

public import Spec.go_uber_org.zap.zapcore.ioCore__Write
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

/-- `NewCore(enc, ws, enab)` is a core at `enab`'s level, over an encoder and a sink that meet their contracts. -/
abbrev zapcore.NewCore.specOk : Prop :=
  ∀ (m : Int) (enc ws enab : GoInterface),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap.zapcore ∗ zapcore.enablerOk m enab ∗
        zapcore.encoderOk enc ∗ zapcore.errSinkOk ws }}
      (App (App (App (Val (@! zap.zapcore.NewCore)) (Val #enc)) (Val #ws)) (Val #enab))
    {{ (core : GoInterface), RET #core; zapcore.coreOk m core }}

end spec

end EtcdGrove
end Perennial

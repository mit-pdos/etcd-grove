/-
`zapcore.NewSamplerWithOptions` gives a core that meets the core contract (p2-su-zap, 2026-12-24).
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

/-- A sampler with no hook around a core that writes nothing below `m` is such a core. -/
abbrev zapcore.NewSamplerWithOptions.specOk : Prop :=
  ∀ (m : Int) (core : GoInterface) (tick : time.Duration) (first thereafter : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap.zapcore ∗ zapcore.coreOk m core }}
      (App (App (App (App (App (Val (@! zap.zapcore.NewSamplerWithOptions)) (Val #core)) (Val #tick)) (Val #first))
        (Val #thereafter)) (Val #slice.nil))
    {{ (core' : GoInterface), RET #core'; zapcore.coreOk m core' }}

end spec

end EtcdGrove
end Perennial

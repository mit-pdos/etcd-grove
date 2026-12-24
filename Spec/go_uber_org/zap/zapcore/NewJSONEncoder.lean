/-
`zapcore.NewJSONEncoder` (`zapcore/json_encoder.go`). p2-su-zap, 2026-12-24.
-/
module

public import Proof.go_uber_org.zap.PkgInit
public import Spec.go_uber_org.zap.zapcore.CoreWrites

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_uber_org

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_uber_org.zap.zapcore.Assumptions]

/-- `NewJSONEncoder(cfg)` returns a new encoder. -/
abbrev zapcore.NewJSONEncoder.spec : Prop :=
  ∀ (cfg : zap.zapcore.EncoderConfig),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap.internal.bufferpool }}
      (App (Val (@! zap.zapcore.NewJSONEncoder)) (Val #cfg))
    {{ (e : GoInterface), RET #e; zapcore.isJSONEncoder cfg e }}

end spec

end EtcdGrove
end Perennial

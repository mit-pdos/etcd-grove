/-
`(*zapcore.jsonEncoder).EncodeEntry` (`zapcore/json_encoder.go`): zap's JSON encoder meets the encoder contract. A hypothesis of
`Config.Build`, not proved yet; the function is names-only. p2-su-zap v2, 2026-12-24.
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

/-- The encoder `newJSONEncoder` makes of a configuration whose functions are safe encodes every entry whose fields are
`fieldsOk`. -/
abbrev zapcore.jsonEncoder.EncodeEntry.law : Prop :=
  ∀ (cfg : zap.zapcore.EncoderConfig) (enc : GoInterface),
    isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap.zapcore ∗ zapcore.isJSONEncoder cfg enc ∗ zapcore.encCfgOk cfg ⊢
      zapcore.encoderOk enc

end spec

end EtcdGrove
end Perennial

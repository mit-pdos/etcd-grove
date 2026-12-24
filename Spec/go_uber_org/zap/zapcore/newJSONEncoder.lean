/-
`zapcore.newJSONEncoder` (`zapcore/json_encoder.go`): the encoder `Config.Encoding = "json"` names. A new
encoder holding the configuration (`isJSONEncoder`). p2-su-zap, 2026-12-24.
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

/-- `newJSONEncoder(cfg, spaced)` returns a new encoder, whatever the configuration. -/
abbrev zapcore.newJSONEncoder.spec : Prop :=
  ∀ (cfg : zap.zapcore.EncoderConfig) (spaced : Bool),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap.internal.bufferpool }}
      (App (App (Val (@! zap.zapcore.newJSONEncoder)) (Val #cfg)) (Val #spaced))
    {{ (e : Loc), RET #e; ⌜e ≠ null⌝ ∗
        zapcore.isJSONEncoder cfg (interface.mkOk (go.GoType.PointerType zap.zapcore.jsonEncoder.ty) #e) }}

end spec

end EtcdGrove
end Perennial

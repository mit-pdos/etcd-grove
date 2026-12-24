/-
`zap.Config.buildEncoder` (`config.go`) of a JSON configuration. p2-su-zap, 2026-12-24.
-/
module

public import Spec.go_uber_org.zap.Registries
public import Proof.go_uber_org.zap.PkgInit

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
variable [package_sem : go_uber_org.zap.Assumptions]

/-- `cfg.buildEncoder()` for `Encoding: "json"` (`newEncoder.specJSON`). -/
abbrev zap.Config.buildEncoder.specJSON : Prop :=
  ∀ (cfg : zap.Config), cfg.Encoding' = go!"json" →
    (cfg.EncoderConfig'.TimeKey' = go!"" ∨ cfg.EncoderConfig'.EncodeTime' ≠ func.nil) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ zap.encodersOk ∗ threadTok }}
      (App (Val (cfg @!! zap.Config.ty @!! go!"buildEncoder")) (Val #()))
    {{ (e : GoInterface), RET (PairV #e #interface.nil); threadTok ∗ zapcore.isJSONEncoder cfg.EncoderConfig' e }}

end spec

end EtcdGrove
end Perennial

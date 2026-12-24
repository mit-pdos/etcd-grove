/-
`zap.newEncoder` (`encoder.go`) of `"json"`. p2-su-zap, 2026-12-24.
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

/-- `newEncoder("json", cfg)` returns an encoder and no error, if `cfg` has a time encoder or no time key. The
thread token pays for the reader slot of `_encoderMutex` and comes back. -/
abbrev zap.newEncoder.specJSON : Prop :=
  ∀ (cfg : zap.zapcore.EncoderConfig), (cfg.TimeKey' = go!"" ∨ cfg.EncodeTime' ≠ func.nil) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ zap.encodersOk ∗ threadTok }}
      (App (App (Val (@! zap.newEncoder)) (Val #(go!"json"))) (Val #cfg))
    {{ (e : GoInterface), RET (PairV #e #interface.nil); threadTok ∗ zapcore.isJSONEncoder cfg e }}

end spec

end EtcdGrove
end Perennial

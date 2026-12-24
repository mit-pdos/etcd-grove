/-
`zap.Config.Build` (`config.go`) of a production JSON configuration that writes to `"stderr"`: the shape of etcd's
(`logutil.CreateDefaultZapLogger`, embed's `setupLogging`). p2-su-zap, 2026-12-24.
-/
module

public import Spec.go_uber_org.zap.LoggerAt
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

/-- **`cfg.Build()` gives a logger that writes nothing below `m`, and no error**, for a configuration at level `v ≥ m`,
not in development mode, with JSON encoding, encoding functions that are safe to call (`encCfgOk`), sampling, no
initial fields, and output and error output `["stderr"]`. The thread token pays for the encoder registry's reader slot. -/
abbrev zap.Config.Build.specJSON : Prop :=
  ∀ (cfg : zap.Config) (p : Loc) (v : w32) (i t : w64) (m : Int) (dq dq' : DFrac),
    cfg.Development' = false → cfg.InitialFields' = map.nil → cfg.DisableCaller' = false →
    cfg.DisableStacktrace' = false → cfg.Level' = zap.AtomicLevel.mk p → m ≤ sint.Z (W8 (sint.Z v)) →
    cfg.Encoding' = go!"json" →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗ zap.encodersOk ∗ threadTok ∗
        zapcore.encCfgOk cfg.EncoderConfig' ∗
        sync.atomic.ownInt32 p DFrac.discard v ∗ ⌜p ≠ null⌝ ∗
        cfg.Sampling' ↦□ (zap.SamplingConfig.mk i t func.nil) ∗
        cfg.OutputPaths' ↦*{dq} [go!"stderr"] ∗ cfg.ErrorOutputPaths' ↦*{dq'} [go!"stderr"] }}
      (App (Val (cfg @!! zap.Config.ty @!! go!"Build")) (Val #slice.nil))
    {{ (l : Loc), RET (PairV #l #GoInterface.nil); zapLoggerAt m l ∗ threadTok ∗
        cfg.OutputPaths' ↦*{dq} [go!"stderr"] ∗ cfg.ErrorOutputPaths' ↦*{dq'} [go!"stderr"] }}

end spec

end EtcdGrove
end Perennial

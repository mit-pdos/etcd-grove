/-
`zap.Config.openSinks` (`config.go`) of a configuration that writes to `"stderr"` and reports to `"stderr"`. That what
`"stderr"` opens can be written to is a hypothesis, `stderrSinkLaw`; the lock around it is zap's, proved. p2-su-zap, 2026-12-24.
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

/-- **What `"stderr"` opens is a sink** (`zapcore.errSinkOk`): writing to it returns. Not proved over the real code: its
`Write` is `(*os.File).Write` of `os.Stderr`, which no spec covers. (v2: of that sink only; until then of every
`lockedWriteSyncer`, whatever it wraps, which is false.) -/
abbrev zap.stderrSinkLaw : Prop :=
  ∀ s : GoInterfaceOk, zap.stderrSink s →
    isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ⊢ zapcore.errSinkOk (GoInterface.ok s)

/-- `cfg.openSinks()` for `OutputPaths` and `ErrorOutputPaths` both `["stderr"]`. -/
abbrev zap.Config.openSinks.specStderr : Prop :=
  ∀ (cfg : zap.Config) (dq dq' : DFrac),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗ zap.sinksOk ∗
        cfg.OutputPaths' ↦*{dq} [go!"stderr"] ∗ cfg.ErrorOutputPaths' ↦*{dq'} [go!"stderr"] }}
      (App (Val (cfg @!! zap.Config.ty @!! go!"openSinks")) (Val #()))
    {{ (ws es : GoInterface), RET (PairV (PairV #ws #es) #interface.nil);
        zapcore.errSinkOk ws ∗ zapcore.errSinkOk es ∗ cfg.OutputPaths' ↦*{dq} [go!"stderr"] ∗ cfg.ErrorOutputPaths' ↦*{dq'} [go!"stderr"] }}

end spec

end EtcdGrove
end Perennial

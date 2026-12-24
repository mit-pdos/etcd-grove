/-
`zap.Config.openSinks` (`config.go`) of a configuration that writes to `"stderr"` and reports to `"stderr"`. That the
error output can be reported to (`zapcore.errSinkOk` of a new `lockedWriteSyncer`) is a hypothesis, `lockedSinkLaw`:
its `Write` reaches `os.Stderr`, which no spec covers. p2-su-zap, 2026-12-24.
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

/-- A new `lockedWriteSyncer` is a sink zap can report to. -/
abbrev zap.lockedSinkLaw : Prop :=
  ∀ (l : Loc) (v : zap.zapcore.lockedWriteSyncer), v.Mutex' = zero_val _ →
    isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap.zapcore ∗ l ↦ v ⊢
      |={⊤}=> zapcore.errSinkOk (interface.mkOk (go.GoType.PointerType zap.zapcore.lockedWriteSyncer.ty) #l)

/-- `cfg.openSinks()` for `OutputPaths` and `ErrorOutputPaths` both `["stderr"]`. -/
abbrev zap.Config.openSinks.specStderr : Prop :=
  ∀ (cfg : zap.Config) (dq dq' : DFrac),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗ zap.sinksOk ∗
        cfg.OutputPaths' ↦*{dq} [go!"stderr"] ∗ cfg.ErrorOutputPaths' ↦*{dq'} [go!"stderr"] }}
      (App (Val (cfg @!! zap.Config.ty @!! go!"openSinks")) (Val #()))
    {{ (ws es : GoInterface), RET (PairV (PairV #ws #es) #interface.nil);
        zapcore.errSinkOk es ∗ cfg.OutputPaths' ↦*{dq} [go!"stderr"] ∗ cfg.ErrorOutputPaths' ↦*{dq'} [go!"stderr"] }}

end spec

end EtcdGrove
end Perennial

/-
A logger that `zap.Config.Build` gives at level `fatal` (`zapLoggerAt 5`) is a `zapLoggerOk` logger, given the two failure reports of
zap that Perennial's `fmt` cannot print yet (`zapcore.writeReport.law`, `zap.callerReport.law`; `notes/perennial-changes.md`).
-/
module

public import Proof.go_uber_org.zap.CheckLinked
public import Proof.go_uber_org.zap.Logger__FatalWrites
public import Proof.go_uber_org.zap.LoggerAtOk
public import Proof.os.Exit
public import Proof.syscall.Exit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_uber_org

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_uber_org.zap.Assumptions]

/-- `check` at every level but `DPanicLevel`, given its missing-caller report. -/
theorem zapLoggerAt_ok_linked [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (report : zapcore.writeReport.law (GF := GF) (hG := hG)) (reportCaller : zap.callerReport.law (GF := GF) (hG := hG)) (l : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗ zapLoggerAt 5 l ⊢ zapLoggerOk l :=
  zapLoggerAt_ok (zap.Logger.Fatal.wp_proofWrites report (zap.Logger.wp_checkAny reportCaller) (os.Exit.wp_proof syscall.Exit.wp_proof)) 5 (by decide) l

end link

end EtcdGrove
end Perennial

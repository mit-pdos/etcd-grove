/-
Proof of `Spec/go_uber_org/zap/Logger__Core.lean` over zap's code (pr-nocrash etcd#21401):
`func (log *Logger) Core() zapcore.Core { return log.core }`, a `zapLoggerOk` logger's core the
read-only `nopCore`.
-/
module

public import Spec.go_uber_org.zap.Logger__Core

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_uber_org

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_uber_org.zap.Assumptions]

theorem zap.Logger.Core.wp_proof : zap.Logger.Core.spec (GF := GF) (hG := hG) := by
  intro l
  wp_start as #Hok
  unfold zapLoggerOk zap.nopLogger
  icases Hok with ⟨%Hnn, #⟨#Hcore, -, -, -, -, -, -⟩⟩
  wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial

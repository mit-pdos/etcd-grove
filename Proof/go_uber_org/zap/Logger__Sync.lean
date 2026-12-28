/-
Proof of `Spec/go_uber_org/zap/Logger__Sync.lean`: the core is zapcore's `nopCore`, whose `Sync` returns nil. Lean-first.
-/
module

public import Spec.go_uber_org.zap.Logger__Sync

@[expose] public section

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

theorem zap.Logger.Sync.wp_proof : zap.Logger.Sync.spec (GF := GF) (hG := hG) := by
  intro l
  wp_start as #Hok
  unfold zapLoggerOk zap.nopLogger zap.nopLoggerB
  icases Hok with ⟨%Hnn, #⟨#Hcore, -, -, -, -, -, -, -, -, -⟩⟩
  wp_auto
  wp_method_call
  wp_call
  wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial

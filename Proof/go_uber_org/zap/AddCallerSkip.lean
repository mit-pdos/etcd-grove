/-
Proof of `Spec/go_uber_org/zap/AddCallerSkip.lean` over zap's code (v1.28.0 `options.go:108-112`): the
closure converted to an `optionFunc`, whose `apply` (`options.go:37-39`, `f(log)`) runs it: `callerSkip`
loaded, `skip` added, stored back.
-/
module

public import Spec.go_uber_org.zap.AddCallerSkip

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
variable [package_sem : _root_.Perennial.go_uber_org.zap.Assumptions]

theorem zap.AddCallerSkip.wp_proof : zap.AddCallerSkip.spec (GF := GF) (hG := hG) := by
  intro k
  wp_start
  iapply wp_fupd
  wp_auto
  ipersist skip
  imodintro
  iapply HΦ
  unfold zap.callerSkipOpt
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %l %k0 !> %Ψ Hk HΨ
  rw [method_unfold]
  wp_func_lits
  wp_auto
  iapply HΨ
  iexists _
  iexact Hk

end proof

end EtcdGrove
end Perennial

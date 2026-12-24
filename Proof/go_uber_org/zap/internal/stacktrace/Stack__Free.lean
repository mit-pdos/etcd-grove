/-
Proof of `Spec/go_uber_org/zap/internal/stacktrace/Stack__Free.lean` over zap's code (p2-su-zap, 2026-12-24).
-/
module

public import Spec.go_uber_org.zap.internal.stacktrace.Stack__Free
public import Spec.go_uber_org.zap.internal.pool.Pool__Put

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
variable [package_sem : go_uber_org.zap.internal.stacktrace.Assumptions]

theorem zap.stacktrace.Stack.Free.wp_proof
    (wp_Put : zap.internal.pool.Pool.Put.spec (GF := GF) (hG := hG)) :
    zap.stacktrace.Stack.Free.spec (GF := GF) (hG := hG) := by
  intro st
  wp_start as Hs
  ihave #Hi : (∃ p : Loc, typedPointsto (globalAddr zap.internal.stacktrace._stackPool) p DFrac.discard ∗
      zap.internal.pool.isPool (go.GoType.PointerType zap.internal.stacktrace.Stack.ty) p zap.stacktrace.pooledStack : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hi with ⟨%p, #Hsp, #Hpool⟩
  unfold zap.ownStack
  icases Hs with ⟨%v, %xs, Hs, Hst, %Hl, Hf⟩
  wp_auto
  wp_apply wp_Put _ _ _ st $$ [Hs Hst]
  · iframe Hpool
    unfold zap.stacktrace.pooledStack
    iexists _, _
    iframe Hs Hst
    ipureintro; exact Hl
  try wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial

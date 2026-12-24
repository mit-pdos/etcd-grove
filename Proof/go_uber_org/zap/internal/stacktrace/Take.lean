/-
Proof of `Spec/go_uber_org/zap/internal/stacktrace/Take.lean` over zap's code (p2-su-zapfatal, 2026-12-24).
-/
module

public import Spec.go_uber_org.zap.internal.stacktrace.Take
public import Spec.go_uber_org.zap.internal.stacktrace.Capture
public import Spec.go_uber_org.zap.internal.stacktrace.Stack__Free
public import Spec.go_uber_org.zap.internal.stacktrace.Formatter__FormatStack
public import Spec.go_uber_org.zap.buffer.Buffer__String
public import Spec.go_uber_org.zap.buffer.Buffer__Free
public import Proof.go_uber_org.zap.PkgInit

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

theorem zap.stacktrace.Take.wp_proof
    (wp_Capture : zap.stacktrace.Capture.spec (GF := GF) (hG := hG))
    (wp_Free : zap.stacktrace.Stack.Free.spec (GF := GF) (hG := hG))
    (wp_FormatStack : zap.stacktrace.Formatter.FormatStack.spec (GF := GF) (hG := hG))
    (wp_String : zap.buffer.Buffer.String.spec (GF := GF) (hG := hG))
    (wp_BFree : zap.buffer.Buffer.Free.spec (GF := GF) (hG := hG)) :
    zap.stacktrace.Take.spec (GF := GF) (hG := hG) := by
  intro skip
  wp_start
  try wp_auto
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  wp_apply wp_Capture _ _ (Or.inr rfl) $$ [] as %sk Hsk
  try wp_auto
  ihave #Hbi : (isPkgInit pkg_id.go_uber_org.zap.internal.bufferpool : IProp GF) $$ []
  · iPkgInit
  ihave #Hbp : (∃ f : GoFunc, typedPointsto (globalAddr zap.internal.bufferpool.Get) f DFrac.discard ∗
      zap.internal.pool.fnSpec f zap.ownBuffer : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hbi
  icases Hbp with ⟨%gf, #Hgf, #Hget⟩
  unfold zap.internal.pool.fnSpec
  wp_auto
  wp_apply Hget as %bf Hbf
  try wp_auto
  wp_func_call
  wp_call
  wp_auto
  wp_apply wp_FormatStack $$ [$stackfmt $Hbf $Hsk] as ⟨⟨%ne', stackfmt⟩, Hbf, Hsk⟩
  try wp_auto
  wp_apply wp_String $$ [$Hbf] as %str Hbf
  try wp_auto
  wp_apply wp_BFree $$ [$Hbf]
  try wp_auto
  wp_apply wp_Free $$ [$Hsk]
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial

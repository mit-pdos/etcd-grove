/-
Proof of `Spec/go_uber_org/zap/CombineWriteSyncers.lean` over zap's code (p2-su-zap, 2026-12-24).
-/
module

public import Spec.go_uber_org.zap.CombineWriteSyncers
public import Spec.go_uber_org.zap.zapcore.Lock
public import Spec.go_uber_org.zap.zapcore.NewMultiWriteSyncer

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

theorem zap.CombineWriteSyncers.wp_proofOne
    (wp_Lock : zapcore.Lock.spec (GF := GF) (hG := hG))
    (wp_Multi : zapcore.NewMultiWriteSyncer.specOne (GF := GF) (hG := hG)) :
    zap.CombineWriteSyncers.specOne (GF := GF) (hG := hG) := by
  intro s w hw
  wp_start as Hs
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  have hl : s.len = W64 1 := by simp only [List.length_cons, List.length_nil] at Hlen; word
  try wp_auto
  have hl0 : ¬ s.len = W64 0 := by rw [hl]; decide
  simp only [decide_eq_false hl0, Bool.false_eq_true, ↓reduceIte]
  try wp_auto
  wp_apply wp_Multi $$ [$Hs] as -
  wp_apply wp_Lock _ hw as %l Hl
  try wp_auto
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial

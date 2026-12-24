/-
Proof of `Spec/go_uber_org/zap/zapcore/NewMultiWriteSyncer.lean` over zap's code (p2-su-zap, 2026-12-24).
-/
module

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
variable [package_sem : go_uber_org.zap.zapcore.Assumptions]

theorem zapcore.NewMultiWriteSyncer.wp_proofOne :
    zapcore.NewMultiWriteSyncer.specOne (GF := GF) (hG := hG) := by
  intro s w
  wp_start as Hs
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  have hl : s.len = W64 1 := by simp only [List.length_cons, List.length_nil] at Hlen; word
  try wp_auto
  rw [decide_eq_true hl]
  try wp_auto
  have h0 : (0 : Int) ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z s.len := by rw [hl]; word
  try rw [ite_eq_left h0]
  try wp_auto
  wp_apply (wp_load_slice_index (t := zap.zapcore.WriteSyncer.ty) s (sint.Z (W64 0)) [w] (DFrac.own 1) w h0.1)
    $$ [Hs] as Hs
  · iframe; ipureintro; rfl
  try wp_auto
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial

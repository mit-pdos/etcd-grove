/-
Proof of `Spec/go_uber_org/zap/open.lean` over zap's code (p2-su-zap, 2026-12-24).
-/
module

public import Spec.go_uber_org.zap.open
public import Spec.go_uber_org.zap.sinkRegistry__newSink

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

theorem zap.open.wp_proofStderr
    (wp_newSink : zap.sinkRegistry.newSink.specStderr (GF := GF) (hG := hG)) :
    zap.open.specStderr (GF := GF) (hG := hG) := by
  intro ps dq
  wp_start as ⟨#Hso, Hps⟩
  unfold zap.sinksOk
  icases Hso with ⟨%sr, #Hg, #Hsr⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hps
  have hl : ps.len = W64 1 := by simp only [List.length_cons, List.length_nil] at Hlen; word
  try wp_auto
  rw [hl]
  wp_apply (wp_slice_make3 (V := GoInterface) (W64 0) (W64 1) (by word)) as %ws ⟨Hws, Hwc, -⟩
  try rw [hl]
  try wp_auto
  wp_apply (wp_slice_make3 (V := GoInterface) (W64 0) (W64 1) (by word)) as %cs ⟨Hcs, Hcc, -⟩
  try wp_auto
  ihave Hwc := ownSliceCapZero_ownSliceCap (V := GoInterface) ws $$ Hwc
  ihave Hcc := ownSliceCapZero_ownSliceCap (V := GoInterface) cs $$ Hcc
  unfold slice.forRange
  try wp_auto
  ihave Hinv : (∃ (j : Nat) (ws' cs' : GoSlice) (ls : List GoInterface), "i" ∷ i_ptr ↦ W64 j ∗
      "Hps" ∷ ps ↦*{dq} [go!"stderr"] ∗ "Hpath" ∷ (∃ p : GoString, path_ptr ↦ p) ∗
      "openErr" ∷ openErr_ptr ↦ GoInterface.nil ∗
      "writers" ∷ writers_ptr ↦ ws' ∗ "Hws" ∷ ws' ↦* ls ∗ "Hwc" ∷ ownSliceCap GoInterface ws' (DFrac.own 1) ∗
      "closers" ∷ closers_ptr ↦ cs' ∗ "Hcs" ∷ cs' ↦* ls ∗ "Hcc" ∷ ownSliceCap GoInterface cs' (DFrac.own 1) ∗
      "%Hj" ∷ ⌜(j = 0 ∧ ls = []) ∨ (j = 1 ∧ ∃ w, ls = [GoInterface.ok w] ∧ zap.stderrSink w)⌝ : IProp GF)
      $$ [i Hps path openErr writers Hws Hwc closers Hcs Hcc]
  · iexists 0, ws, cs, []
    iframe
    isplitl [path]
    · iexists _; iexact path
    ipureintro; exact Or.inl ⟨rfl, rfl⟩
  wp_for Hinv
  rcases Hj with ⟨rfl, rfl⟩ | ⟨rfl, w, rfl, Hw⟩
  · have hc : sint.Z (W64 ((0 : Nat) : Int)) < sint.Z ps.len := by rw [hl]; word
    simp only [decide_eq_true hc, ↓reduceIte]
    try wp_auto
    have h0 : 0 ≤ sint.Z (W64 ((0 : Nat) : Int)) := by word
    simp only [h0, hc, and_self, ↓reduceIte]
    wp_apply (wp_load_slice_index (t := go.string) ps (sint.Z (W64 ((0 : Nat) : Int))) [go!"stderr"] dq
      go!"stderr" h0) $$ [Hps] as Hps
    · iframe; ipureintro; rfl
    icases Hpath with ⟨%p0, path⟩
    try wp_auto
    wp_apply wp_newSink sr as %w %Hw
    · iframe #
    try wp_auto
    wp_apply (wp_slice_literal (l := [GoInterface.ok w]))
    isplitr
    · ipureintro; rfl
    iintro %lit ⟨Hlit, -⟩
    try wp_auto
    wp_apply (wp_slice_append ws' [] _ [GoInterface.ok w] (DFrac.own 1)) $$ [Hws Hwc Hlit] as %ws2 ⟨Hws, Hwc, -⟩
    · iframe
    try wp_auto
    wp_apply (wp_slice_literal (l := [GoInterface.ok w]))
    isplitr
    · ipureintro; rfl
    iintro %lit2 ⟨Hlit, -⟩
    try wp_auto
    wp_apply (wp_slice_append cs' [] _ [GoInterface.ok w] (DFrac.own 1)) $$ [Hcs Hcc Hlit] as %cs2 ⟨Hcs, Hcc, -⟩
    · iframe
    try wp_auto
    iapply wp_for_post_do
    wp_auto
    iframe HΦ «$res0» «$res1» «$res2» closeAll
    iexists 1, ws2, cs2, [GoInterface.ok w]
    rw [show W64 ((0 : Nat) : Int) + W64 1 = W64 ((1 : Nat) : Int) by word]
    iframe
    isplitl [path]
    · iexists _; iexact path
    ipureintro; exact Or.inr ⟨rfl, w, rfl, Hw⟩
  · have hc : ¬ sint.Z (W64 ((1 : Nat) : Int)) < sint.Z ps.len := by rw [hl]; word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    iapply HΦ
    iframe
    ipureintro; exact Hw

end proof

end EtcdGrove
end Perennial

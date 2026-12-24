/-
Proof of `Spec/go_uber_org/zap/newEncoder.lean` over zap's code (p2-su-zap, 2026-12-24).
-/
module

public import Spec.go_uber_org.zap.newEncoder
public import Perennial.Proof.sync.Results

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

set_option linter.unusedSimpArgs false in
theorem zap.newEncoder.wp_proofJSON : zap.newEncoder.specJSON (GF := GF) (hG := hG) := by
  intro cfg hcfg
  wp_start as ⟨#Henc, Htok⟩
  unfold zap.encodersOk
  icases Henc with ⟨%mref, %m, %f, #Hg, #Hm, %Hf, #Hfs, #Hpool⟩
  icases Hpool with ⟨%γ, #Hp⟩
  imod threadPool.borrow zap.encPoolN γ _ ⊤ (fun _ _ => CoPset.mem_full) $$ [Htok] with ⟨Hrw, Hloan⟩
  · iframe; try iframe #
  try wp_auto
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  have hc : (cfg.TimeKey' ≠ go!"" ∧ cfg.EncodeTime' = func.nil) → False := by
    rintro ⟨h1, h2⟩; rcases hcfg with h | h
    · exact h1 h
    · exact h h2
  by_cases h1 : cfg.TimeKey' = go!""
  all_goals
    first
    | simp only [decide_eq_true h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    | (have h2 := hcfg.resolve_left h1
       simp only [decide_eq_false h1, decide_eq_false h2, Bool.not_false, Bool.false_eq_true, ↓reduceIte])
    try wp_auto
    try simp only [decide_eq_false (hcfg.resolve_left h1), Bool.false_eq_true, ↓reduceIte]
    try wp_auto
    wp_apply sync.RWMutex.wp_RLock _ (fun _ => iprop(True)) $$ [Hrw] as ⟨Hrl, -⟩
    · iframe; try iframe #
    try wp_auto
    wp_apply wp_map_lookup2 $$ [$Hm] as -
    rw [Hf]
    simp only [Option.getD_some, Option.isSome_some, _root_.decide_true]
    try wp_auto
    wp_apply Hfs as %e #Hje
    try wp_auto
    iapply wp_fupd
    wp_apply sync.RWMutex.wp_RUnlock _ (fun _ => iprop(True)) $$ [Hrl] as Hrw
    · iframe
      inext; itrivial
    try wp_auto
    imod threadPool.giveBack zap.encPoolN γ _ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hrw Hloan] with Htok
    · iframe; try iframe #
    try wp_auto
    try imodintro
    try wp_auto
    iapply HΦ
    iframe; iframe #

end proof

end EtcdGrove
end Perennial

/-
`FlagSet.AddFlag` (see its spec).
-/
module

public import Spec.github_com.spf13.pflag.FlagSet__AddFlag
public import Proof.github_com.spf13.pflag.Lemmas
public import Spec.github_com.spf13.pflag.FlagSet__normalizeFlagName

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode map

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.github_com.spf13.pflag.Assumptions]

theorem pflag.FlagSet.AddFlag.wp_proof
    (wp_normalizeFlagName : pflag.FlagSet.normalizeFlagName.spec (GF := GF) (hG := hG)) :
    pflag.FlagSet.AddFlag.spec (GF := GF) (hG := hG) := by
  intro f fl names v hs hf
  wp_start as ⟨H, Hfl⟩
  try wp_auto
  wp_apply wp_normalizeFlagName f names v.Name' $$ H as H
  iunfold pflag.ownFlagSet at H
  icases H with ⟨%w, %fm, %fls, Hf, Hm, Hs, Hc, %h⟩
  have hnone : fm !! v.Name' = none := by
    cases e : fm !! v.Name' with
    | none => rfl
    | some l => exact absurd ((h.2 _).1 (by rw [e]; rfl)) hf
  try wp_auto
  wp_apply pflag.wp_formal_lookup2 $$ Hm as Hm
  rw [hnone]
  try wp_auto
  -- the rest, whichever map there is
  ihave Hfin : (∀ (w' : _root_.Perennial.github_com.spf13.pflag.FlagSet) (sl : GoSlice), ⌜w'.normalizeNameFunc' = func.nil ∧ w'.orderedFormal' = sl⌝ → f ↦ w' -∗
        w'.formal' ↦$ (<[v.Name' := fl]> fm) -∗ sl ↦* (fls ++ [fl]) -∗ ownSliceCap Loc sl (DFrac.own 1) -∗ fl ↦ v -∗ Φ #()) $$ [HΦ]
  · iintro %w' %sl %hw Hf Hm Hs Hc Hfl
    iapply HΦ
    iframe Hfl
    iunfold pflag.ownFlagSet
    iexists w', _, _
    iframe Hf
    rw [hw.2]
    iframe Hs Hc
    isplitl
    · iunfold flag.ownMapN
      iright; iexact Hm
    · ipureintro
      refine ⟨hw.1, fun n => ?_⟩
      by_cases e : v.Name' = n
      · subst e; rw [GMap.lookup_insert]; simp
      · rw [GMap.lookup_insert_ne _ _ e, h.2 n]
        simp only [List.mem_append, List.mem_singleton]
        exact ⟨Or.inl, fun h => h.elim id (fun h => absurd h.symm e)⟩
  by_cases hf0 : w.formal' = map.nil
  · rw [decide_eq_true hf0, hf0]
    try wp_auto
    ihave %he := flag.ownMapN_nil _ $$ Hm
    subst he
    wp_apply wp_map_make1 (K := GoString) (V := Loc) as %r Hm
    wp_apply wp_mapInsert $$ Hm as Hm
    wp_apply wp_slice_literal (V := Loc) [fl]
    isplitr
    · ipureintro; rfl
    iintro %sl1 ⟨Hs1, -⟩
    try wp_auto
    wp_apply wp_slice_append $$ [$Hs $Hc $Hs1] as %sl2 ⟨Hs, Hc, -⟩
    try wp_auto
    rw [hs]
    try wp_auto
    iapply Hfin $$ [] Hf Hm Hs Hc [Hfl]
    · ipureintro; exact ⟨h.1, rfl⟩
    · cases v; subst hs; iexact Hfl
  · rw [decide_eq_false hf0]
    try wp_auto
    ihave Hm := flag.ownMapN_not_nil _ _ hf0 $$ Hm
    wp_apply wp_mapInsert $$ Hm as Hm
    wp_apply wp_slice_literal (V := Loc) [fl]
    isplitr
    · ipureintro; rfl
    iintro %sl1 ⟨Hs1, -⟩
    try wp_auto
    wp_apply wp_slice_append $$ [$Hs $Hc $Hs1] as %sl2 ⟨Hs, Hc, -⟩
    try wp_auto
    rw [hs]
    try wp_auto
    iapply Hfin $$ [] Hf Hm Hs Hc [Hfl]
    · ipureintro; exact ⟨h.1, rfl⟩
    · cases v; subst hs; iexact Hfl

end proof

end EtcdGrove
end Perennial

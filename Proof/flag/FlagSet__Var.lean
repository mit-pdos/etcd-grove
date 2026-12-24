/-
`(*FlagSet).Var` (see its spec).
-/
module

public import Spec.flag.FlagSet__Var
public import Proof.flag.Lemmas
public import Perennial.Proof.strings.Link

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode map

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.flag.Assumptions]

theorem flag.FlagSet.Var.wp_proofText : flag.FlagSet.Var.specText (GF := GF) (hG := hG) := by
  intro f st value name usage T P Hname Hfresh
  wp_start as ⟨H, #Hval, #Hstr, HP⟩
  unfold flag.ownFlagSet
  icases H with ⟨%v, %fm, %am, H⟩
  iNamed H
  obtain ⟨Hu, Hpa, Hwf⟩ := Hv
  have hnone : fm !! name = none := by
    cases h : fm !! name with
    | none => rfl
    | some l => exact absurd ((Hfm name).1 (by rw [h]; rfl)) Hfresh
  wp_auto
  wp_apply strings.wp_HasPrefix
  rw [decide_eq_false Hname.1]
  wp_auto
  wp_apply strings.wp_Contains
  rw [decide_eq_false Hname.2]
  wp_auto
  unfold flag.valueText
  icases Hstr with ⟨%ii, %hii, #Hstr⟩
  subst hii
  wp_auto
  wp_apply Hstr $$ HP as %text ⟨%HT, HP⟩
  wp_apply flag.wp_lookup2N $$ Hformal as Hformal
  rw [hnone]
  wp_auto
  rw [Hu]
  wp_auto
  imod flag.typedPointsto_persist $$ «$r0» with #Hfl
  have hwf : (st.add ⟨name, usage, GoInterface.ok ii, text⟩).wf := flag.wf_add Hwf Hname Hfresh
  -- the map after the store, whichever map it was
  ihave Hfin : (∀ v' : _root_.Perennial.flag.FlagSet, ⌜v'.undef' = map.nil ∧ v'.parsed' = st.parsed ∧
        v'.args' = v.args' ∧ v'.actual' = v.actual'⌝ → f ↦ v' -∗
        v'.formal' ↦$ (<[name := «$r0_ptr»]> fm) -∗ Φ #()) $$ [HΦ Hactual HP]
  · iintro %v' %hv' Hf Hm
    iapply HΦ $$ %text
    iframe HP
    isplitr
    · ipureintro; exact HT
    iexists v', _, am
    unfold named
    iframe Hf
    rw [hv'.2.2.1, hv'.2.2.2]
    iframe Hactual
    isplitl
    · unfold flag.ownMapN
      iright; iexact Hm
    isplitl
    · simp only [flag.FlagSetSt.add]
      iexact Hargs
    isplitl
    · ipureintro; exact ⟨hv'.1, hv'.2.1, hwf⟩
    isplitl
    · ipureintro
      exact flag.formal_add ⟨name, usage, GoInterface.ok ii, text⟩ _ Hfm
    isplitl
    · ipureintro
      exact flag.actual_add Hwf ⟨name, usage, GoInterface.ok ii, text⟩ _ Hfresh Ham
    isplitl
    · imodintro
      iintro %n %l %hl
      by_cases e : name = n
      · subst e
        rw [GMap.lookup_insert] at hl
        obtain rfl := Option.some.inj hl
        iexists _
        isplitl
        · ipureintro
          exact ⟨List.mem_append_right _ (List.mem_singleton.2 rfl), rfl⟩
        · unfold flag.isFlagPtr
          iexact Hfl
      · rw [GMap.lookup_insert_ne _ _ e] at hl
        ihave ⟨%fl, %hfl, #Hl⟩ := Hptrs $$ %_ %_ %hl
        iexists fl
        iframe Hl
        ipureintro
        exact ⟨List.mem_append_left _ hfl.1, hfl.2⟩
    · imodintro
      iintro %fl %hfl
      rcases List.mem_append.1 hfl with hfl | hfl
      · iapply Hvals
        ipureintro; exact hfl
      · obtain rfl := List.mem_singleton.1 hfl
        iexact Hval
  by_cases hf0 : v.formal' = map.nil
  · rw [decide_eq_true hf0, hf0]
    wp_auto
    ihave %he := flag.ownMapN_nil _ $$ Hformal
    subst he
    wp_apply wp_map_make1 (K := GoString) (V := Loc) as %r Hm
    wp_apply wp_mapInsert $$ Hm as Hm
    iapply Hfin $$ [] Hf Hm
    ipureintro
    exact ⟨Hu, Hpa, rfl, rfl⟩
  · rw [decide_eq_false hf0]
    wp_auto
    ihave Hm := flag.ownMapN_not_nil _ _ hf0 $$ Hformal
    wp_apply wp_mapInsert $$ Hm as Hm
    iapply Hfin $$ [] Hf Hm
    ipureintro
    exact ⟨Hu, Hpa, rfl, rfl⟩

theorem flag.FlagSet.Var.wp_proof : flag.FlagSet.Var.spec (GF := GF) (hG := hG) := by
  intro f st value name usage text P Hname Hfresh
  iintro %Φ ⟨#Hpkg, H, #Hval, #Hstr, HP⟩ HΦ
  iapply flag.FlagSet.Var.wp_proofText f st value name usage (fun t => t = text) P Hname Hfresh $$ [H HP]
  · iframe H HP
    iframe #
    iapply flag.valueText_of_string $$ Hstr
  inext
  iintro %t ⟨%ht, H, HP⟩
  subst ht
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial

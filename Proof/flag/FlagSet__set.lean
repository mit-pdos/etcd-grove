/-
`(*FlagSet).set` (see its spec).
-/
module

public import Spec.flag.FlagSet__set
public import Proof.flag.Lemmas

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

theorem flag.FlagSet.set.wp_proof : flag.FlagSet.set.spec (GF := GF) (hG := hG) := by
  intro f st fl s P Q Hfl
  wp_start as ⟨H, #Hset, HP⟩
  unfold flag.ownFlagSet
  icases H with ⟨%v, %fm, %am, H⟩
  iNamed H
  obtain ⟨Hu, Hpa, Hwf⟩ := Hv
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 ((Hfm fl.Name').2 (List.mem_map_of_mem Hfl))
  ihave ⟨%fl', %hfl', #Hl⟩ := Hptrs $$ %_ %_ %hl
  obtain rfl := Hwf.unique hfl'.1 Hfl hfl'.2
  wp_auto
  wp_apply flag.wp_lookup2N $$ Hformal as Hformal
  simp only [hl, Option.getD_some, Option.isSome_some, decide_true]
  wp_auto
  unfold flag.valueSet
  ihave Hl' := Hl
  iunfold flag.isFlagPtr at Hl'
  iStructNamed Hl'
  icases Hset with ⟨%ii, %hii, #Hset⟩
  rw [hii] at *
  wp_auto
  wp_apply Hset $$ HP as HQ
  have hwf : (st.setAll [fl'.Name']).wf := flag.wf_setAll Hwf _ (by
    intro n hn; rw [List.mem_singleton.1 hn]; exact List.mem_map_of_mem Hfl)
  ihave Hfin : (∀ v' : _root_.Perennial.flag.FlagSet, ⌜v'.undef' = map.nil ∧ v'.parsed' = st.parsed ∧
        v'.args' = v.args' ∧ v'.formal' = v.formal'⌝ → f ↦ v' -∗
        v'.actual' ↦$ (<[fl'.Name' := l]> am) -∗ Φ #GoInterface.nil) $$ [HΦ Hformal HQ]
  · iintro %v' %hv' Hf Hm
    iapply HΦ
    iframe HQ
    iexists v', fm, _
    unfold named
    iframe Hf
    rw [hv'.2.2.1, hv'.2.2.2]
    iframe Hformal
    isplitl
    · unfold flag.ownMapN
      iright; iexact Hm
    isplitl
    · simp only [flag.FlagSetSt.setAll]
      iexact Hargs
    isplitl
    · ipureintro; exact ⟨hv'.1, hv'.2.1, hwf⟩
    isplitl
    · ipureintro; exact Hfm
    isplitl
    · ipureintro
      exact flag.actual_set _ _ hl Ham
    isplitl
    · simp only [flag.FlagSetSt.setAll]
      imodintro; iexact Hptrs
    · simp only [flag.FlagSetSt.setAll]
      imodintro; iexact Hvals
  by_cases hf0 : v.actual' = map.nil
  · rw [decide_eq_true hf0, hf0]
    wp_auto
    ihave %he := flag.ownMapN_nil _ $$ Hactual
    subst he
    wp_apply wp_map_make1 (K := GoString) (V := Loc) as %r Hm
    wp_apply wp_mapInsert $$ Hm as Hm
    iapply Hfin $$ [] Hf Hm
    ipureintro
    exact ⟨Hu, Hpa, rfl, rfl⟩
  · rw [decide_eq_false hf0]
    wp_auto
    ihave Hm := flag.ownMapN_not_nil _ _ hf0 $$ Hactual
    wp_apply wp_mapInsert $$ Hm as Hm
    iapply Hfin $$ [] Hf Hm
    ipureintro
    exact ⟨Hu, Hpa, rfl, rfl⟩

end proof

end EtcdGrove
end Perennial

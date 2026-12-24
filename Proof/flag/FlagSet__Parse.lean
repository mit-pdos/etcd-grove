/-
`(*FlagSet).Parse` (see its spec): one `parseOne` per argument, then one that finds none.
-/
module

public import Spec.flag.FlagSet__Parse
public import Proof.flag.Lemmas
public import Spec.flag.FlagSet__parseOne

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

theorem flag.FlagSet.Parse.wp_proof
    (wp_parseOne : flag.FlagSet.parseOne.spec (GF := GF) (hG := hG)) :
    flag.FlagSet.Parse.spec (GF := GF) (hG := hG) := by
  intro f st arguments sets rest P Hrest
  wp_start as ⟨H, #Hargs', #Hsets, HP⟩
  unfold flag.ownFlagSet
  icases H with ⟨%v, %fm, %am, H⟩
  iNamed H
  wp_auto
  -- the state after `i` arguments
  let S : Nat → flag.FlagSetSt := fun i =>
    { st.setAll ((sets.take i).map Prod.fst) with
      args := (sets.drop i).map (fun a => flag.argText a.1 a.2) ++ rest, parsed := true }
  ihave HI : (∃ i : Nat, "H" ∷ flag.ownFlagSet f (S i) ∗ "HP" ∷ P i ∗ "%Hi" ∷ ⌜i ≤ sets.length⌝)
      $$ [Hf Hformal Hactual HP]
  · iexists 0
    iframe HP
    isplitl
    · unfold flag.ownFlagSet named
      iexists _, fm, am
      iframe Hf Hformal Hactual
      isplitl
      · simp only [S, List.drop_zero]
        iexact Hargs'
      isplitl
      · ipureintro
        exact ⟨Hv.1, rfl, ⟨Hv.2.2.nodup, Hv.2.2.names, by
          intro n hn
          simp only [S, flag.FlagSetSt.setAll, List.take_zero, List.map_nil, List.append_nil] at hn
          exact Hv.2.2.sets n hn⟩⟩
      isplitl
      · ipureintro; exact Hfm
      isplitl
      · ipureintro
        intro n l
        simp only [S, flag.FlagSetSt.setAll, List.take_zero, List.map_nil, List.append_nil]
        exact Ham n l
      isplitl
      · simp only [S, flag.FlagSetSt.setAll]
        imodintro; iexact Hptrs
      · simp only [S, flag.FlagSetSt.setAll]
        imodintro; iexact Hvals
    · ipureintro; exact Nat.zero_le _
  wp_for HI
  rcases Nat.lt_or_eq_of_le Hi with hlt | heq
  · -- one more flag
    obtain ⟨a, ha⟩ : ∃ a, sets[i]? = some a := ⟨_, List.getElem?_eq_getElem hlt⟩
    iunfold flag.valueSets at Hsets
    ihave ⟨%fl, %hfl, #Hset⟩ := Hsets $$ %i %a %ha
    obtain ⟨h1, h2, h3⟩ := hfl
    have hargs : (S i).args = flag.argText fl.Name' a.2 ::
        ((sets.drop (i + 1)).map (fun a => flag.argText a.1 a.2) ++ rest) := by
      obtain ⟨hlt', he⟩ := List.getElem?_eq_some_iff.1 ha
      simp only [S, List.drop_eq_getElem_cons hlt, he, List.map_cons, List.cons_append, h2]
    have hS : ({ (S i).setAll [fl.Name'] with
        args := (sets.drop (i + 1)).map (fun a => flag.argText a.1 a.2) ++ rest } : flag.FlagSetSt) = S (i + 1) := by
      obtain ⟨hlt', he⟩ := List.getElem?_eq_some_iff.1 ha
      simp only [S, flag.FlagSetSt.setAll, List.take_succ_eq_append_getElem hlt, he, List.map_append, List.map_cons,
        List.map_nil, h2, List.append_assoc]
    wp_apply wp_parseOne.1 f (S i) fl a.2 _ (P i) (P (i + 1)) h1 (h2 ▸ h3) hargs $$ [H HP] as ⟨H, HP⟩
    · iframe H HP
      iexact Hset
    rw [hS]
    wp_for_post
    iframe
    iexists i + 1
    iframe
    ipureintro; exact hlt
  · subst heq
    have hstop : flag.stopsParse (S sets.length).args := by
      simp only [S, List.drop_length, List.map_nil, List.nil_append]; exact Hrest
    wp_apply wp_parseOne.2 f (S sets.length) hstop $$ [H] as H
    · iexact H
    wp_for_post
    have hS : S sets.length = { st.setAll (sets.map Prod.fst) with args := rest, parsed := true } := by
      simp only [S, List.drop_length, List.map_nil, List.nil_append, List.take_length]
    rw [hS]
    iapply HΦ
    iframe HP
    unfold flag.ownFlagSet
    iexact H

end proof

end EtcdGrove
end Perennial

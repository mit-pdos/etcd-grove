/-
`(*FlagSet).Visit` (see its spec).
-/
module

public import Spec.flag.FlagSet__Visit
public import Proof.flag.Lemmas
public import Spec.flag.sortFlags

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

theorem flag.FlagSet.Visit.wp_proof (wp_sortFlags : flag.sortFlags.spec (GF := GF) (hG := hG)) :
    flag.FlagSet.Visit.spec (GF := GF) (hG := hG) := by
  intro f st fn Q Hbound
  wp_start as ⟨H, HQ, #Hfn⟩
  unfold flag.ownFlagSet
  icases H with ⟨%v, %fm, %am, H⟩
  iNamed H
  have hnd : (st.visited.map (·.Name')).Nodup := by
    unfold flag.FlagSetSt.visited
    exact List.Nodup.sublist ((List.filter_sublist).map _) Hv.2.2.nodup
  have hdom : ∀ n, (am !! n).isSome ↔ n ∈ st.visited.map (·.Name') := by
    intro n
    unfold flag.FlagSetSt.visited
    constructor
    · intro h
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 h
      have h1 := (Ham n l).1 hl
      obtain ⟨fl, hfl, rfl⟩ := List.mem_map.1 ((Hfm n).1 (by rw [h1.1]; rfl))
      exact List.mem_map.2 ⟨fl, List.mem_filter.2 ⟨hfl, decide_eq_true h1.2⟩, rfl⟩
    · intro h
      obtain ⟨fl, hfl, rfl⟩ := List.mem_map.1 h
      have h2 := List.mem_filter.1 hfl
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 ((Hfm fl.Name').2 (List.mem_map.2 ⟨fl, h2.1, rfl⟩))
      rw [(Ham fl.Name' l).2 ⟨hl, of_decide_eq_true h2.2⟩]; rfl
  have hlenb : st.visited.length ≤ 2 ^ 62 := by
    unfold flag.FlagSetSt.visited
    exact Nat.le_trans (List.length_filter_le _ _) Hbound
  wp_auto
  wp_apply wp_sortFlags _ _ st.visited hnd hdom hlenb $$ [Hactual] as %s %ls %fls' ⟨Hactual, Hs, %Hord, #Hls⟩
  · iframe Hactual
    imodintro
    iintro %n %l %hl
    have hl' := (Ham n l).1 hl
    ihave ⟨%fl, %hfl, #Hl⟩ := Hptrs $$ %_ %_ %hl'.1
    iexists fl
    iframe Hl
    ipureintro
    refine ⟨?_, hfl.2⟩
    unfold flag.FlagSetSt.visited
    exact List.mem_filter.2 ⟨hfl.1, by rw [hfl.2]; exact decide_eq_true hl'.2⟩
  obtain ⟨Hord, Hlen⟩ := Hord
  ihave HQ := HQ $$ [Hf Hformal Hactual]
  · iexists v, fm, am
    iframe Hf Hformal Hactual
    iframe #
    ipureintro
    exact ⟨Hv, Hfm, Ham⟩
  ihave %Hsl := ownSlice_len _ _ _ $$ Hs
  ihave HI : ∃ (i : w64) (l0 : Loc),
      "i" ∷ i_ptr ↦ i ∗ "flag" ∷ flag_ptr ↦ l0 ∗ "fn" ∷ fn_ptr ↦ fn ∗ "Hs" ∷ s ↦* ls ∗
      "HQ" ∷ Q (fls'.take (sint.nat i)) ∗ "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z s.len⌝
    $$ [i flag fn Hs HQ]
  · iexists (W64 0), _
    iframe
    ipureintro
    exact ⟨by decide, Hsl.2⟩
  wp_for HI
  have hn : sint.nat s.len = (sint.Z s.len).toNat := rfl
  have hni : sint.nat i = (sint.Z i).toNat := rfl
  wp_if_destruct
  · obtain ⟨l, hl⟩ : ∃ l, ls[sint.nat i]? = some l := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨fl, hfl⟩ : ∃ fl, fls'[sint.nat i]? = some fl := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hsplit : fls' = fls'.take (sint.nat i) ++ fl :: fls'.drop (sint.nat i + 1) := by
      obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 hfl
      rw [← List.drop_eq_getElem_cons h, List.take_append_drop]
    have hnext : fls'.take (sint.nat i) ++ [fl] = fls'.take (sint.nat (i + W64 1)) := by
      have hsum : sint.nat (i + W64 1) = sint.nat i + 1 := by word
      rw [hsum, List.take_add_one, hfl]; rfl
    have hll := And.intro hl hfl
    have hord := hsplit ▸ Hord
    ihave #Hl := Hls $$ %_ %l %fl %hll
    rw [ite_eq_left (by omega)]
    wp_apply wp_load_slice_index s (sint.Z i) ls _ l (by omega) $$ [Hs] as Hs
    · iframe Hs
      ipureintro; exact hl
    wp_apply Hfn $$ %_ %_ %fl %l %hord Hl HQ as HQ
    wp_for_post
    rw [hnext]
    iframe
    iexists _, _
    iframe
    ipureintro
    word
  · iapply HΦ $$ %fls'
    rw [List.take_of_length_le (by omega)]
    iframe HQ
    ipureintro; exact Hord

end proof

end EtcdGrove
end Perennial

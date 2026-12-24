/-
`(*FlagSet).VisitAll` (see its spec).
-/
module

public import Spec.flag.FlagSet__VisitAll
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

theorem flag.FlagSet.VisitAll.wp_proof (wp_sortFlags : flag.sortFlags.spec (GF := GF) (hG := hG)) :
    flag.FlagSet.VisitAll.spec (GF := GF) (hG := hG) := by
  intro f st fn Q Hbound
  wp_start as ⟨H, HQ, #Hfn⟩
  unfold flag.ownFlagSet
  icases H with ⟨%v, %fm, %am, H⟩
  iNamed H
  have hnd := Hv.2.2.nodup
  have hdom := Hfm
  have hlenb := Hbound
  wp_auto
  wp_apply wp_sortFlags _ _ st.flags hnd hdom hlenb $$ [Hformal] as %s %ls %fls' ⟨Hformal, Hs, %Hord, #Hls⟩
  · iframe Hformal
    imodintro
    iintro %n %l %hl
    iapply Hptrs $$ %_ %_ %hl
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

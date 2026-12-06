/-
Lean-first (no Rocq counterpart).

The proof of `samePairs`: the lengths, then the loop's invariant is that the entries before
the index are equal.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.samePairs
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.ModelLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
open bbolt (Data BktData BoltEnt bktEnts)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

theorem samePairs.wp_proof : samePairs.spec (GF := GF) (hG := hG) := by
  intro a b es es' dqa dqb
  wp_start as ⟨Ha, Hb⟩
  unfold pairsOwn
  icases Ha with ⟨%pa, Ha, %Hpa⟩
  icases Hb with ⟨%pb, Hb, %Hpb⟩
  ihave %Hla := ownSlice_len $$ Ha
  ihave %Hlb := ownSlice_len $$ Hb
  have Hinj : es = es' ↔ pa = pb := by
    rw [← Hpa, ← Hpb]
    exact ⟨map_entOf_inj, fun h => by rw [h]⟩
  wp_auto
  wp_if_destruct
  · have Heq := Hif; clear Hif
    rename_i iu_ptr
    irename : (iu_ptr ↦ zero_val w64 : IProp GF) => Hiu
    ihave HI : (∃ (i j : w64),
        "i" ∷ i_ptr ↦ i ∗ "Hiu" ∷ iu_ptr ↦ j ∗
        "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z a.len ∧
          pa.take (sint.nat i) = pb.take (sint.nat i)⌝ : IProp GF) $$ [i Hiu]
    · iexists W64 0, _
      iframe
      ipureintro; refine ⟨by word, by word, rfl⟩
    wp_for HI
    wp_if_destruct
    · have Hb' : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z a.len := ⟨Hi.1, Hif⟩
      have Hb2' : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z b.len := by rw [← Heq]; exact Hb'
      list_elem pa (sint.nat i) as w
      list_elem pb (sint.nat i) as w2
      simp only [Hb', _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index a (sint.Z i) pa _ w Hi.1 $$ [Ha] as Ha
      · iframe; ipureintro; exact Hw_lookup
      try wp_auto
      simp only [Hb'.2, Hb2'.2, Hb', Hb2', _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index a (sint.Z i) pa _ w Hi.1 $$ [Ha] as Ha
      · iframe; ipureintro; exact Hw_lookup
      try wp_auto
      simp only [Hb'.2, Hb2'.2, Hb', Hb2', _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index b (sint.Z i) pb _ w2 Hi.1 $$ [Hb] as Hb
      · iframe; ipureintro; exact Hw2_lookup
      try wp_auto
      have Hne : w ≠ w2 → decide (es = es') = false := fun hne => decide_eq_false (fun h => hne (by
        rw [Hinj] at h; subst h; rw [Hw_lookup] at Hw2_lookup; exact Option.some.inj Hw2_lookup))
      wp_if_destruct
      · have Hk := Hif; clear Hif
        try wp_auto
        wp_if_destruct
        · have hw : w = w2 := by
            cases w; cases w2; simp only at Hk Hif; rw [Hk, Hif]
          wp_for_post
          iframe
          iexists i + W64 1, _
          iframe
          ipureintro
          refine ⟨by word, by word, ?_⟩
          rw [show sint.nat (i + W64 1) = sint.nat i + 1 by word, List.take_add_one,
            List.take_add_one, Hi.2.2, Hw_lookup, Hw2_lookup, hw]
        · wp_for_post
          rw [Hne (fun h => Hif (by rw [h]))]
          iapply HΦ
          isplitl [Ha]
          · iexists pa; iframe; ipureintro; exact Hpa
          isplitl [Hb]
          · iexists pb; iframe; ipureintro; exact Hpb
          ipureintro; rfl
      · wp_for_post
        rw [Hne (fun h => Hif (by rw [h]))]
        iapply HΦ
        isplitl [Ha]
        · iexists pa; iframe; ipureintro; exact Hpa
        isplitl [Hb]
        · iexists pb; iframe; ipureintro; exact Hpb
        ipureintro; rfl
    · have h1 : pa.length = sint.nat i := by word
      have h2 : pb.length = sint.nat i := by rw [Hlb.1, ← Heq]; word
      have heq : pa = pb := by
        have := Hi.2.2
        rwa [← h1, List.take_length, h1, ← h2, List.take_length] at this
      rw [decide_eq_true (Hinj.2 heq)]
      iapply HΦ
      isplitl [Ha]
      · iexists pa; iframe; ipureintro; exact Hpa
      isplitl [Hb]
      · iexists pb; iframe; ipureintro; exact Hpb
      ipureintro; rfl
  · rw [decide_eq_false (fun h => Hif (by
      rw [Hinj] at h; subst h; exact w64_eq_of_nat _ _ Hla.2 Hlb.2 (by rw [← Hla.1, ← Hlb.1])))]
    iapply HΦ
    isplitl [Ha]
    · iexists pa; iframe; ipureintro; exact Hpa
    isplitl [Hb]
    · iexists pb; iframe; ipureintro; exact Hpb
    ipureintro; rfl

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial

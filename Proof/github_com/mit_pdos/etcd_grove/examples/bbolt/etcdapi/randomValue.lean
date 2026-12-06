/-
Lean-first (no Rocq counterpart).

The proof of `randomValue`: a size of 1 to `smallValue` or `largeValue`, one random letter, the
slice filled with it.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.randomValue
public import Perennial.Spec.math.rand.Intn
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.WireLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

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

theorem randomValue.wp_proof (wp_Intn : math.rand.Intn.spec (GF := GF) (hG := hG)) :
    randomValue.spec (GF := GF) (hG := hG) := by
  wp_start
  ihave #Hr : (isPkgInit (PROP := IProp GF) pkg_id.math.rand) $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_Intn (W64 8) as %x %Hx
  · (try iframe Hr); ipureintro; decide
  try wp_auto
  wp_apply wp_Intn (W64 2) as %b %Hb
  · (try iframe Hr); ipureintro; decide
  try wp_auto
  wp_if_destruct
  · wp_apply wp_Intn (W64 16384) as %z %Hz
    · (try iframe Hr); ipureintro; decide
    try wp_auto
    have hsz : 1 ≤ sint.Z (W64 1 + z) ∧ sint.Z (W64 1 + z) ≤ 16384 := by word
    generalize W64 1 + z = sz at hsz ⊢
    wp_apply wp_Intn (W64 4) as %y %Hy
    · (try iframe Hr); ipureintro; decide
    try wp_auto
    wp_apply wp_slice_make2 (V := w8) sz as %bsl ⟨Hb, -⟩
    · ipureintro; word
    try wp_auto
    irename : (_ ↦ (zero_val w64 : w64) : IProp GF) => iu
    have hn : 1 ≤ sint.nat sz ∧ sint.nat sz ≤ 16384 := by word
    ihave %Hbl := ownSlice_len $$ Hb
    rw [List.length_replicate] at Hbl
    ihave HI : (∃ (k j : w64),
        "i" ∷ i_ptr ↦ k ∗ "iu" ∷ _ ↦ j ∗ "b" ∷ b_ptr ↦ bsl ∗
        "Hb" ∷ bsl ↦* (List.replicate (sint.nat k) (W8 (sint.Z (W64 97 + y))) ++
            List.replicate (sint.nat sz - sint.nat k) (zero_val w8)) ∗
        "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z bsl.len⌝ : IProp GF) $$ [i iu b Hb]
    · iexists W64 0, _
      rw [show sint.nat (W64 0) = 0 from rfl, List.replicate_zero, List.nil_append, Nat.sub_zero]
      iframe
      ipureintro; exact ⟨by decide, Hbl.2⟩
    wp_for HI
    wp_if_destruct
    · have hlt : sint.Z k < sint.Z bsl.len := by simpa [intoVal_eq_iff] using Hif
      clear Hif
      have hkn : sint.nat k < sint.nat sz := by rw [Hbl.1]; word
      simp only [show 0 ≤ sint.Z k ∧ sint.Z k < sint.Z bsl.len from ⟨Hk.1, hlt⟩, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index bsl (sint.Z k) _ _ (zero_val w8) Hk.1 $$ [Hb] as Hb
      · iframe; ipureintro; exact fill_get _ _ _ _ hkn
      try wp_auto
      rw [ite_eq_left (by exact ⟨Hk.1, hlt⟩)]
      wp_apply wp_store_slice_index bsl (sint.Z k) _ (W8 (sint.Z (W64 97 + y))) $$ [Hb] as Hb
      · iframe; ipureintro; exact fill_bound _ _ k _ Hk.1 hkn
      try wp_auto
      wp_for_post
      iframe
      iexists k + W64 1, k
      have hs := sint_nat_succ_of_lt k bsl.len Hk.1 hlt
      have hk' := sint_succ_le_of_lt k bsl.len Hk.1 hlt
      rw [show (sint.Z k).toNat = sint.nat k from rfl, fill_set _ _ _ _ hkn, hs]
      iframe
      ipureintro; exact hk'
    · have hge : ¬ sint.Z k < sint.Z bsl.len := by simpa [intoVal_eq_iff] using Hif
      clear Hif
      have hk : sint.nat k = sint.nat sz := by rw [Hbl.1]; word
      rw [hk, Nat.sub_self, List.replicate_zero, List.append_nil]
      try rw [ite_eq_left (by simp [intoVal_eq_iff, hge])]
      try wp_auto
      wp_apply wp_bytes_to_string _ _ (DFrac.own 1) $$ [$Hb] as Hb
      try wp_auto
      iapply HΦ
      ipureintro
      exact ⟨_, sint.nat sz, letter_of_intn y Hy, hn.1, hn.2, rfl⟩
  · have hsz : 1 ≤ sint.Z (W64 1 + x) ∧ sint.Z (W64 1 + x) ≤ 16384 := by word
    generalize W64 1 + x = sz at hsz ⊢
    clear Hif
    wp_apply wp_Intn (W64 4) as %y %Hy
    · (try iframe Hr); ipureintro; decide
    try wp_auto
    wp_apply wp_slice_make2 (V := w8) sz as %bsl ⟨Hb, -⟩
    · ipureintro; word
    try wp_auto
    irename : (_ ↦ (zero_val w64 : w64) : IProp GF) => iu
    have hn : 1 ≤ sint.nat sz ∧ sint.nat sz ≤ 16384 := by word
    ihave %Hbl := ownSlice_len $$ Hb
    rw [List.length_replicate] at Hbl
    ihave HI : (∃ (k j : w64),
        "i" ∷ i_ptr ↦ k ∗ "iu" ∷ _ ↦ j ∗ "b" ∷ b_ptr ↦ bsl ∗
        "Hb" ∷ bsl ↦* (List.replicate (sint.nat k) (W8 (sint.Z (W64 97 + y))) ++
            List.replicate (sint.nat sz - sint.nat k) (zero_val w8)) ∗
        "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z bsl.len⌝ : IProp GF) $$ [i iu b Hb]
    · iexists W64 0, _
      rw [show sint.nat (W64 0) = 0 from rfl, List.replicate_zero, List.nil_append, Nat.sub_zero]
      iframe
      ipureintro; exact ⟨by decide, Hbl.2⟩
    wp_for HI
    wp_if_destruct
    · have hlt : sint.Z k < sint.Z bsl.len := by simpa [intoVal_eq_iff] using Hif
      clear Hif
      have hkn : sint.nat k < sint.nat sz := by rw [Hbl.1]; word
      simp only [show 0 ≤ sint.Z k ∧ sint.Z k < sint.Z bsl.len from ⟨Hk.1, hlt⟩, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index bsl (sint.Z k) _ _ (zero_val w8) Hk.1 $$ [Hb] as Hb
      · iframe; ipureintro; exact fill_get _ _ _ _ hkn
      try wp_auto
      rw [ite_eq_left (by exact ⟨Hk.1, hlt⟩)]
      wp_apply wp_store_slice_index bsl (sint.Z k) _ (W8 (sint.Z (W64 97 + y))) $$ [Hb] as Hb
      · iframe; ipureintro; exact fill_bound _ _ k _ Hk.1 hkn
      try wp_auto
      wp_for_post
      iframe
      iexists k + W64 1, k
      have hs := sint_nat_succ_of_lt k bsl.len Hk.1 hlt
      have hk' := sint_succ_le_of_lt k bsl.len Hk.1 hlt
      rw [show (sint.Z k).toNat = sint.nat k from rfl, fill_set _ _ _ _ hkn, hs]
      iframe
      ipureintro; exact hk'
    · have hge : ¬ sint.Z k < sint.Z bsl.len := by simpa [intoVal_eq_iff] using Hif
      clear Hif
      have hk : sint.nat k = sint.nat sz := by rw [Hbl.1]; word
      rw [hk, Nat.sub_self, List.replicate_zero, List.append_nil]
      try rw [ite_eq_left (by simp [intoVal_eq_iff, hge])]
      try wp_auto
      wp_apply wp_bytes_to_string _ _ (DFrac.own 1) $$ [$Hb] as Hb
      try wp_auto
      iapply HΦ
      ipureintro
      exact ⟨_, sint.nat sz, letter_of_intn y Hy, hn.1, hn.2, rfl⟩

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial

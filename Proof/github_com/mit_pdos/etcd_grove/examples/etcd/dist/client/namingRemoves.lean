/-
Proof of `namingRemoves.spec`: a scan.
Lean-first (no Rocq counterpart); #102 item 7.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.namingRemoves
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.server.v3.etcdserver naming
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

theorem namingRemoves.wp_proof : namingRemoves.spec (GF := GF) (hG := hG) := by
  intro sl us a
  wp_start as #Hu
  iunfold upsAt at Hu
  icases Hu with ⟨%ls, #Hs, #Hus⟩
  ihave %Hlen := BigSepL2.bigSepL2_length $$ Hus
  ihave %Hl := ownSlice_len $$ Hs
  wp_auto
  ihave HI : (∃ (j : w64) (b0 : Loc), "i" ∷ i_ptr ↦ j ∗ "up" ∷ up_ptr ↦ b0 ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z sl.len ∧ ¬ upMsDels (us.take (sint.nat j)) a⌝ : IProp GF) $$ [i up]
  · iexists W64 0, _
    iframe
    ipureintro; refine ⟨by word, by word, ?_⟩
    rw [show sint.nat (W64 0) = 0 from rfl]; simp [upMsDels]
  wp_for HI
  wp_if_destruct
  · have Hb' : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z sl.len := ⟨Hj.1, Hif⟩
    simp only [Hb', _root_.and_self, ↓reduceIte]
    list_elem ls (sint.nat j) as p
    obtain ⟨u, hu⟩ : ∃ u, us[sint.nat j]? = some u :=
      ⟨_, List.getElem?_eq_getElem (by rw [← Hlen]; exact (List.getElem?_eq_some_iff.1 Hp_lookup).1)⟩
    wp_apply wp_load_slice_index sl (sint.Z j) ls DFrac.discard p Hj.1 $$ [Hs] as -
    · iframe #; ipureintro; exact Hp_lookup
    ihave #Hp := BigSepL2.bigSepL2_lookup Hp_lookup hu $$ Hus
    iunfold isUp at Hp
    icases Hp with ⟨%osl, #Hpv, -⟩
    ihave #Hpf := Hpv
    iStructNamed Hpf
    ihave #Hpu := Update
    iStructNamed Hpu
    have Htake : us.take (sint.nat (j + W64 1)) = us.take (sint.nat j) ++ [u] := by
      rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word, List.take_add_one, hu]; rfl
    have hstep : ¬ (u.op = W8 1 ∧ u.key = nmDir ++ a) → ¬ upMsDels (us.take (sint.nat (j + W64 1))) a := by
      rw [Htake]
      rintro hn ⟨w, hw, h1, h2⟩
      rcases List.mem_append.1 hw with hw | hw
      · exact Hj.2.2 ⟨w, hw, h1, h2⟩
      · rw [List.mem_singleton.1 hw] at h1 h2; exact hn ⟨h1, h2⟩
    (try wp_auto)
    wp_if_destruct
    · wp_if_destruct
      · (try wp_auto)
        wp_for_post
        iapply HΦ
        ipureintro
        simp only [true_iff]
        exact ⟨u, List.mem_of_getElem? hu, by assumption, by assumption⟩
      · have h2 := Hif
        (try wp_auto)
        wp_for_post
        iframe
        iexists j + W64 1, _
        iframe
        ipureintro
        refine ⟨by word, by word, hstep fun h => h2 ?_⟩
        rw [h.2]; rfl
    · have h1 := Hif
      (try wp_auto)
      wp_for_post
      iframe
      iexists j + W64 1, _
      iframe
      ipureintro
      exact ⟨by word, by word, hstep fun h => h1 h.1⟩
  · (try wp_auto)
    iapply HΦ
    ipureintro
    have : us.take (sint.nat j) = us := List.take_of_length_le (by rw [← Hlen]; word)
    rw [this] at Hj
    simp only [Bool.false_eq_true, false_iff]
    exact Hj.2.2

end proof

end etcd_dist_client
end EtcdGrove
end Perennial

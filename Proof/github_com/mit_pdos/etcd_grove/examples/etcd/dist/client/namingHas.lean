/-
Proof of `namingHas.spec`: a scan.
Lean-first (no Rocq counterpart); #102 item 7.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.namingHas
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

theorem namingHas.wp_proof : namingHas.spec (GF := GF) (hG := hG) := by
  intro sl l a
  wp_start as #Hs
  ihave %Hl := ownSlice_len $$ Hs
  wp_auto
  ihave HI : (∃ (j : w64) (b0 : GoString), "i" ∷ i_ptr ↦ j ∗ "b" ∷ b_ptr ↦ b0 ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z sl.len ∧ a ∉ l.take (sint.nat j)⌝ : IProp GF) $$ [i b]
  · iexists W64 0, _
    iframe
    ipureintro; refine ⟨by word, by word, ?_⟩
    rw [show sint.nat (W64 0) = 0 from rfl]; simp
  wp_for HI
  wp_if_destruct
  · have Hb' : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z sl.len := ⟨Hj.1, Hif⟩
    simp only [Hb', _root_.and_self, ↓reduceIte]
    list_elem l (sint.nat j) as b1
    wp_apply wp_load_slice_index sl (sint.Z j) l DFrac.discard b1 Hj.1 $$ [Hs] as -
    · iframe #; ipureintro; exact Hb1_lookup
    (try wp_auto)
    wp_if_destruct
    · (try wp_auto)
      wp_for_post
      have hm : a ∈ l := Hif ▸ List.mem_of_getElem? Hb1_lookup
      rw [show decide (a ∈ l) = true from decide_eq_true hm]
      iapply HΦ
      itrivial
    · (try wp_auto)
      wp_for_post
      iframe
      iexists j + W64 1, _
      iframe
      ipureintro
      refine ⟨by word, by word, ?_⟩
      rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word, List.take_add_one, Hb1_lookup]
      intro hm
      rcases List.mem_append.1 hm with hm | hm
      · exact Hj.2.2 hm
      · simp only [Option.toList_some, List.mem_singleton] at hm; exact Hif hm
  · (try wp_auto)
    have h : a ∉ l := by
      rw [← List.take_of_length_le (l := l) (i := sint.nat j) (by word)]; exact Hj.2.2
    rw [show decide (a ∈ l) = false from decide_eq_false h]
    iapply HΦ
    itrivial

end proof

end etcd_dist_client
end EtcdGrove
end Perennial

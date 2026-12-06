/-
Lean-first (no Rocq counterpart).

The proof of `upTo`: the loop over `pairs(b)`; what is left of the pure loop `upLoop` from the
index on, after the entries collected, is the whole loop's result, which is `upToA` (`upLoop_upToA`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.upTo
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.pairs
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

theorem upTo.wp_proof (wp_pairs : pairs.spec (GF := GF) (hG := hG)) :
    upTo.spec (GF := GF) (hG := hG) := by
  intro l b dq op
  wp_start as Hm
  try wp_auto
  wp_apply wp_pairs l b dq $$ [$Hm] as %psl ⟨Hm, Hpo⟩
  unfold pairsOwn
  icases Hpo with ⟨%pls, Hpls, %Hpe⟩
  ihave %Hlp := ownSlice_len $$ Hpls
  try wp_auto
  ihave HI : (∃ (j : w64) (asl : GoSlice) (acc : List EPair) (pv : EPair),
      "i" ∷ i_ptr ↦ j ∗ "ps" ∷ ps_ptr ↦ asl ∗ "p" ∷ p_ptr ↦ pv ∗
      "Hacc" ∷ asl ↦* acc ∗ "Hcap" ∷ ownSliceCap EPair asl (DFrac.own 1) ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z psl.len ∧
        upLoop op.Key' (acc.map entOf) ((pls.drop (sint.nat j)).map entOf) = upToA b op⌝ : IProp GF)
      $$ [i ps p]
  · iexists W64 0, _, [], _
    iframe
    isplitl; · iapply ownSlice_nil
    isplitl; · iapply ownSliceCap_nil
    ipureintro
    refine ⟨by word, by word, ?_⟩
    rw [show sint.nat (W64 0) = 0 from rfl, List.drop_zero, Hpe, List.map_nil, upLoop_upToA]
  wp_for HI
  by_cases Hif : sint.Z j < sint.Z psl.len
  · (try simp only [decide_eq_true Hif, ↓reduceIte]); wp_pures; cleanup_bool_decide
    (try wp_auto); cleanup_bool_decide
    have Hb' : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z psl.len := ⟨Hj.1, Hif⟩
    try simp only [Hb', _root_.and_self, ↓reduceIte]
    list_elem pls (sint.nat j) as pp
    wp_apply wp_load_slice_index psl (sint.Z j) pls _ pp Hj.1 $$ [Hpls] as Hpls
    · iframe; ipureintro; exact Hpp_lookup
    try wp_auto
    wp_apply wp_slice_literal (V := EPair) [pp]
    isplitr
    · ipureintro; rfl
    iintro %sl2 ⟨Hsl2, -⟩
    wp_apply wp_slice_append $$ [$Hacc $Hcap $Hsl2] as %asl' ⟨Hacc, Hcap, -⟩
    try wp_auto
    have Hloop := Hj.2.2
    rw [drop_map_cons entOf pls _ pp Hpp_lookup] at Hloop
    wp_if_destruct
    · -- the key: break
      wp_for_post
      try wp_auto
      iapply HΦ
      iframe
      ipureintro
      rw [← Hloop]
      unfold upLoop
      rw [if_pos (by simp only [entOf]; exact Hif), List.map_append, List.map_singleton]
    · wp_for_post
      iframe
      iexists j + W64 1, asl', acc ++ [pp], pp
      iframe
      ipureintro
      refine ⟨by word, by word, ?_⟩
      rw [← Hloop, show sint.nat (j + W64 1) = sint.nat j + 1 by word]
      conv => rhs; unfold upLoop
      rw [if_neg (by simp only [entOf]; exact Hif), List.map_append, List.map_singleton]
  · (try simp only [decide_eq_false Hif, Bool.false_eq_true, ↓reduceIte]); wp_pures
    cleanup_bool_decide; (try wp_auto); cleanup_bool_decide
    have hnil : pls.drop (sint.nat j) = [] := List.drop_of_length_le (by word)
    have Hloop := Hj.2.2
    rw [hnil, List.map_nil] at Hloop
    iapply HΦ
    iframe
    ipureintro
    rw [← Hloop]; rfl

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial

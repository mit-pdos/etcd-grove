/- Lean-first (no Rocq counterpart). The proof of `cacheNote` (`Spec/.../dist/client/cacheNote.lean`): three loops over
the history whose type assertions hold (every output boxed), then `fmt.Sprintf` of four `int`s. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.cacheNote
public import Spec.fmt.Sprintf
public import Proof.fmt.SprintfPure

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode EtcdGrove.etcd_txnlin
open github_com.anishathalye.porcupine
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

set_option maxHeartbeats 1600000 in
theorem cacheNote.wp_proof (wp_Sprintf : fmt.Sprintf.spec (GF := GF) (hG := hG)) :
    cacheNote.spec (GF := GF) (hG := hG) := by
  intro osl hs dq w hio
  wp_start as Hops
  ihave %Hl := ownSlice_len $$ Hops
  wp_auto
  ihave HI : (∃ (j : Nat) (gv : Operation) (np ng nov nf : w64),
      "i" ∷ i_ptr ↦ W64 j ∗ "g" ∷ g_ptr ↦ gv ∗ "puts" ∷ puts_ptr ↦ np ∗ "gets" ∷ gets_ptr ↦ ng ∗
      "overlaps" ∷ overlaps_ptr ↦ nov ∗ "found" ∷ found_ptr ↦ nf ∗ "%Hj" ∷ ⌜j ≤ hs.length⌝ : IProp GF)
      $$ [i g puts gets overlaps found]
  · iexists 0, _, _, _, _, _
    iframe
    ipureintro; omega
  wp_for HI
  by_cases hj : j < hs.length
  · have hc : sint.Z (W64 (j : Int)) < sint.Z osl.len := by have := Hl.1; word
    simp only [decide_eq_true hc, ↓reduceIte]
    (try wp_auto)
    have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    rw [ite_eq_left_of_eq_true _ _ (eq_true (⟨h0, hc⟩ : 0 ≤ sint.Z (W64 (j : Int)) ∧
      sint.Z (W64 (j : Int)) < sint.Z osl.len))]
    obtain ⟨o, ho⟩ : ∃ o, hs[j]? = some o := ⟨_, List.getElem?_eq_getElem hj⟩
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    wp_apply (wp_load_slice_index osl (sint.Z (W64 (j : Int))) hs dq o h0) $$ [Hops] as Hops
    · iframe; ipureintro; rw [hsj]; exact ho
    (try wp_auto)
    obtain ⟨y, hy⟩ := hio o (List.mem_of_getElem? ho)
    have hw1 : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word
    wp_if_destruct
    · -- a writer's operation: skipped
      (try wp_auto)
      wp_for_post
      iframe
      iexists j + 1, _, _, _, _, _
      rw [hw1]
      iframe
      ipureintro; omega
    · (try wp_auto)
      rw [hy]
      (try wp_auto)
      cases hE : y.Err'
      · (try wp_auto)
        rw [hy]
        (try wp_auto)
        cases hF : y.Found'
        all_goals (try simp only [Bool.false_eq_true, ↓reduceIte])
        all_goals (try wp_auto)
        all_goals (
          ihave HJ : (∃ (k : Nat) (pv : Operation) (nov' : w64),
              "i" ∷ i_ptr ↦ W64 k ∗ "p" ∷ p_ptr ↦ pv ∗ "overlaps" ∷ overlaps_ptr ↦ nov' ∗
              "%Hk" ∷ ⌜k ≤ hs.length⌝ : IProp GF) $$ [i p overlaps]
          · iexists 0, _, _
            iframe
            ipureintro; omega
          wp_for HJ
          by_cases hk : k < hs.length
          · have hc' : sint.Z (W64 (k : Int)) < sint.Z osl.len := by have := Hl.1; word
            simp only [decide_eq_true hc', ↓reduceIte]
            (try wp_auto)
            have h0' : 0 ≤ sint.Z (W64 (k : Int)) := by word
            rw [ite_eq_left_of_eq_true _ _ (eq_true (⟨h0', hc'⟩ : 0 ≤ sint.Z (W64 (k : Int)) ∧
              sint.Z (W64 (k : Int)) < sint.Z osl.len))]
            obtain ⟨q, hq⟩ : ∃ q, hs[k]? = some q := ⟨_, List.getElem?_eq_getElem hk⟩
            have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
            wp_apply (wp_load_slice_index osl (sint.Z (W64 (k : Int))) hs dq q h0') $$ [Hops] as Hops
            · iframe; ipureintro; rw [hsk]; exact hq
            (try wp_auto)
            obtain ⟨y', hy'⟩ := hio q (List.mem_of_getElem? hq)
            have hk1 : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by word
            wp_if_destruct
            · (try wp_auto)
              rw [hy']
              (try wp_auto)
              cases hE' : y'.Err'
              all_goals (try simp only [Bool.not_false, Bool.not_true])
              all_goals (try wp_auto)
              all_goals (repeat' (first | wp_if_destruct | wp_auto))
              all_goals (
                wp_for_post
                iframe
                iexists k + 1, _, _
                rw [hk1]
                iframe
                ipureintro; omega)
            · (try wp_auto)
              wp_for_post
              iframe
              iexists k + 1, _, _
              rw [hk1]
              iframe
              ipureintro; omega
          · have hc' : ¬ sint.Z (W64 (k : Int)) < sint.Z osl.len := by have := Hl.1; word
            simp only [decide_eq_false hc', Bool.false_eq_true, ↓reduceIte]
            (try wp_auto)
            wp_for_post
            iframe
            iexists j + 1, _, _, _, _, _
            rw [hw1]
            iframe
            ipureintro; omega)
      · (try wp_auto)
        wp_for_post
        iframe
        iexists j + 1, _, _, _, _, _
        rw [hw1]
        iframe
        ipureintro; omega
  · have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z osl.len := by have := Hl.1; word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    (try wp_auto)
    ihave HK : (∃ (k : Nat) (pv : Operation) (np' : w64),
        "i" ∷ i_ptr ↦ W64 k ∗ "p" ∷ p_ptr ↦ pv ∗ "puts" ∷ puts_ptr ↦ np' ∗
        "%Hk" ∷ ⌜k ≤ hs.length⌝ : IProp GF) $$ [i p puts]
    · iexists 0, _, _
      iframe
      ipureintro; omega
    wp_for HK
    by_cases hk : k < hs.length
    · have hc' : sint.Z (W64 (k : Int)) < sint.Z osl.len := by have := Hl.1; word
      simp only [decide_eq_true hc', ↓reduceIte]
      (try wp_auto)
      have h0' : 0 ≤ sint.Z (W64 (k : Int)) := by word
      rw [ite_eq_left_of_eq_true _ _ (eq_true (⟨h0', hc'⟩ : 0 ≤ sint.Z (W64 (k : Int)) ∧
        sint.Z (W64 (k : Int)) < sint.Z osl.len))]
      obtain ⟨q, hq⟩ : ∃ q, hs[k]? = some q := ⟨_, List.getElem?_eq_getElem hk⟩
      have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
      wp_apply (wp_load_slice_index osl (sint.Z (W64 (k : Int))) hs dq q h0') $$ [Hops] as Hops
      · iframe; ipureintro; rw [hsk]; exact hq
      (try wp_auto)
      obtain ⟨y', hy'⟩ := hio q (List.mem_of_getElem? hq)
      have hk1 : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by word
      wp_if_destruct
      · (try wp_auto)
        rw [hy']
        (try wp_auto)
        cases hE' : y'.Err'
        all_goals (try simp only [Bool.not_false, Bool.not_true])
        all_goals (try wp_auto)
        all_goals (repeat' (first | wp_if_destruct | wp_auto))
        all_goals (
          wp_for_post
          iframe
          iexists k + 1, _, _
          rw [hk1]
          iframe
          ipureintro; omega)
      · (try wp_auto)
        wp_for_post
        iframe
        iexists k + 1, _, _
        rw [hk1]
        iframe
        ipureintro; omega
    · have hc' : ¬ sint.Z (W64 (k : Int)) < sint.Z osl.len := by have := Hl.1; word
      simp only [decide_eq_false hc', Bool.false_eq_true, ↓reduceIte]
      (try wp_auto)
      ihave #Pfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
      · iPkgInit
      wp_apply wp_slice_literal (V := GoInterface)
      try (isplitr; (ipureintro; rfl))
      iintro %al ⟨Hal, -⟩
      (try wp_auto)
      have hset : (([interface.mkOk go.int #np', GoInterface.nil, GoInterface.nil, GoInterface.nil].set
          (sint.nat (W64 (0 + 1))) (interface.mkOk go.int #ng)).set (sint.nat (W64 (0 + 1 + 1)))
            (interface.mkOk go.int #nov)).set (sint.nat (W64 (0 + 1 + 1 + 1))) (interface.mkOk go.int #nf) =
          [interface.mkOk go.int #np', interface.mkOk go.int #ng, interface.mkOk go.int #nov,
            interface.mkOk go.int #nf] := rfl
      rw [hset]
      generalize hal : slice.mk al _ _ = alS
      wp_apply (wp_Sprintf go!"puts %d, gets %d, overlapping %d, found %d"
          [.lit go!"puts ", .dir none _root_.Perennial.fmt.verb_d, .lit go!", gets ",
            .dir none _root_.Perennial.fmt.verb_d, .lit go!", overlapping ", .dir none _root_.Perennial.fmt.verb_d,
            .lit go!", found ", .dir none _root_.Perennial.fmt.verb_d]
          alS [interface.mkOk go.int #np', interface.mkOk go.int #ng, interface.mkOk go.int #nov,
            interface.mkOk go.int #nf]
          [.int (sint.Z np'), .int (sint.Z ng), .int (sint.Z nov), .int (sint.Z nf)] (DFrac.own 1)
          (by fmt_encode) (by fmt_fits) (by fmt_pure) (by fmt_noquote)) $$ [Hal] as %str -
      · iframe
      (try wp_auto)
      iapply HΦ
      iframe

end proof

end etcd_dist_client
end EtcdGrove
end Perennial

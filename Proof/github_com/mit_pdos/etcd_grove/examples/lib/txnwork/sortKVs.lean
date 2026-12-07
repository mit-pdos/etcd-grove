/-
Lean-first (no Rocq counterpart).

The proof of `sortKVs`, by induction on the length (its recursive calls are on the halves): the
halves copied, sorted, then merged; the merge loop's invariant is that the output so far followed by the
merge of what is left is the merge of the halves (`mergeL_drop`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.sortKVs
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.tgtCmp
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.StoreLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open Classical

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

theorem sortKVs.wp_proof (wp_tgtCmp : tgtCmp.spec (GF := GF) (hG := hG)) :
    sortKVs.spec (GF := GF) (hG := hG) := by
  intro sl kvs t o
  induction hn : kvs.length using Nat.strongRecOn generalizing sl kvs with
  | _ n IH =>
  wp_start as ⟨Hs, Hcap⟩
  ihave %Hl := ownSlice_len $$ Hs
  wp_auto
  wp_if_destruct
  · rw [sortKVsL_short kvs t o (by word)]
    iapply HΦ; iframe
  have Hlong : ¬ kvs.length ≤ 1 := by word
  ihave %Hwf := ownSlice_wf $$ Hs
  have Hm : sint.Z (BitVec.sdiv sl.len (W64 2)) = sint.Z sl.len / 2 := by word
  generalize BitVec.sdiv sl.len (W64 2) = mw at *
  have Hmn : sint.nat mw = kvs.length / 2 := by word
  have Hm0 : 0 ≤ sint.Z mw ∧ sint.Z mw ≤ sint.Z sl.len := by constructor <;> word
  have Hmlt : kvs.length / 2 < n := by omega
  have Hmlt2 : kvs.length - kvs.length / 2 < n := by omega
  icases (ownSlice_split_all mw sl (DFrac.own 1) kvs Hm0).1 $$ Hs with ⟨H1, H2⟩
  rw [Hmn] at *
  wp_apply wp_slice_literal (l := ([] : List KV))
  isplitr
  · ipureintro; rfl
  iintro %lsl ⟨Hl0, Hl0cap⟩
  wp_auto
  have Hb1 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z mw ∧ sint.Z mw ≤ sint.Z sl.cap := by
    refine ⟨?_, ?_, ?_⟩ <;> word
  simp only [Hb1, _root_.and_self, ↓reduceIte]
  wp_apply wp_slice_append $$ [$Hl0 $Hl0cap $H1] as %a0 ⟨Ha0, Ha0cap, H1⟩
  wp_apply IH (kvs.length / 2) Hmlt a0 ([] ++ kvs.take (kvs.length / 2)) (by simp; omega)
    $$ [$Ha0 $Ha0cap] as %a ⟨Ha, Hacap⟩
  wp_apply wp_slice_literal (l := ([] : List KV))
  isplitr
  · ipureintro; rfl
  iintro %lsl2 ⟨Hl2, Hl2cap⟩
  wp_auto
  have Hb2 : 0 ≤ sint.Z mw ∧ sint.Z mw ≤ sint.Z sl.len ∧ sint.Z sl.len ≤ sint.Z sl.cap := by
    refine ⟨?_, ?_, ?_⟩ <;> word
  simp only [Hb2, _root_.and_self, ↓reduceIte]
  wp_apply wp_slice_append $$ [$Hl2 $Hl2cap $H2] as %b0 ⟨Hb0, Hb0cap, H2⟩
  wp_apply IH (kvs.length - kvs.length / 2) Hmlt2 b0 ([] ++ kvs.drop (kvs.length / 2)) (by simp)
    $$ [$Hb0 $Hb0cap] as %b ⟨Hb, Hbcap⟩
  wp_apply wp_slice_make3 (V := KV) (W64 0) sl.len (by constructor <;> word)
    as %o0 ⟨Ho, Hocap, -⟩
  ihave Hocap := ownSliceCapZero_ownSliceCap $$ Hocap
  rw [List.replicate_zero]
  simp only [List.nil_append] at *
  generalize hA : sortKVsL (List.take (kvs.length / 2) kvs) t o = A at *
  generalize hB : sortKVsL (List.drop (kvs.length / 2) kvs) t o = B at *
  rw [sortKVsL_long kvs t o Hlong, hA, hB]
  ihave %HlA := ownSlice_len $$ Ha
  ihave %HlB := ownSlice_len $$ Hb
  ihave HI : (∃ (i j : w64) (o' : GoSlice) (L : List KV),
      "i" ∷ i_ptr ↦ i ∗ "j" ∷ j_ptr ↦ j ∗ "out" ∷ out_ptr ↦ o' ∗ "Ho" ∷ o' ↦* L ∗
      "Hocap" ∷ ownSliceCap KV o' (DFrac.own 1) ∗ "Ha" ∷ a ↦* A ∗ "Hb" ∷ b ↦* B ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z a.len ∧ 0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z b.len ∧
        L ++ mergeL t o (A.drop (sint.nat i)) (B.drop (sint.nat j)) = mergeL t o A B ∧
        L.length = sint.nat i + sint.nat j⌝ : IProp GF) $$ [i j out Ho Hocap Ha Hb]
  · iexists W64 0, W64 0, o0, []
    iframe
    ipureintro
    rw [show sint.nat (W64 0) = 0 from rfl, List.drop_zero, List.drop_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first | word | (simp; done) | skip
  wp_for HI
  wp_if_destruct
  · have HIA := Hif
    wp_if_destruct
    · have HJB := Hif
      have Hbi' : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z a.len := ⟨Hi.1, HIA⟩
      have Hbj' : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z b.len := ⟨Hi.2.2.1, HJB⟩
      list_elem A (sint.nat i) as x
      list_elem B (sint.nat j) as y
      have Hmd := mergeL_drop t o A B (sint.nat i) (sint.nat j) x y Hx_lookup Hy_lookup
      simp only [Hbj', _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index b (sint.Z j) B (DFrac.own 1) y Hi.2.2.1 $$ [Hb] as Hb
      · iframe; ipureintro; exact Hy_lookup
      simp only [Hbi', _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index a (sint.Z i) A (DFrac.own 1) x Hi.1 $$ [Ha] as Ha
      · iframe; ipureintro; exact Hx_lookup
      wp_apply wp_tgtCmp
      generalize HD : tgtCmpL y x t = D at Hmd
      wp_if_destruct
      · rw [if_pos rfl] at Hmd
        wp_if_destruct
        · have HLT : D.swap = .lt := by
            revert Hif; cases D <;> decide
          (try wp_auto)
          simp only [Hbj', _root_.and_self, ↓reduceIte]
          wp_apply wp_load_slice_index b (sint.Z j) B (DFrac.own 1) y Hi.2.2.1 $$ [Hb] as Hb
          · iframe; ipureintro; exact Hy_lookup
          wp_apply wp_slice_literal (l := [y])
          isplitr
          · ipureintro; rfl
          iintro %lsl3 ⟨Hl3, _⟩
          wp_apply wp_slice_append $$ [$Ho $Hocap $Hl3] as %o' ⟨Ho, Hocap, -⟩
          wp_for_post
          iframe
          iexists i, j + W64 1, o', L ++ [y]
          iframe
          ipureintro
          have h1 : sint.nat (j + W64 1) = sint.nat j + 1 := by word
          have h2 : 0 ≤ sint.Z (j + W64 1) ∧ sint.Z (j + W64 1) ≤ sint.Z b.len := by constructor <;> word
          refine ⟨Hi.1, Hi.2.1, h2.1, h2.2, ?_, ?_⟩
          · rw [h1, List.append_assoc, List.singleton_append, ← Hi.2.2.2.2.1, Hmd, if_pos HLT]
          · rw [List.length_append, Hi.2.2.2.2.2, h1]; simp; omega
        · have HLT : ¬ D.swap = .lt := by
            revert Hif; cases D <;> decide
          (try wp_auto)
          simp only [Hbi', _root_.and_self, ↓reduceIte]
          wp_apply wp_load_slice_index a (sint.Z i) A (DFrac.own 1) x Hi.1 $$ [Ha] as Ha
          · iframe; ipureintro; exact Hx_lookup
          wp_apply wp_slice_literal (l := [x])
          isplitr
          · ipureintro; rfl
          iintro %lsl3 ⟨Hl3, _⟩
          wp_apply wp_slice_append $$ [$Ho $Hocap $Hl3] as %o' ⟨Ho, Hocap, -⟩
          wp_for_post
          iframe
          iexists i + W64 1, j, o', L ++ [x]
          iframe
          ipureintro
          have h1 : sint.nat (i + W64 1) = sint.nat i + 1 := by word
          have h2 : 0 ≤ sint.Z (i + W64 1) ∧ sint.Z (i + W64 1) ≤ sint.Z a.len := by constructor <;> word
          refine ⟨h2.1, h2.2, Hi.2.2.1, Hi.2.2.2.1, ?_, ?_⟩
          · rw [h1, List.append_assoc, List.singleton_append, ← Hi.2.2.2.2.1, Hmd, if_neg HLT]
          · rw [List.length_append, Hi.2.2.2.2.2, h1]; simp; omega
      · rw [if_neg Hif] at Hmd
        wp_if_destruct
        · have HLT : D = .lt := by
            revert Hif; cases D <;> decide
          (try wp_auto)
          simp only [Hbj', _root_.and_self, ↓reduceIte]
          wp_apply wp_load_slice_index b (sint.Z j) B (DFrac.own 1) y Hi.2.2.1 $$ [Hb] as Hb
          · iframe; ipureintro; exact Hy_lookup
          wp_apply wp_slice_literal (l := [y])
          isplitr
          · ipureintro; rfl
          iintro %lsl3 ⟨Hl3, _⟩
          wp_apply wp_slice_append $$ [$Ho $Hocap $Hl3] as %o' ⟨Ho, Hocap, -⟩
          wp_for_post
          iframe
          iexists i, j + W64 1, o', L ++ [y]
          iframe
          ipureintro
          have h1 : sint.nat (j + W64 1) = sint.nat j + 1 := by word
          have h2 : 0 ≤ sint.Z (j + W64 1) ∧ sint.Z (j + W64 1) ≤ sint.Z b.len := by constructor <;> word
          refine ⟨Hi.1, Hi.2.1, h2.1, h2.2, ?_, ?_⟩
          · rw [h1, List.append_assoc, List.singleton_append, ← Hi.2.2.2.2.1, Hmd, if_pos HLT]
          · rw [List.length_append, Hi.2.2.2.2.2, h1]; simp; omega
        · have HLT : ¬ D = .lt := by
            revert Hif; cases D <;> decide
          (try wp_auto)
          simp only [Hbi', _root_.and_self, ↓reduceIte]
          wp_apply wp_load_slice_index a (sint.Z i) A (DFrac.own 1) x Hi.1 $$ [Ha] as Ha
          · iframe; ipureintro; exact Hx_lookup
          wp_apply wp_slice_literal (l := [x])
          isplitr
          · ipureintro; rfl
          iintro %lsl3 ⟨Hl3, _⟩
          wp_apply wp_slice_append $$ [$Ho $Hocap $Hl3] as %o' ⟨Ho, Hocap, -⟩
          wp_for_post
          iframe
          iexists i + W64 1, j, o', L ++ [x]
          iframe
          ipureintro
          have h1 : sint.nat (i + W64 1) = sint.nat i + 1 := by word
          have h2 : 0 ≤ sint.Z (i + W64 1) ∧ sint.Z (i + W64 1) ≤ sint.Z a.len := by constructor <;> word
          refine ⟨h2.1, h2.2, Hi.2.2.1, Hi.2.2.2.1, ?_, ?_⟩
          · rw [h1, List.append_assoc, List.singleton_append, ← Hi.2.2.2.2.1, Hmd, if_neg HLT]
          · rw [List.length_append, Hi.2.2.2.2.2, h1]; simp; omega
    · have hfin : L ++ A.drop (sint.nat i) ++ B.drop (sint.nat j) = mergeL t o A B := by
        have : B.drop (sint.nat j) = [] := List.drop_of_length_le (by word)
        rw [← Hi.2.2.2.2.1, this, mergeL_nil_right]; simp
      have Hia : 0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z a.len := ⟨Hi.1, Hi.2.1⟩
      have Hjb : 0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z b.len := ⟨Hi.2.2.1, Hi.2.2.2.1⟩
      ihave %Hwfa := ownSlice_wf $$ Ha
      ihave %Hwfb := ownSlice_wf $$ Hb
      icases (ownSlice_split_all i a (DFrac.own 1) A Hia).1 $$ Ha with ⟨Ha1, Ha2⟩
      have Hba : 0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z a.len ∧ sint.Z a.len ≤ sint.Z a.cap := by
        refine ⟨Hia.1, Hia.2, ?_⟩; word
      (try wp_auto)
      simp only [Hba, _root_.and_self, ↓reduceIte]
      wp_apply wp_slice_append $$ [$Ho $Hocap $Ha2] as %o3 ⟨Ho, Hocap, -⟩
      icases (ownSlice_split_all j b (DFrac.own 1) B Hjb).1 $$ Hb with ⟨Hb1, Hb2⟩
      have Hbb : 0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z b.len ∧ sint.Z b.len ≤ sint.Z b.cap := by
        refine ⟨Hjb.1, Hjb.2, ?_⟩; word
      (try wp_auto)
      simp only [Hbb, _root_.and_self, ↓reduceIte]
      wp_apply wp_slice_append $$ [$Ho $Hocap $Hb2] as %o4 ⟨Ho, Hocap, -⟩
      iapply HΦ
      rw [← hfin, List.append_assoc]
      iframe
  · have hfin : L ++ A.drop (sint.nat i) ++ B.drop (sint.nat j) = mergeL t o A B := by
      have : A.drop (sint.nat i) = [] := List.drop_of_length_le (by word)
      rw [← Hi.2.2.2.2.1, this, mergeL_nil_left]; simp
    have Hia : 0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z a.len := ⟨Hi.1, Hi.2.1⟩
    have Hjb : 0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z b.len := ⟨Hi.2.2.1, Hi.2.2.2.1⟩
    ihave %Hwfa := ownSlice_wf $$ Ha
    ihave %Hwfb := ownSlice_wf $$ Hb
    icases (ownSlice_split_all i a (DFrac.own 1) A Hia).1 $$ Ha with ⟨Ha1, Ha2⟩
    have Hba : 0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z a.len ∧ sint.Z a.len ≤ sint.Z a.cap := by
      refine ⟨Hia.1, Hia.2, ?_⟩; word
    (try wp_auto)
    simp only [Hba, _root_.and_self, ↓reduceIte]
    wp_apply wp_slice_append $$ [$Ho $Hocap $Ha2] as %o3 ⟨Ho, Hocap, -⟩
    icases (ownSlice_split_all j b (DFrac.own 1) B Hjb).1 $$ Hb with ⟨Hb1, Hb2⟩
    have Hbb : 0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z b.len ∧ sint.Z b.len ≤ sint.Z b.cap := by
      refine ⟨Hjb.1, Hjb.2, ?_⟩; word
    (try wp_auto)
    simp only [Hbb, _root_.and_self, ↓reduceIte]
    wp_apply wp_slice_append $$ [$Ho $Hocap $Hb2] as %o4 ⟨Ho, Hocap, -⟩
    iapply HΦ
    rw [← hfin, List.append_assoc]
    iframe

end proof

end etcd_txnlin
end EtcdGrove
end Perennial

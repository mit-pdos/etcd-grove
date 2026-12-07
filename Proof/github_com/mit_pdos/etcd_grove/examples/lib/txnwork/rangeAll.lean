/-
Lean-first (no Rocq counterpart).

The proof of `rangeAll`: the range's entries (the loop's invariant: those before the index), sorted
(`sortKVs`) unless the order is the store's, their values cleared if keys-only (a second loop).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.rangeAll
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.inRange
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.effOrder
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.sortKVs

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

/-- A key-value without its value (keys-only). -/
def clr (kv : KV) : KV := ⟨kv.Key', { kv.R' with Val' := [] }⟩

theorem clr_set (S : List KV) (j : Nat) (x : KV) (hx : S[j]? = some x) :
    ((S.take j).map clr ++ S.drop j).set j (clr x) = (S.take (j + 1)).map clr ++ S.drop (j + 1) := by
  obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  have hl : ((S.take j).map clr).length = j := by simp; omega
  rw [List.drop_eq_getElem_cons h, List.set_append_right _ _ (by omega), hl, Nat.sub_self,
    List.set_cons_zero, List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some,
    List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append, List.map_take]

theorem rangeAll.wp_proof (wp_inRange : inRange.spec (GF := GF) (hG := hG))
    (wp_effOrder : effOrder.spec (GF := GF) (hG := hG)) (wp_sortKVs : sortKVs.spec (GF := GF) (hG := hG)) :
    rangeAll.spec (GF := GF) (hG := hG) := by
  intro sl es dq key e o
  wp_start as Hs
  ihave %Hl := ownSlice_len $$ Hs
  wp_auto
  wp_apply wp_slice_literal (l := ([] : List KV))
  isplitr
  · ipureintro; rfl
  iintro %lsl ⟨Ho, Hocap⟩
  wp_auto
  irename : (end_ptr ↦ e : IProp GF) => Hend
  ihave HI : (∃ (i : w64) (e0 : entry) (o' : GoSlice),
      "i" ∷ i_ptr ↦ i ∗ "e" ∷ e_ptr ↦ e0 ∗ "out" ∷ out_ptr ↦ o' ∗
      "Hs" ∷ sl ↦*{dq} es ∗
      "Ho" ∷ o' ↦* ((es.take (sint.nat i)).filter (fun x => inRangeL x.key' key e)).map
        (fun x => (⟨x.key', x.r'⟩ : KV)) ∗
      "Hocap" ∷ ownSliceCap KV o' (DFrac.own 1) ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z sl.len⌝ : IProp GF) $$ [i e out Hs Ho Hocap]
  · iexists W64 0, _, _
    rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.filter_nil, List.map_nil]
    iframe
    ipureintro
    constructor <;> word
  wp_for HI
  wp_if_destruct
  · have Hb' : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z sl.len := ⟨Hi.1, Hif⟩
    simp only [Hb', _root_.and_self, ↓reduceIte]
    list_elem es (sint.nat i) as x
    wp_apply wp_load_slice_index sl (sint.Z i) es dq x Hi.1 $$ [Hs] as Hs
    · iframe; ipureintro; exact Hx_lookup
    wp_apply wp_inRange
    have h1 : sint.nat (i + W64 1) = sint.nat i + 1 := by word
    have h2 : 0 ≤ sint.Z (i + W64 1) ∧ sint.Z (i + W64 1) ≤ sint.Z sl.len := by
      constructor <;> word
    cases Hr : inRangeL x.key' key e
    · (try wp_auto)
      wp_for_post
      iframe
      iexists i + W64 1, _, o'
      rw [h1, List.take_add_one, Hx_lookup]
      simp only [Option.toList_some, List.filter_append, List.filter_cons, Hr, Bool.false_eq_true,
        ↓reduceIte, List.filter_nil, List.append_nil]
      iframe
      ipureintro; exact h2
    · (try wp_auto)
      wp_apply wp_slice_literal (l := [(⟨x.key', x.r'⟩ : KV)])
      isplitr
      · ipureintro; rfl
      iintro %lsl2 ⟨Hl1, _⟩
      wp_apply wp_slice_append $$ [$Ho $Hocap $Hl1] as %o2 ⟨Ho, Hocap, -⟩
      wp_for_post
      iframe
      iexists i + W64 1, _, o2
      rw [h1, List.take_add_one, Hx_lookup]
      simp only [Option.toList_some, List.filter_append, List.filter_cons, Hr, ↓reduceIte,
        List.filter_nil, List.map_append, List.map_cons, List.map_nil]
      iframe
      ipureintro; exact h2
  · have hle : es.length ≤ sint.nat i := by word
    have : es.take (sint.nat i) = es := List.take_of_length_le hle
    rw [this]
    generalize hK : List.map (fun x => ({ Key' := x.key', R' := x.r' } : KV))
      (List.filter (fun x => inRangeL x.key' key e) es) = K
    have hR : rangeAllL es key e o =
        (let S := if effOrderL o ≠ W64 0 then sortKVsL K o.Target' (effOrderL o) else K
         let S := if o.KeysOnly' then S.map clr else S
         (S, W64 S.length)) := by
      rw [← hK]; rfl
    rw [hR]
    wp_apply wp_effOrder
    obtain ⟨S, hS⟩ : ∃ S, S = (if effOrderL o ≠ W64 0 then sortKVsL K o.Target' (effOrderL o) else K) :=
      ⟨_, rfl⟩
    simp only [← hS]
    wp_if_destruct
    · rw [if_neg (fun h => h Hif)] at hS
      subst hS
      ihave %HlS := ownSlice_len $$ Ho
      cases hko : o.KeysOnly'
      · wp_auto
        simp only [Bool.false_eq_true, ↓reduceIte]
        iapply HΦ
        iframe
        ipureintro
        word
      · wp_auto
        rename_i iu_ptr
        irename : (iu_ptr ↦ zero_val w64 : IProp GF) => Hiu
        irename : (i_ptr ↦ W64 0 : IProp GF) => Hcnt
        ihave HI2 : (∃ (j k : w64),
            "Hcnt" ∷ i_ptr ↦ j ∗ "Hiu" ∷ iu_ptr ↦ k ∗
            "Ho" ∷ o' ↦* ((S.take (sint.nat j)).map clr ++ S.drop (sint.nat j)) ∗
            "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z o'.len⌝ : IProp GF) $$ [Hcnt Hiu Ho]
        · iexists W64 0, _
          rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.drop_zero, List.map_nil, List.nil_append]
          iframe
          ipureintro; constructor <;> word
        wp_for HI2
        wp_if_destruct
        · have Hb' : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z o'.len := ⟨Hj.1, Hif⟩
          have Hjl : sint.nat j < S.length := by word
          list_elem S (sint.nat j) as x
          have Hx' : ((S.take (sint.nat j)).map clr ++ S.drop (sint.nat j))[sint.nat j]? = some x := by
            have hl : ((S.take (sint.nat j)).map clr).length = sint.nat j := by simp; omega
            rw [List.getElem?_append_right (by omega), hl, Nat.sub_self, List.getElem?_drop, Nat.add_zero,
              Hx_lookup]
          simp only [Hb', _root_.and_self, ↓reduceIte]
          wp_apply wp_load_slice_index o' (sint.Z j) _ (DFrac.own 1) x Hj.1 $$ [Ho] as Ho
          · iframe; ipureintro; exact Hx'
          icases ownSlice_elem_acc (sint.Z j) x o' (DFrac.own 1) _ Hj.1 Hx' $$ Ho with ⟨Hx, Hxc⟩
          (try wp_auto)
          simp only [Hb', _root_.and_self, ↓reduceIte]
          wp_auto
          ihave Ho := Hxc $$ Hx
          wp_for_post
          iframe
          iexists j + W64 1, _
          have h1 : sint.nat (j + W64 1) = sint.nat j + 1 := by word
          have h2 : 0 ≤ sint.Z (j + W64 1) ∧ sint.Z (j + W64 1) ≤ sint.Z o'.len := by constructor <;> word
          rw [h1, ← clr_set S (sint.nat j) x Hx_lookup]
          iframe
          ipureintro; exact h2
        · have hle : S.length ≤ sint.nat j := by word
          rw [List.take_of_length_le hle, List.drop_of_length_le hle, List.append_nil]
          (try wp_auto)
          ihave %HlS2 := ownSlice_len $$ Ho
          iapply HΦ
          iframe
          ipureintro
          simp only [List.length_map] at HlS2 ⊢
          word
    · rw [if_pos Hif] at hS
      wp_apply wp_sortKVs o' K o.Target' (effOrderL o) $$ [$Ho $Hocap] as %oS ⟨Ho, Hocap⟩
      rw [← hS]
      ihave %HlS := ownSlice_len $$ Ho
      cases hko : o.KeysOnly'
      · wp_auto
        simp only [Bool.false_eq_true, ↓reduceIte]
        iapply HΦ
        iframe
        ipureintro
        word
      · wp_auto
        rename_i iu_ptr
        irename : (iu_ptr ↦ zero_val w64 : IProp GF) => Hiu
        irename : (i_ptr ↦ W64 0 : IProp GF) => Hcnt
        ihave HI2 : (∃ (j k : w64),
            "Hcnt" ∷ i_ptr ↦ j ∗ "Hiu" ∷ iu_ptr ↦ k ∗
            "Ho" ∷ oS ↦* ((S.take (sint.nat j)).map clr ++ S.drop (sint.nat j)) ∗
            "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z oS.len⌝ : IProp GF) $$ [Hcnt Hiu Ho]
        · iexists W64 0, _
          rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.drop_zero, List.map_nil, List.nil_append]
          iframe
          ipureintro; constructor <;> word
        wp_for HI2
        wp_if_destruct
        · have Hb' : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z oS.len := ⟨Hj.1, Hif⟩
          have Hjl : sint.nat j < S.length := by word
          list_elem S (sint.nat j) as x
          have Hx' : ((S.take (sint.nat j)).map clr ++ S.drop (sint.nat j))[sint.nat j]? = some x := by
            have hl : ((S.take (sint.nat j)).map clr).length = sint.nat j := by simp; omega
            rw [List.getElem?_append_right (by omega), hl, Nat.sub_self, List.getElem?_drop, Nat.add_zero,
              Hx_lookup]
          simp only [Hb', _root_.and_self, ↓reduceIte]
          wp_apply wp_load_slice_index oS (sint.Z j) _ (DFrac.own 1) x Hj.1 $$ [Ho] as Ho
          · iframe; ipureintro; exact Hx'
          icases ownSlice_elem_acc (sint.Z j) x oS (DFrac.own 1) _ Hj.1 Hx' $$ Ho with ⟨Hx, Hxc⟩
          (try wp_auto)
          simp only [Hb', _root_.and_self, ↓reduceIte]
          wp_auto
          ihave Ho := Hxc $$ Hx
          wp_for_post
          iframe
          iexists j + W64 1, _
          have h1 : sint.nat (j + W64 1) = sint.nat j + 1 := by word
          have h2 : 0 ≤ sint.Z (j + W64 1) ∧ sint.Z (j + W64 1) ≤ sint.Z oS.len := by constructor <;> word
          rw [h1, ← clr_set S (sint.nat j) x Hx_lookup]
          iframe
          ipureintro; exact h2
        · have hle : S.length ≤ sint.nat j := by word
          rw [List.take_of_length_le hle, List.drop_of_length_le hle, List.append_nil]
          (try wp_auto)
          ihave %HlS2 := ownSlice_len $$ Ho
          iapply HΦ
          iframe
          ipureintro
          simp only [List.length_map] at HlS2 ⊢
          word

end proof

end etcd_txnlin
end EtcdGrove
end Perennial

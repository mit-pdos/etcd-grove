/-
Lean-first (no Rocq counterpart).

The proof of `txHasRange`: by induction on the transaction's measure (`txMeasure`), the loops over its branches.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.txHasRange
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.nodeTx
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.TxLemmas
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

theorem txHasRange.wp_proof (wp_nodeTx : nodeTx.spec (GF := GF) (hG := hG)) :
    txHasRange.spec (GF := GF) (hG := hG) := by
  intro x m t tm f fm
  induction hn : txMeasure m tm using Nat.strongRecOn generalizing t tm with
  | _ n IH =>
  wp_start as ⟨#Hin, #Ht, #Hf⟩
  iunfold txOwn at Ht
  icases Ht with ⟨#Hcm, #Hth, #He, %Hidx⟩
  wp_auto
  wp_apply wp_slice_literal (V := GoSlice) [t.then', t.els']
  isplitr
  · ipureintro; rfl
  iintro %ls ⟨Hls, -⟩
  irename : (in_ptr ↦ x : IProp GF) => Hx
  have h2 : (max (max (2 : Int) 0) 0) = 2 := by decide
  simp only [go.arrayLiteralSize, List.foldl, Int.reduceAdd, h2]
  wp_auto
  obtain ⟨g, hg⟩ : ∃ g : TOp → Bool, g = fun op =>
      Bool.or (decide (op.Kind' = W64 0) && fm op.Opt')
        (decide (op.Kind' = W64 3) && txHasRangeL m (nodeTxL m tm.idx (sint.Z op.Sub')) fm) := ⟨_, rfl⟩
  have Hres : txHasRangeL m tm fm = (tm.thn ++ tm.els).any g := by rw [hg]; exact txHasRangeL_unfold m tm fm
  ihave HI : (∃ (k : w64) (o0 : GoSlice),
      "i" ∷ i_ptr ↦ k ∗ "ops" ∷ ops_ptr ↦ o0 ∗
      "Hls" ∷ slice.mk ls (W64 2) (W64 2) ↦* [t.then', t.els'] ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ 2 ∧
        (([tm.thn, tm.els].take (sint.nat k)).flatten.any g) = false⌝ : IProp GF) $$ [i ops Hls]
  · iexists W64 0, _
    iframe
    ipureintro
    have h0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ 2 := by constructor <;> word
    exact ⟨h0.1, h0.2, rfl⟩
  wp_for HI
  wp_if_destruct
  · have hk2 : sint.Z k < 2 := by word
    ihave Hsl : (∃ (s : GoSlice) (l : List TOp), ⌜[t.then', t.els'][sint.nat k]? = some s ∧
        [tm.thn, tm.els][sint.nat k]? = some l⌝ ∗ s ↦*□ l : IProp GF) $$ []
    · have hk : sint.nat k = 0 ∨ sint.nat k = 1 := by word
      rcases hk with hk | hk
      · iexists t.then', tm.thn
        rw [hk]
        isplit
        · ipureintro; exact ⟨rfl, rfl⟩
        · iexact Hth
      · iexists t.els', tm.els
        rw [hk]
        isplit
        · ipureintro; exact ⟨rfl, rfl⟩
        · iexact He
    icases Hsl with ⟨%s, %l, %Hsl2, #Hsl⟩
    obtain ⟨Hs, Hl⟩ := Hsl2
    have Hb' : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z (W64 2) := ⟨Hk.1, by word⟩
    simp only [Hb', _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index _ (sint.Z k) [t.then', t.els'] _ s Hk.1 $$ [Hls] as Hls
    · iframe; ipureintro; exact Hs
    rename_i ki
    irename : (ki ↦ k : IProp GF) => Hki
    ihave %Hsll := ownSlice_len $$ Hsl
    ihave HJ : (∃ (j : w64) (op0 : TOp),
        "i" ∷ i_ptr ↦ j ∗ "op" ∷ op_ptr ↦ op0 ∗
        "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z s.len ∧
          (([tm.thn, tm.els].take (sint.nat k)).flatten ++ l.take (sint.nat j)).any g = false⌝ : IProp GF)
        $$ [i op]
    · iexists W64 0, _
      iframe
      ipureintro
      have h0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z s.len := by constructor <;> word
      refine ⟨h0.1, h0.2, ?_⟩
      rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.append_nil]; exact Hk.2.2
    wp_for HJ
    wp_if_destruct
    · have Hbj : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z s.len := ⟨Hj.1, Hif⟩
      simp only [Hbj, _root_.and_self, ↓reduceIte]
      list_elem l (sint.nat j) as op
      wp_apply wp_load_slice_index s (sint.Z j) l DFrac.discard op Hj.1 $$ [Hsl] as -
      · isplit
        · iexact Hsl
        · ipureintro; exact Hop_lookup
      have hmem : op ∈ tm.thn ++ tm.els := by
        have hl : l ∈ [tm.thn, tm.els] := List.mem_of_getElem? Hl
        have ho : op ∈ l := List.mem_of_getElem? Hop_lookup
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> simp [ho]
      have htrue : g op = true → txHasRangeL m tm fm = true := by
        intro h; rw [Hres, List.any_eq_true]; exact ⟨op, hmem, h⟩
      have h1 : sint.nat (j + W64 1) = sint.nat j + 1 := by word
      have h2 : 0 ≤ sint.Z (j + W64 1) ∧ sint.Z (j + W64 1) ≤ sint.Z s.len := by constructor <;> word
      have hcont : g op = false → ((List.take (sint.nat k) [tm.thn, tm.els]).flatten ++
          List.take (sint.nat (j + W64 1)) l).any g = false := by
        intro h
        have := Hj.2.2
        rw [h1, List.take_add_one, Hop_lookup, Option.toList_some, ← List.append_assoc,
          List.any_append, this]
        simp [h]
      wp_if_destruct
      · have Hk0 := Hif
        clear Hif
        wp_apply Hf
        cases Hfo : fm op.Opt'
        · wp_auto
          wp_if_destruct
          · wp_apply wp_nodeTx x m t.idx' op.Sub' as %t' #Ht'
            · isplit
              · iexact Hin
              · ipureintro; rw [Hidx.1]; exact Hidx.2
            have hlt : txMeasure m (nodeTxL m (sint.Z t.idx') (sint.Z op.Sub')) < n := by
              rw [Hidx.1, ← hn]; exact txMeasure_lt m tm _ (ne_of_mem_app hmem)
            wp_apply IH _ hlt t' _ rfl $$ [Ht']
            · isplit
              · iexact Hin
              · isplit
                · iexact Ht'
                · iexact Hf
            rw [Hidx.1]
            cases Hr : txHasRangeL m (nodeTxL m tm.idx (sint.Z op.Sub')) fm
            · wp_auto
              wp_for_post
              iframe
              iexists j + W64 1, op
              iframe
              ipureintro; exact ⟨h2.1, h2.2, hcont (by rw [hg]; simp [Hk0, Hfo, Hr])⟩
            · wp_auto
              wp_for_post
              wp_for_post
              rw [htrue (by rw [hg]; simp [Hif, Hr])]
              iapply HΦ; ipureintro; trivial
          · wp_for_post
            iframe
            iexists j + W64 1, op
            iframe
            ipureintro; exact ⟨h2.1, h2.2, hcont (by rw [hg]; simp [Hk0, Hfo, Hif])⟩
        · wp_auto
          wp_for_post
          wp_for_post
          rw [htrue (by rw [hg]; simp [Hk0, Hfo])]
          iapply HΦ; ipureintro; trivial
      · have Hk0 := Hif
        clear Hif
        wp_if_destruct
        · wp_apply wp_nodeTx x m t.idx' op.Sub' as %t' #Ht'
          · isplit
            · iexact Hin
            · ipureintro; rw [Hidx.1]; exact Hidx.2
          have hlt : txMeasure m (nodeTxL m (sint.Z t.idx') (sint.Z op.Sub')) < n := by
            rw [Hidx.1, ← hn]; exact txMeasure_lt m tm _ (ne_of_mem_app hmem)
          wp_apply IH _ hlt t' _ rfl $$ [Ht']
          · isplit
            · iexact Hin
            · isplit
              · iexact Ht'
              · iexact Hf
          rw [Hidx.1]
          cases Hr : txHasRangeL m (nodeTxL m tm.idx (sint.Z op.Sub')) fm
          · wp_auto
            wp_for_post
            iframe
            iexists j + W64 1, op
            iframe
            ipureintro; exact ⟨h2.1, h2.2, hcont (by rw [hg]; simp only [decide_eq_false Hk0, Hr, Bool.false_and, Bool.and_false, Bool.false_or])⟩
          · wp_auto
            wp_for_post
            wp_for_post
            rw [htrue (by rw [hg]; simp [Hif, Hr])]
            iapply HΦ; ipureintro; trivial
        · wp_for_post
          iframe
          iexists j + W64 1, op
          iframe
          ipureintro; exact ⟨h2.1, h2.2, hcont (by rw [hg]; simp only [decide_eq_false Hk0, decide_eq_false Hif, Bool.false_and, Bool.false_or])⟩
    · have hle : l.length ≤ sint.nat j := by word
      rw [List.take_of_length_le hle] at Hj
      wp_for_post
      iframe
      iexists k + W64 1, s
      iframe
      ipureintro
      have hk1 : sint.nat (k + W64 1) = sint.nat k + 1 := by word
      have hk2' : 0 ≤ sint.Z (k + W64 1) ∧ sint.Z (k + W64 1) ≤ 2 := by constructor <;> word
      refine ⟨hk2'.1, hk2'.2, ?_⟩
      rw [hk1, List.take_add_one, Hl, Option.toList_some, List.flatten_append, List.flatten_singleton]
      exact Hj.2.2
  · have hk : sint.nat k = 2 := by word
    rw [hk] at Hk
    have hf : txHasRangeL m tm fm = false := by
      rw [Hres]
      have := Hk.2.2
      simpa using this
    rw [hf]
    iapply HΦ; ipureintro; trivial

end proof

end etcd_txnlin
end EtcdGrove
end Perennial

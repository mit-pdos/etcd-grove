/-
Lean-first (no Rocq counterpart).

The proof of `ignOk`: by induction on the transaction's measure (`txMeasure`), the loop over the branch its
comparisons choose.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.ignOk
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.nodeTx
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.holdsAll
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.lookup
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

set_option hygiene false in
/-- The second `if` of `ignOk`'s loop body (the nested transaction), once the first holds (`ha`). -/
local macro "ignOk_second" : tactic => `(tactic| (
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
          · iexact Hs
          · isplit
            · ipureintro; exact Hsort
            · iexact Ht'
      rw [Hidx.1]
      cases Hr : ignOkL m es (nodeTxL m tm.idx (sint.Z op.Sub'))
      · wp_auto
        wp_for_post
        rw [hfalse (by rw [hh]; dsimp only; rw [Hr]; simp [Hif])]
        iapply HΦ; ipureintro; trivial
      · wp_auto
        wp_for_post
        iframe
        iexists j + W64 1, op
        iframe
        ipureintro; exact ⟨h2.1, h2.2, hcont (by rw [hh]; dsimp only; rw [ha, Hr]; simp)⟩
    · wp_for_post
      iframe
      iexists j + W64 1, op
      iframe
      ipureintro
      exact ⟨h2.1, h2.2, hcont (by rw [hh]; dsimp only; rw [ha]; simp only [decide_eq_false Hif, Bool.not_false,
        Bool.true_or, Bool.true_and])⟩
  ))

set_option hygiene false in
/-- `ignOk` after `ops` is chosen (`osl`, holding `ol`): the loop. -/
local macro "ignOk_tail" : tactic => `(tactic| (
    irename : (in_ptr ↦ x : IProp GF) => Hx
    ihave %Hll := ownSlice_len $$ Hol
    ihave HJ : (∃ (j : w64) (op0 : TOp),
        "i" ∷ i_ptr ↦ j ∗ "op" ∷ op_ptr ↦ op0 ∗
        "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z osl.len ∧ (ol.take (sint.nat j)).all h = true⌝ : IProp GF)
        $$ [i op]
    · iexists W64 0, _
      iframe
      ipureintro
      have h0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z osl.len := by constructor <;> word
      exact ⟨h0.1, h0.2, rfl⟩
    wp_for HJ
    wp_if_destruct
    · have Hbj : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z osl.len := ⟨Hj.1, Hif⟩
      clear Hif
      simp only [Hbj, _root_.and_self, ↓reduceIte]
      list_elem ol (sint.nat j) as op
      wp_apply wp_load_slice_index osl (sint.Z j) ol DFrac.discard op Hj.1 $$ [Hol] as -
      · isplit
        · iexact Hol
        · ipureintro; exact Hop_lookup
      have hmem : op ∈ tm.thn ++ tm.els := by
        have ho : op ∈ ol := List.mem_of_getElem? Hop_lookup
        rw [hol] at ho; split at ho <;> simp [ho]
      have hfalse : h op = false → ignOkL m es tm = false := by
        intro hf; rw [Hres, List.all_eq_false]; exact ⟨op, List.mem_of_getElem? Hop_lookup, by simp [hf]⟩
      have h1 : sint.nat (j + W64 1) = sint.nat j + 1 := by word
      have h2 : 0 ≤ sint.Z (j + W64 1) ∧ sint.Z (j + W64 1) ≤ sint.Z osl.len := by constructor <;> word
      have hcont : h op = true → (ol.take (sint.nat (j + W64 1))).all h = true := by
        intro ht
        have := Hj.2.2
        rw [h1, List.take_add_one, Hop_lookup, Option.toList_some, List.all_append, this]
        simp [ht]
      wp_if_destruct
      · have Hk1 := Hif
        clear Hif
        wp_if_destruct
        · have ha : Bool.or (!(decide (op.Kind' = W64 1) && decide (op.Ign' ≠ W64 0))) (lookupL es op.Key').2 =
              true := by simp [Hif]
          clear Hif
          ignOk_second
        · have Hig := Hif
          clear Hif
          wp_apply wp_lookup sl es DFrac.discard op.Key' $$ [] as %v %ok ⟨-, %Hlk⟩
          · isplit
            · iexact Hs
            · ipureintro; exact Hsort
          cases ok
          · wp_auto
            wp_for_post
            rw [hfalse (by rw [hh]; dsimp only; rw [← Hlk]; simp [Hk1]; exact Hig)]
            iapply HΦ; ipureintro; trivial
          · have ha : Bool.or (!(decide (op.Kind' = W64 1) && decide (op.Ign' ≠ W64 0))) (lookupL es op.Key').2 =
                true := by rw [← Hlk]; simp
            wp_auto
            ignOk_second
      · have ha : Bool.or (!(decide (op.Kind' = W64 1) && decide (op.Ign' ≠ W64 0))) (lookupL es op.Key').2 =
            true := by simp only [decide_eq_false Hif, Bool.false_and, Bool.not_false, Bool.true_or]
        clear Hif
        ignOk_second
    · have hle : ol.length ≤ sint.nat j := by word
      rw [List.take_of_length_le hle] at Hj
      rw [Hres, Hj.2.2]
      iapply HΦ; ipureintro; trivial
  ))

theorem ignOk.wp_proof (wp_nodeTx : nodeTx.spec (GF := GF) (hG := hG))
    (wp_holdsAll : holdsAll.spec (GF := GF) (hG := hG)) (wp_lookup : lookup.spec (GF := GF) (hG := hG)) :
    ignOk.spec (GF := GF) (hG := hG) := by
  intro x m sl es t tm
  induction hn : txMeasure m tm using Nat.strongRecOn generalizing t tm with
  | _ n IH =>
  wp_start as ⟨#Hin, #Hs, %Hsort, #Ht⟩
  iunfold txOwn at Ht
  icases Ht with ⟨#Hcm, #Hth, #He, %Hidx⟩
  wp_auto
  wp_apply wp_holdsAll sl es DFrac.discard t.cmps' tm.cmps DFrac.discard $$ [] as -
  · isplit
    · iexact Hs
    · isplit
      · ipureintro; exact Hsort
      · iexact Hcm
  obtain ⟨osl, hosl⟩ : ∃ osl, osl = (if holdsAllL es tm.cmps then t.then' else t.els') := ⟨_, rfl⟩
  obtain ⟨ol, hol⟩ : ∃ ol, ol = (if holdsAllL es tm.cmps then tm.thn else tm.els) := ⟨_, rfl⟩
  ihave #Hol : osl ↦*□ ol $$ []
  · rw [hosl, hol]; cases holdsAllL es tm.cmps
    · simp only [Bool.false_eq_true, ↓reduceIte]; iexact He
    · simp only [↓reduceIte]; iexact Hth
  obtain ⟨h, hh⟩ : ∃ h : TOp → Bool, h = fun op =>
      Bool.and (Bool.or (!(decide (op.Kind' = W64 1) && decide (op.Ign' ≠ W64 0))) (lookupL es op.Key').2)
        (Bool.or (!decide (op.Kind' = W64 3)) (ignOkL m es (nodeTxL m tm.idx (sint.Z op.Sub')))) := ⟨_, rfl⟩
  have Hres : ignOkL m es tm = ol.all h := by rw [hh, hol]; exact ignOkL_unfold m es tm
  cases Hh : holdsAllL es tm.cmps
  · rw [Hh] at hosl
    simp only [Bool.false_eq_true, ↓reduceIte] at hosl
    wp_auto
    rw [← hosl]
    ignOk_tail
  · rw [Hh] at hosl
    simp only [↓reduceIte] at hosl
    wp_auto
    rw [← hosl]
    ignOk_tail
end proof

end etcd_txnlin
end EtcdGrove
end Perennial

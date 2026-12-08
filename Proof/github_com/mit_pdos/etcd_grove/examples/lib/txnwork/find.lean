/-
Lean-first (no Rocq counterpart).

The proof of `find`: the binary search's invariant is that the keys before `lo` are below `k`
and those from `hi` on are not (`findL_eq`; sorted keys, `keysSorted_lt`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.find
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

theorem find.wp_proof : find.spec (GF := GF) (hG := hG) := by
  intro sl es dq k
  wp_start as ⟨Hs, %Hsort⟩
  ihave %Hl := ownSlice_len $$ Hs
  wp_auto
  ihave HI : (∃ (lo hi : w64),
      "lo" ∷ lo_ptr ↦ lo ∗ "hi" ∷ hi_ptr ↦ hi ∗ "Hs" ∷ sl ↦*{dq} es ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z lo ∧ sint.Z lo ≤ sint.Z hi ∧ sint.Z hi ≤ sint.Z sl.len ∧
        (∀ j e, j < sint.nat lo → es[j]? = some e → go.GoStringLt e.key' k) ∧
        (∀ j e, sint.nat hi ≤ j → es[j]? = some e → ¬ go.GoStringLt e.key' k)⌝ : IProp GF)
      $$ [lo hi Hs]
  · iexists W64 0, sl.len
    iframe
    ipureintro
    refine ⟨by word, by word, by word, fun j e hj _ => ?_, fun j e hj he => ?_⟩
    · exfalso; word
    have : es.length ≤ j := by word
    rw [List.getElem?_eq_none this] at he; cases he
  wp_for HI
  obtain ⟨Hlo0, Hlohi, Hhil, Hblo, Hbhi⟩ := Hi
  wp_if_destruct
  · have Hm : sint.Z lo ≤ sint.Z (lo + BitVec.sdiv (hi - lo) (W64 2)) ∧
        sint.Z (lo + BitVec.sdiv (hi - lo) (W64 2)) < sint.Z hi := by word
    generalize lo + BitVec.sdiv (hi - lo) (W64 2) = mid at *
    have Hb' : 0 ≤ sint.Z mid ∧ sint.Z mid < sint.Z sl.len := by
      constructor <;> omega
    simp only [Hb', _root_.and_self, ↓reduceIte]
    list_elem es (sint.nat mid) as x
    ihave Hx := elem_acc_self sl es dq (sint.Z mid) x Hb'.1 Hx_lookup $$ Hs
    icases Hx with ⟨Hx, Hxc⟩
    icases (AccessStrict.access_strict
        (A := (sliceIndexRef entry (sint.Z mid) sl).[entry, go!"key"] ↦{dq} x.key')
        (A' := (sliceIndexRef entry (sint.Z mid) sl).[entry, go!"key"] ↦{dq} x.key')
        (P := sliceIndexRef entry (sint.Z mid) sl ↦{dq} x)) $$ Hx with ⟨Hk, Hkc⟩
    wp_auto
    ispecialize Hkc $$ Hk
    ispecialize Hxc $$ Hkc
    wp_if_destruct
    · wp_for_post
      iframe
      iexists mid + W64 1, hi
      iframe
      ipureintro
      refine ⟨by word, by word, by word, ?_, Hbhi⟩
      intro j e hj he
      rcases Nat.lt_or_ge j (sint.nat mid) with h | h
      · exact go.goStringLt_trans (keysSorted_lt Hsort h he Hx_lookup) Hif
      · have : j = sint.nat mid := by word
        subst this; rw [Hx_lookup] at he; cases he; exact Hif
    · wp_for_post
      iframe
      iexists lo, mid
      iframe
      ipureintro
      refine ⟨Hlo0, by word, by word, Hblo, ?_⟩
      intro j e hj he hlt
      rcases Nat.lt_or_ge (sint.nat mid) j with h | h
      · exact Hif (go.goStringLt_trans (keysSorted_lt Hsort h Hx_lookup he) hlt)
      · have : j = sint.nat mid := by word
        subst this; rw [Hx_lookup] at he; cases he; exact Hif hlt
  · have heq : lo = hi := by word
    subst heq
    rw [findL_eq es k (sint.nat lo) (by word) Hblo (fun e he => Hbhi _ e (Nat.le_refl _) he),
      show W64 (↑(sint.nat lo)) = lo by word]
    iapply HΦ
    iframe

end proof

end etcd_txnlin
end EtcdGrove
end Perennial

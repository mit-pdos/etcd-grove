/-
Lean-first (no Rocq counterpart).

The proof of `cmpTOps`: the lengths, then the loop's invariant is that the elements before the index are equal (`compareLex_at`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.cmpTOps
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.cmpInt
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.cmpTOp

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

theorem cmpTOps.wp_proof (wp_cmpInt : cmpInt.spec (GF := GF) (hG := hG))
    (wp_cmpTOp : cmpTOp.spec (GF := GF) (hG := hG)) :
    cmpTOps.spec (GF := GF) (hG := hG) := by
  intro a b al bl dq dq'
  wp_start as ⟨Ha, Hb⟩
  ihave %Hla := ownSlice_len $$ Ha
  ihave %Hlb := ownSlice_len $$ Hb
  simp only [cmpLenLex, compareLex, cmpOn]
  rw [show cmpZ al.length bl.length = cmpW a.len b.len by
      simp only [cmpW]; congr 1 <;> word]
  wp_auto
  wp_apply wp_cmpInt
  wp_if_destruct <;> first
    | (rw [then_of_ne _ Hif]; iapply HΦ; iframe)
    | rw [then_of_eq _ Hif]
  (try wp_auto)
  have Heq : a.len = b.len :=
    Std.LawfulEqCmp.eq_of_compare (cmp := cmpW) ((ordW_eq_zero _).1 Hif)
  rename_i iu_ptr
  irename : (iu_ptr ↦ zero_val w64 : IProp GF) => Hiu
  ihave HI : (∃ (i j : w64),
      "i" ∷ i_ptr ↦ i ∗ "Hiu" ∷ iu_ptr ↦ j ∗ "Ha" ∷ a ↦*{dq} al ∗ "Hb" ∷ b ↦*{dq'} bl ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z a.len ∧
        al.take (sint.nat i) = bl.take (sint.nat i)⌝ : IProp GF) $$ [i Hiu Ha Hb]
  · iexists W64 0, _
    iframe
    ipureintro; refine ⟨by word, by word, rfl⟩
  wp_for HI
  wp_if_destruct
  · have Hb' : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z a.len := ⟨Hi.1, Hif⟩
    have Hb2' : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z b.len := by rw [← Heq]; exact Hb'
    list_elem al (sint.nat i) as w
    list_elem bl (sint.nat i) as w2
    have hcl := compareLex_at (cmp := cmpTOpO) al bl (sint.nat i) w w2 Hi.2.2 Hw_lookup
      Hw2_lookup
    ihave Hw := (ownSlice_elem_acc (sint.Z i) w a dq al Hi.1 Hw_lookup) $$ Ha
    icases Hw with ⟨Hw, Hwc⟩
    ihave Hw2 := (ownSlice_elem_acc (sint.Z i) w2 b dq' bl Hi.1 Hw2_lookup) $$ Hb
    icases Hw2 with ⟨Hw2, Hw2c⟩
    have Hb2 := Hb2'.2
    repeat
      first
        | simp only [Hb'.1, Hif, Hb2, true_and, ↓reduceIte]
        | wp_auto
    ispecialize Hwc $$ Hw
    ispecialize Hw2c $$ Hw2
    rw [list_set_lookup_self _ _ _ Hw_lookup] at *
    rw [list_set_lookup_self _ _ _ Hw2_lookup] at *
    wp_apply wp_cmpTOp
    wp_if_destruct
    · have hw : w = w2 := Std.LawfulEqCmp.eq_of_compare (cmp := cmpTOpO) ((ordW_eq_zero _).1 Hif)
      wp_for_post
      iframe
      iexists i + W64 1, _
      iframe
      ipureintro
      refine ⟨by word, by word, ?_⟩
      rw [show sint.nat (i + W64 1) = sint.nat i + 1 by word, List.take_add_one,
        List.take_add_one, Hi.2.2, Hw_lookup, Hw2_lookup, hw]
    · wp_for_post
      rw [hcl, then_of_ne _ Hif]
      iapply HΦ; iframe
  · have h1 : al.length = sint.nat i := by word
    have h2 : bl.length = sint.nat i := by rw [Hlb.1, ← Heq]; word
    have heq : al = bl := by
      have := Hi.2.2
      rwa [← h1, List.take_length, h1, ← h2, List.take_length] at this
    subst heq
    rw [Std.ReflCmp.compare_self (cmp := List.compareLex cmpTOpO)]
    dsimp only [ordW]
    iapply HΦ; iframe

end proof

end etcd_txnlin
end EtcdGrove
end Perennial

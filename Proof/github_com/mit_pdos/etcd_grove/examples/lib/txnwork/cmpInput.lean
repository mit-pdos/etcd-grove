/-
Lean-first (no Rocq counterpart).

The proof of `cmpInput`: field by field (the scalars through `inOwn`), then the nested transactions' loop, whose invariant is that the nodes before the index are equal (`compareLex_at`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.cmpInput
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.cmpInt
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.cmpStr
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.cmpROpt
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.cmpCmps
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.cmpTOps
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.cmpNode
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.cmpBool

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

theorem cmpInput.wp_proof (wp_cmpInt : cmpInt.spec (GF := GF) (hG := hG))
    (wp_cmpStr : cmpStr.spec (GF := GF) (hG := hG)) (wp_cmpROpt : cmpROpt.spec (GF := GF) (hG := hG))
    (wp_cmpCmps : cmpCmps.spec (GF := GF) (hG := hG)) (wp_cmpTOps : cmpTOps.spec (GF := GF) (hG := hG))
    (wp_cmpNode : cmpNode.spec (GF := GF) (hG := hG)) (wp_cmpBool : cmpBool.spec (GF := GF) (hG := hG)) :
    cmpInput.spec (GF := GF) (hG := hG) := by
  intro a b am bm
  wp_start as ⟨#Ha, #Hb⟩
  unfold inOwn
  icases Ha with ⟨%Haf, #Hac, #Hat, #Hae, %xs, #Hap, #Hxs⟩
  icases Hb with ⟨%Hbf, #Hbc, #Hbt, #Hbe, %ys, #Hbp, #Hys⟩
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩ := Haf
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := Hbf
  ihave %Hla0 := ownSlice_len $$ Hap
  ihave %Hlb0 := ownSlice_len $$ Hbp
  ihave %Hxl := BigSepL2.bigSepL2_length $$ Hxs
  ihave %Hyl := BigSepL2.bigSepL2_length $$ Hys
  have Hla : am.subs.length = sint.nat a.Subs'.len ∧ 0 ≤ sint.Z a.Subs'.len := by
    rw [← Hxl]; exact Hla0
  have Hlb : bm.subs.length = sint.nat b.Subs'.len ∧ 0 ≤ sint.Z b.Subs'.len := by
    rw [← Hyl]; exact Hlb0
  simp only [cmpInO, compareLex, cmpOn]
  rw [show cmpLenLex cmpNodeO am.subs bm.subs = (cmpZ am.subs.length bm.subs.length).then
      (List.compareLex cmpNodeO am.subs bm.subs) from rfl]
  rw [← ha1, ← ha2, ← ha3, ← ha4, ← ha5, ← ha6, ← ha7, ← hb1, ← hb2, ← hb3, ← hb4, ← hb5, ← hb6, ← hb7,
    show cmpZ am.subs.length bm.subs.length = cmpW a.Subs'.len b.Subs'.len by
      simp only [cmpW]; congr 1 <;> word]
  wp_auto
  wp_apply wp_cmpInt
  wp_if_destruct <;> first
    | (rw [then_of_ne _ Hif]; iapply HΦ; itrivial)
    | rw [then_of_eq _ Hif]
  (try wp_auto)
  wp_apply wp_cmpStr
  wp_if_destruct <;> first
    | (rw [then_of_ne _ Hif]; iapply HΦ; itrivial)
    | rw [then_of_eq _ Hif]
  (try wp_auto)
  wp_apply wp_cmpStr
  wp_if_destruct <;> first
    | (rw [then_of_ne _ Hif]; iapply HΦ; itrivial)
    | rw [then_of_eq _ Hif]
  (try wp_auto)
  wp_apply wp_cmpStr
  wp_if_destruct <;> first
    | (rw [then_of_ne _ Hif]; iapply HΦ; itrivial)
    | rw [then_of_eq _ Hif]
  (try wp_auto)
  wp_apply wp_cmpInt
  wp_if_destruct <;> first
    | (rw [then_of_ne _ Hif]; iapply HΦ; itrivial)
    | rw [then_of_eq _ Hif]
  (try wp_auto)
  wp_apply wp_cmpROpt
  wp_if_destruct <;> first
    | (rw [then_of_ne _ Hif]; iapply HΦ; itrivial)
    | rw [then_of_eq _ Hif]
  (try wp_auto)
  wp_apply wp_cmpCmps a.Cmps' b.Cmps' am.cmps bm.cmps DFrac.discard DFrac.discard $$ [$Hac $Hbc]
  iintro ⟨-, -⟩
  (try wp_auto)
  wp_if_destruct <;> first
    | (rw [then_of_ne _ Hif]; iapply HΦ; itrivial)
    | rw [then_of_eq _ Hif]
  (try wp_auto)
  wp_apply wp_cmpTOps a.Then' b.Then' am.thn bm.thn DFrac.discard DFrac.discard $$ [$Hat $Hbt]
  iintro ⟨-, -⟩
  (try wp_auto)
  wp_if_destruct <;> first
    | (rw [then_of_ne _ Hif]; iapply HΦ; itrivial)
    | rw [then_of_eq _ Hif]
  (try wp_auto)
  wp_apply wp_cmpTOps a.Else' b.Else' am.els bm.els DFrac.discard DFrac.discard $$ [$Hae $Hbe]
  iintro ⟨-, -⟩
  (try wp_auto)
  wp_if_destruct <;> first
    | (rw [then_of_ne _ Hif]; iapply HΦ; itrivial)
    | rw [then_of_eq _ Hif]
  (try wp_auto)
  wp_apply wp_cmpInt
  wp_if_destruct <;> first
    | (rw [then_of_ne _ Hif, then_of_ne _ Hif]; iapply HΦ; itrivial)
    | rw [then_of_eq _ Hif]
  (try wp_auto)
  have Heq : a.Subs'.len = b.Subs'.len :=
    Std.LawfulEqCmp.eq_of_compare (cmp := cmpW) ((ordW_eq_zero _).1 Hif)
  rename_i iu_ptr
  irename : (iu_ptr ↦ zero_val w64 : IProp GF) => Hiu
  ihave HI : (∃ (i j : w64),
      "i" ∷ i_ptr ↦ i ∗ "Hiu" ∷ iu_ptr ↦ j ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z a.Subs'.len ∧
        am.subs.take (sint.nat i) = bm.subs.take (sint.nat i)⌝ : IProp GF) $$ [i Hiu]
  · iexists W64 0, _
    iframe
    ipureintro; refine ⟨by word, by word, rfl⟩
  wp_for HI
  wp_if_destruct
  · have Hb' : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z a.Subs'.len := ⟨Hi.1, Hif⟩
    have Hb2' : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z b.Subs'.len := by rw [← Heq]; exact Hb'
    list_elem am.subs (sint.nat i) as w
    list_elem bm.subs (sint.nat i) as w2
    have hcl := compareLex_at (cmp := cmpNodeO) am.subs bm.subs (sint.nat i) w w2 Hi.2.2 Hw_lookup
      Hw2_lookup
    have Hxi : sint.nat i < xs.length := by rw [Hxl]; word
    have Hyi : sint.nat i < ys.length := by rw [Hyl]; word
    list_elem xs (sint.nat i) as x
    list_elem ys (sint.nat i) as y
    ihave #Hxw := BigSepL2.bigSepL2_lookup (Φ := fun _ x m => nodeOwn (GF := GF) x m) Hx_lookup Hw_lookup $$ Hxs
    ihave #Hyw := BigSepL2.bigSepL2_lookup (Φ := fun _ x m => nodeOwn (GF := GF) x m) Hy_lookup Hw2_lookup $$ Hys
    ihave Hw := (ownSlice_elem_acc (sint.Z i) x a.Subs' DFrac.discard xs Hi.1 Hx_lookup) $$ Hap
    icases Hw with ⟨#Hw, -⟩
    ihave Hw2 := (ownSlice_elem_acc (sint.Z i) y b.Subs' DFrac.discard ys Hi.1 Hy_lookup) $$ Hbp
    icases Hw2 with ⟨#Hw2, -⟩
    have Hb2 := Hb2'.2
    repeat
      first
        | simp only [Hb'.1, Hif, Hb2, true_and, ↓reduceIte]
        | wp_auto
    wp_apply wp_cmpNode x y w w2 $$ [$Hxw $Hyw]
    wp_if_destruct
    · have hw : w = w2 := Std.LawfulEqCmp.eq_of_compare (cmp := cmpNodeO) ((ordW_eq_zero _).1 Hif)
      wp_for_post
      iframe
      iexists i + W64 1, _
      iframe
      ipureintro
      refine ⟨by word, by word, ?_⟩
      rw [show sint.nat (i + W64 1) = sint.nat i + 1 by word, List.take_add_one,
        List.take_add_one, Hi.2.2, Hw_lookup, Hw2_lookup, hw]
    · wp_for_post
      rw [hcl, then_of_ne _ Hif, then_of_ne _ Hif]
      iapply HΦ; itrivial
  · have h1 : am.subs.length = sint.nat i := by word
    have h2 : bm.subs.length = sint.nat i := by rw [Hlb.1, ← Heq]; word
    have heq : am.subs = bm.subs := by
      have := Hi.2.2
      rwa [← h1, List.take_length, h1, ← h2, List.take_length] at this
    rw [heq, Std.ReflCmp.compare_self (cmp := List.compareLex cmpNodeO), Ordering.eq_then]
    wp_apply wp_cmpBool
    iapply HΦ; itrivial

end proof

end etcd_txnlin
end EtcdGrove
end Perennial

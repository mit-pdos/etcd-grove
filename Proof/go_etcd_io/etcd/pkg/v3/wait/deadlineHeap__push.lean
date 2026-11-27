/-
Proof of `Spec/go_etcd_io/etcd/pkg/v3/wait/deadlineHeap__push.lean` (etcd-io/etcd#22495). Lean-first
(no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.wait.deadlineHeap__push
public import Perennial.Std.List

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode _root_.Perennial.go_etcd_io.etcd.pkg.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.wait.Assumptions]

theorem wait.deadlineHeap.push.wp_proof : wait.deadlineHeap.push.spec (GF := GF) (hG := hG) := by
  intro hp sl xs d
  wp_start as ⟨Hh, Hho⟩
  iunfold dheapOwn at Hho
  icases Hho with ⟨Hsl, Hcap⟩
  wp_auto
  wp_apply wp_slice_literal (V := w64) [d]
  isplitr
  · ipureintro; rfl
  iintro %sl1 ⟨Hsl1, -⟩
  wp_apply wp_slice_append $$ [$Hsl $Hcap $Hsl1] as %s' ⟨Hsl, Hcap, -⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  ihave HI : (∃ (iv : w64) (zs : List w64),
      "i" ∷ i_ptr ↦ iv ∗ "Hsl" ∷ s' ↦* zs ∗
      "%Hi" ∷ ⌜zs.Perm (xs ++ [d]) ∧ 0 ≤ sint.Z iv ∧ sint.Z iv < zs.length⌝ : IProp GF) $$ [i Hsl]
  · iexists _, _; iframe; ipureintro
    simp only [List.length_append, List.length_cons, List.length_nil] at Hlen ⊢
    refine ⟨List.Perm.refl _, ?_, ?_⟩ <;> word
  wp_for HI
  have Hzl : zs.length = sint.nat s'.len := by rw [Hi.1.length_eq]; exact Hlen.1
  have hsl : sint.Z s'.len = (zs.length : Int) := by rw [Hzl]; have := Hlen.2; word
  wp_if_destruct
  · have hp0 : 0 ≤ sint.Z (BitVec.sdiv (iv - W64 1) (W64 2)) ∧
        sint.Z (BitVec.sdiv (iv - W64 1) (W64 2)) < sint.Z iv := by word
    generalize BitVec.sdiv (iv - W64 1) (W64 2) = pv at *
    obtain ⟨zp, hzp⟩ : ∃ v, zs[(sint.Z pv).toNat]? = some v :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨zi, hzi⟩ : ∃ v, zs[(sint.Z iv).toNat]? = some v :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [if_pos (show 0 ≤ sint.Z pv ∧ sint.Z pv < sint.Z s'.len from ⟨hp0.1, by omega⟩)]
    wp_apply wp_load_slice_index s' (sint.Z pv) zs (DFrac.own 1) zp hp0.1 $$ [Hsl] as Hsl
    · iframe; ipureintro; exact hzp
    try wp_auto
    rw [if_pos (show 0 ≤ sint.Z iv ∧ sint.Z iv < sint.Z s'.len from ⟨Hi.2.1, by omega⟩)]
    wp_apply wp_load_slice_index s' (sint.Z iv) zs (DFrac.own 1) zi Hi.2.1 $$ [Hsl] as Hsl
    · iframe; ipureintro; exact hzi
    try wp_auto
    wp_if_destruct
    · wp_for_post
      iapply HΦ
      iexists s', zs
      iframe Hh
      iunfold dheapOwn
      iframe
      ipureintro; exact Hi.1
    rw [if_pos (show 0 ≤ sint.Z pv ∧ sint.Z pv < sint.Z s'.len from ⟨hp0.1, by omega⟩)]
    try wp_auto
    rw [if_pos (show 0 ≤ sint.Z iv ∧ sint.Z iv < sint.Z s'.len from ⟨Hi.2.1, by omega⟩)]
    try wp_auto
    rw [if_pos (show 0 ≤ sint.Z iv ∧ sint.Z iv < sint.Z s'.len from ⟨Hi.2.1, by omega⟩)]
    wp_apply wp_load_slice_index s' (sint.Z iv) zs (DFrac.own 1) zi Hi.2.1 $$ [Hsl] as Hsl
    · iframe; ipureintro; exact hzi
    try wp_auto
    rw [if_pos (show 0 ≤ sint.Z pv ∧ sint.Z pv < sint.Z s'.len from ⟨hp0.1, by omega⟩)]
    wp_apply wp_load_slice_index s' (sint.Z pv) zs (DFrac.own 1) zp hp0.1 $$ [Hsl] as Hsl
    · iframe; ipureintro; exact hzp
    try wp_auto
    wp_apply wp_store_slice_index s' (sint.Z pv) zs zi $$ [Hsl] as Hsl
    · iframe; ipureintro; constructor <;> omega
    try wp_auto
    wp_apply wp_store_slice_index s' (sint.Z iv) (zs.set (sint.Z pv).toNat zi) zp $$ [Hsl] as Hsl
    · iframe; ipureintro; simp only [List.length_set]; constructor <;> omega
    try wp_auto
    wp_for_post
    iframe
    iexists pv, _
    iframe
    ipureintro
    refine ⟨(Permutation_insert_swap zs _ _ zp zi hzp hzi).trans Hi.1, hp0.1, ?_⟩
    simp only [List.length_set]; omega
  · iapply HΦ
    iexists s', zs
    iframe Hh
    iunfold dheapOwn
    iframe
    ipureintro; exact Hi.1

end proof

end EtcdGrove
end Perennial

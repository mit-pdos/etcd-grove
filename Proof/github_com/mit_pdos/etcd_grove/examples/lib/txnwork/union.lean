/-
Lean-first (no Rocq counterpart).

The proof of `union`: copies of `a`'s slices, `b`'s puts not yet in them appended, then `b`'s deletes.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.union
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.hasKey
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

theorem union.wp_proof (wp_hasKey : hasKey.spec (GF := GF) (hG := hG)) :
    union.spec (GF := GF) (hG := hG) := by
  intro a b am bm
  wp_start as ⟨Ha, Hb⟩
  iunfold wsetOwn at Ha Hb
  icases Ha with ⟨#Hap, #Hak, #Hae⟩
  icases Hb with ⟨#Hbp, #Hbk, #Hbe⟩
  ihave %Hbl := ownSlice_len $$ Hbp
  wp_auto
  wp_apply wp_slice_literal (V := GoString) []
  isplitr
  · ipureintro; rfl
  iintro %s0 ⟨Hs0, Hc0⟩
  simp only [go.arrayLiteralSize, List.foldl]
  wp_auto
  wp_apply wp_slice_append $$ [$Hs0 $Hc0 $Hap] as %p1 ⟨Hp1, Hpc1, -⟩
  wp_apply wp_slice_literal (V := GoString) []
  isplitr
  · ipureintro; rfl
  iintro %s0 ⟨Hs0, Hc0⟩
  simp only [go.arrayLiteralSize, List.foldl]
  wp_auto
  wp_apply wp_slice_append $$ [$Hs0 $Hc0 $Hak] as %k1 ⟨Hk1, Hkc1, -⟩
  wp_apply wp_slice_literal (V := GoString) []
  isplitr
  · ipureintro; rfl
  iintro %s0 ⟨Hs0, Hc0⟩
  simp only [go.arrayLiteralSize, List.foldl]
  wp_auto
  wp_apply wp_slice_append $$ [$Hs0 $Hc0 $Hae] as %e1 ⟨He1, Hec1, -⟩
  simp only [List.nil_append]
  ihave HI : (∃ (j : w64) (p0 : GoString) (o : GoSlice),
      "i" ∷ i_ptr ↦ j ∗ "p" ∷ p_ptr ↦ p0 ∗
      "out" ∷ out_ptr ↦ ({ puts' := o, delKeys' := k1, delEnds' := e1 } : wset) ∗
      "Ho" ∷ o ↦* ((bm.puts.take (sint.nat j)).foldl addNew am.puts) ∗
      "Hoc" ∷ ownSliceCap GoString o (DFrac.own 1) ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z b.puts'.len⌝ : IProp GF) $$ [i p out Hp1 Hpc1]
  · iexists W64 0, _, p1
    rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.foldl_nil]
    iframe
    ipureintro; constructor <;> word
  wp_for HI
  wp_if_destruct
  · have Hb' : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z b.puts'.len := ⟨Hj.1, Hif⟩
    simp only [Hb', _root_.and_self, ↓reduceIte]
    list_elem bm.puts (sint.nat j) as x
    wp_apply wp_load_slice_index b.puts' (sint.Z j) bm.puts DFrac.discard x Hj.1 $$ [Hbp] as -
    · isplit
      · iexact Hbp
      · ipureintro; exact Hx_lookup
    wp_apply wp_hasKey $$ [$Ho] as Ho
    have h1 : sint.nat (j + W64 1) = sint.nat j + 1 := by word
    have h2 : 0 ≤ sint.Z (j + W64 1) ∧ sint.Z (j + W64 1) ≤ sint.Z b.puts'.len := by
      constructor <;> word
    have hf : (bm.puts.take (sint.nat j + 1)).foldl addNew am.puts =
        addNew ((bm.puts.take (sint.nat j)).foldl addNew am.puts) x := by
      rw [List.take_add_one, Hx_lookup]; simp
    cases Hm : decide (x ∈ (bm.puts.take (sint.nat j)).foldl addNew am.puts)
    · wp_auto
      wp_apply wp_slice_literal (l := [x])
      isplitr
      · ipureintro; rfl
      iintro %lsl ⟨Hl1, _⟩
      wp_apply wp_slice_append $$ [$Ho $Hoc $Hl1] as %o' ⟨Ho, Hoc, -⟩
      wp_for_post
      iframe
      iexists j + W64 1, x, o'
      have hn : x ∉ (bm.puts.take (sint.nat j)).foldl addNew am.puts := of_decide_eq_false Hm
      rw [h1, hf]
      simp only [addNew, hn, ↓reduceIte]
      iframe
      ipureintro; exact h2
    · wp_auto
      wp_for_post
      iframe
      iexists j + W64 1, x, o
      have hn : x ∈ (bm.puts.take (sint.nat j)).foldl addNew am.puts := of_decide_eq_true Hm
      rw [h1, hf]
      simp only [addNew, hn, ↓reduceIte]
      iframe
      ipureintro; exact h2
  · have hle : bm.puts.length ≤ sint.nat j := by word
    rw [List.take_of_length_le hle]
    iapply wp_fupd
    wp_apply wp_slice_append $$ [$Hk1 $Hkc1 $Hbk] as %k2 ⟨Hk2, -, -⟩
    wp_apply wp_slice_append $$ [$He1 $Hec1 $Hbe] as %e2 ⟨He2, -, -⟩
    ipersist Ho
    ipersist Hk2
    ipersist He2
    imodintro
    iapply HΦ
    iunfold wsetOwn
    simp only [unionL]
    isplit; · iexact Ho
    isplit; · iexact Hk2
    iexact He2

end proof

end etcd_txnlin
end EtcdGrove
end Perennial

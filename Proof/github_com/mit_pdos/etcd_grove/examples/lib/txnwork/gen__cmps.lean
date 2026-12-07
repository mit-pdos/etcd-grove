/-
Lean-first (no Rocq counterpart).

The proof of `gen.cmps`: `upTo(Cmps)` comparisons appended.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.gen__cmps
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.gen__cmp
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.gen__upTo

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

theorem gen.cmps.wp_proof (wp_upTo : gen.upTo.spec (GF := GF) (hG := hG))
    (wp_cmp : gen.cmp.spec (GF := GF) (hG := hG)) :
    gen.cmps.spec (GF := GF) (hG := hG) := by
  intro g bud ns
  wp_start as Hg
  iunfold genOwn at Hg
  icases Hg with ⟨%v, %nodes, Hv, %Hvs, #Hpick, Hs, Hc, Hns⟩
  obtain ⟨Hsz, Hbud⟩ := Hvs
  wp_auto
  simp only [Hsz]
  ihave Hg : genOwn g bud ns $$ [Hv Hs Hc Hns]
  · iunfold genOwn
    iexists v, nodes
    iframe
    isplitr
    · ipureintro; exact ⟨Hsz, Hbud⟩
    · iexact Hpick
  wp_apply wp_upTo $$ [$Hg] as %n ⟨Hg, %Hn⟩
  · ipureintro; constructor <;> decide
  (try wp_auto)
  wp_apply wp_slice_make3 (V := Cmp) (W64 0) n (by constructor <;> word)
    as %o0 ⟨Ho, Hocap, -⟩
  ihave Hocap := ownSliceCapZero_ownSliceCap $$ Hocap
  rw [List.replicate_zero]
  (try wp_auto)
  ihave HI : (∃ (i : w64) (o : GoSlice) (cs : List Cmp),
      "i" ∷ i_ptr ↦ i ∗ "out" ∷ out_ptr ↦ o ∗
      "Ho" ∷ o ↦* cs ∗ "Hocap" ∷ ownSliceCap Cmp o (DFrac.own 1) ∗ "Hg" ∷ genOwn g bud ns ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z n ∧ cs.length = sint.nat i ∧ ∀ c ∈ cs, cmpOkG c⌝ :
      IProp GF) $$ [i out Ho Hocap Hg]
  · iexists W64 0, o0, []
    iframe
    ipureintro
    refine ⟨by word, by word, rfl, by simp⟩
  wp_for HI
  rcases Classical.em (sint.Z i < sint.Z n) with hc | hc
  · simp only [hc, _root_.decide_true, ↓reduceIte]
    (try wp_auto)
    wp_apply wp_cmp $$ [$Hg] as %c ⟨Hg, %Hcm⟩
    (try wp_auto)
    wp_apply wp_slice_literal (l := [c])
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hl1, _⟩
    wp_apply wp_slice_append $$ [$Ho $Hocap $Hl1] as %o' ⟨Ho, Hocap, -⟩
    wp_for_post
    iframe
    iexists i + W64 1, o', cs ++ [c]
    iframe
    ipureintro
    have hi1 : sint.nat (i + W64 1) = sint.nat i + 1 := by simp at Hn; word
    refine ⟨by word, by word, by rw [List.length_append, Hi.2.2.1, hi1]; rfl, ?_⟩
    intro c' hc'
    rcases List.mem_append.1 hc' with h | h
    · exact Hi.2.2.2 c' h
    · rw [List.mem_singleton.1 h]; exact Hcm
  · simp only [hc, _root_.decide_false, ↓reduceIte, Bool.false_eq_true]
    (try wp_auto)
    iapply HΦ
    iframe
    ipureintro
    refine ⟨?_, Hi.2.2.2⟩
    rw [Hi.2.2.1]
    simp at Hn
    word

end proof

end etcd_txnlin
end EtcdGrove
end Perennial

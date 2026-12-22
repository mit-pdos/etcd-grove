/-
Lean-first (no Rocq counterpart).

The proof of `genAny`: a leaf input from `key`/`end`/`opt`/`ign`, a transaction from `cmps` and two
`ops` (`GenExt.genShape_txn`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.genAny
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.gen__cmps
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.gen__ops
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.GenRec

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

theorem inOwn_leaf (x : Input) (hc : x.Cmps' = slice.nil) (ht : x.Then' = slice.nil)
    (he : x.Else' = slice.nil) (hs : x.Subs' = slice.nil) :
    ⊢ inOwn (GF := GF) x ⟨x.Kind', x.Key', x.Val', x.End', x.Ign', x.Opt', [], [], [], [], x.Prev'⟩ := by
  unfold inOwn
  rw [hc, ht, he, hs]
  iintro
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  isplitl []
  · iapply ownSlice_nil
  isplitl []
  · iapply ownSlice_nil
  isplitl []
  · iapply ownSlice_nil
  iexists []
  isplitl []
  · iapply ownSlice_nil
  iapply BigSepL2.bigSepL2_nil.2; iempintro

theorem inOwn_mk (x : Input) (ns : List Node) (cs : List Cmp) (th el : List TOp)
    (subs : List NodeM) :
    x.Cmps' ↦*□ cs ∗ x.Then' ↦*□ th ∗ x.Else' ↦*□ el ∗ x.Subs' ↦*□ ns ∗
      ([∗list] n;nm ∈ ns;subs, nodeOwn n nm) ⊢
    inOwn (GF := GF) x ⟨x.Kind', x.Key', x.Val', x.End', x.Ign', x.Opt', cs, th, el, subs, x.Prev'⟩ := by
  unfold inOwn
  iintro ⟨Hc, Ht, He, Hs, Hns⟩
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  iframe

theorem genAny.wp_proof (wp_key : gen.key.spec (GF := GF) (hG := hG))
    (wp_end : gen.«end».spec (GF := GF) (hG := hG)) (wp_ign : gen.ign.spec (GF := GF) (hG := hG))
    (wp_opt : gen.opt.spec (GF := GF) (hG := hG)) (wp_upTo : gen.upTo.spec (GF := GF) (hG := hG))
    (wp_cmps : gen.cmps.spec (GF := GF) (hG := hG)) (wp_ops : gen.ops.spec (GF := GF) (hG := hG))
    (wp_opCount : opCount.spec (GF := GF) (hG := hG)) :
    genAny.spec (GF := GF) (hG := hG) := by
  intro pick
  wp_start as #Hpick
  wp_auto
  wp_apply wp_slice_literal (l := ([] : List Node))
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, Hslc⟩
  (try wp_auto)
  ihave Hg : genOwn «$r0_ptr» 1024 [] $$ [«$r0» Hsl Hslc]
  · iunfold genOwn
    iexists _, []
    iframe
    isplitr
    · ipureintro; exact ⟨rfl, by simp only; decide⟩
    isplitl []
    · iexact Hpick
    iapply BigSepL2.bigSepL2_nil.2; iempintro
  iunfold pickSpec at Hpick
  simp only
  wp_apply Hpick $$ [] as %r %Hr
  · ipureintro; decide
  (try wp_auto)
  have hr4 : r = W64 0 ∨ r = W64 1 ∨ r = W64 2 ∨ r = W64 3 := by
    have h4 : uint.Z r < 4 := Hr
    have h0 : 0 ≤ uint.Z r := by word
    have : uint.Z r = 0 ∨ uint.Z r = 1 ∨ uint.Z r = 2 ∨ uint.Z r = 3 := by omega
    rcases this with h | h | h | h
    · left; word
    · right; left; word
    · right; right; left; word
    · right; right; right; word
  rcases hr4 with rfl | rfl | rfl | rfl
  · -- KRange
    (try wp_auto)
    wp_apply wp_key $$ [$Hg] as %kk ⟨Hg, %Hk⟩
    (try wp_auto)
    wp_apply wp_end $$ [$Hg] as %e ⟨Hg, %He⟩
    (try wp_auto)
    wp_apply wp_opt $$ [$Hg] as %o ⟨Hg, %Ho⟩
    (try wp_auto)
    iapply HΦ
    isplitl []
    · iapply (inOwn_leaf (GF := GF) _ (by rfl) (by rfl) (by rfl) (by rfl))
    ipureintro
    exact genShape_leaf _ rfl rfl rfl rfl (Or.inl ⟨rfl, Hk, He, Ho⟩)
  · -- KPut
    (try wp_auto)
    wp_apply wp_key $$ [$Hg] as %kk ⟨Hg, %Hk⟩
    (try wp_auto)
    wp_apply wp_ign $$ [$Hg] as %ig %vv ⟨Hg, %Hiv⟩
    (try wp_auto)
    iunfold genOwn at Hg
    icases Hg with ⟨%vp, %nodesp, Hv, %Hvsp, #Hpickp, Hs, Hc, Hns⟩
    (try wp_auto)
    iunfold pickSpec at Hpickp
    wp_apply Hpickp $$ [] as %pp %Hpp
    · ipureintro; decide
    (try wp_auto)
    iapply HΦ
    isplitl []
    · iapply (inOwn_leaf (GF := GF) _ (by rfl) (by rfl) (by rfl) (by rfl))
    ipureintro
    exact genShape_leaf _ rfl rfl rfl rfl (Or.inr (Or.inl ⟨rfl, Hk, Hiv⟩))
  · -- KDel
    (try wp_auto)
    wp_apply wp_key $$ [$Hg] as %kk ⟨Hg, %Hk⟩
    (try wp_auto)
    wp_apply wp_end $$ [$Hg] as %e ⟨Hg, %He⟩
    (try wp_auto)
    iunfold genOwn at Hg
    icases Hg with ⟨%vp, %nodesp, Hv, %Hvsp, #Hpickp, Hs, Hc, Hns⟩
    (try wp_auto)
    iunfold pickSpec at Hpickp
    wp_apply Hpickp $$ [] as %pp %Hpp
    · ipureintro; decide
    (try wp_auto)
    iapply HΦ
    isplitl []
    · iapply (inOwn_leaf (GF := GF) _ (by rfl) (by rfl) (by rfl) (by rfl))
    ipureintro
    exact genShape_leaf _ rfl rfl rfl rfl (Or.inr (Or.inr ⟨rfl, Hk, He⟩))
  -- KTxn
  (try wp_auto)
  wp_apply wp_cmps $$ [$Hg] as %scs %cs ⟨Hg, Hcs, %Hcsok⟩
  (try wp_auto)
  wp_apply wp_upTo $$ [$Hg] as %nt0 ⟨Hg, %Hnt0⟩
  · ipureintro; constructor <;> decide
  (try wp_auto)
  wp_apply wp_upTo $$ [$Hg] as %ne0 ⟨Hg, %Hne0⟩
  · ipureintro; constructor <;> decide
  (try wp_auto)
  ihave HI : (∃ (a c : w64), "nt" ∷ nt_ptr ↦ a ∗ "ne" ∷ ne_ptr ↦ c ∗ "Hg" ∷ genOwn «$r0_ptr» 1024 [] ∗
      "%Hac" ∷ ⌜0 ≤ sint.Z a ∧ sint.Z a ≤ 128 ∧ 0 ≤ sint.Z c ∧ sint.Z c ≤ 128⌝ : IProp GF) $$ [nt ne Hg]
  · iexists nt0, ne0
    iframe
    ipureintro
    exact ⟨Hnt0.1, by have := Hnt0.2; word, Hne0.1, by have := Hne0.2; word⟩
  wp_for HI
  rcases Classical.em (a + c = W64 0) with hc | hc
  · simp only [hc, _root_.decide_true, ↓reduceIte]
    (try wp_auto)
    wp_apply wp_upTo $$ [$Hg] as %a' ⟨Hg, %Ha'⟩
    · ipureintro; constructor <;> decide
    (try wp_auto)
    wp_apply wp_upTo $$ [$Hg] as %c' ⟨Hg, %Hc'⟩
    · ipureintro; constructor <;> decide
    (try wp_auto)
    wp_for_post
    iframe
    iexists a', c'
    iframe
    ipureintro
    exact ⟨Ha'.1, by have := Ha'.2; word, Hc'.1, by have := Hc'.2; word⟩
  simp only [hc, _root_.decide_false, ↓reduceIte, Bool.false_eq_true]
  have hac : 0 < sint.Z a + sint.Z c := by
    rcases Hac with ⟨h1, h2, h3, h4⟩
    rcases Int.lt_or_eq_of_le h1 with h | h
    · omega
    rcases Int.lt_or_eq_of_le h3 with h' | h'
    · omega
    exfalso; apply hc; word
  (try wp_auto)
  wp_apply wp_slice_make2 (V := TOp) a as %st ⟨Hst, -⟩
  · ipureintro; word
  (try wp_auto)
  wp_apply wp_slice_make2 (V := TOp) c as %se ⟨Hse, -⟩
  · ipureintro; word
  icases ownSlice_len _ _ _ $$ Hcs with %Holen
  icases ownSlice_len _ _ _ $$ Hst with %Hstlen
  icases ownSlice_len _ _ _ $$ Hse with %Hselen
  simp only [List.length_replicate] at Hstlen Hselen
  wp_apply wp_opCount scs st se cs.length (sint.nat a) (sint.nat c)
  · ipureintro; refine ⟨Holen.1.symm, Hstlen.1.symm, Hselen.1.symm, Holen.2, Hstlen.2, Hselen.2⟩
  iclear Hst Hse
  (try wp_auto)
  have han : ((sint.nat a : Nat) : Int) = sint.Z a := by word
  have hcn : ((sint.nat c : Nat) : Int) = sint.Z c := by word
  have hcsl : cs.length ≤ 128 := Hcsok.1
  generalize hMd : max (max ((cs.length : Nat) : Int) ((sint.nat a : Nat) : Int)) ((sint.nat c : Nat) : Int) = M
  rw [han, hcn] at hMd
  have hM128 : M ≤ 128 := by omega
  have hM0 : 0 ≤ M := by omega
  have hM : sint.Z (W64 128 - W64 M) = 128 - M := by word
  have h0 : sint.Z (W64 0) = 0 := by decide
  rw [hM, h0, decide_eq_false (by omega)]
  (try wp_auto)
  wp_apply wp_ops «$r0_ptr» 1024 [] a (W64 128 - W64 M) $$ [$Hg] as %sth %th %bud4 %ns1 ⟨Hg, Hth, %Hth⟩
  · ipureintro; refine ⟨Hac.1, by omega, by omega, by decide⟩
  (try wp_auto)
  wp_apply wp_ops «$r0_ptr» bud4 ns1 c (W64 128 - W64 M) $$ [$Hg] as %sel %el %bud5 %ns2 ⟨Hg, Hel, %Hel⟩
  · ipureintro; exact ⟨Hac.2.2.1, by omega, by omega, Hth.2.2.bud0⟩
  (try wp_auto)
  iunfold genOwn at Hg
  icases Hg with ⟨%v6, %nodes6, Hv, %Hvs6, #Hpick6, Hs, Hc, Hns⟩
  ipersist Hcs
  ipersist Hth
  ipersist Hel
  ipersist Hs
  (try wp_auto)
  iapply HΦ
  isplitl [Hns]
  · iapply (inOwn_mk (GF := GF) _ nodes6 cs th el ns2)
    isplitl []
    · iexact Hcs
    isplitl []
    · iexact Hth
    isplitl []
    · iexact Hel
    isplitl []
    · iexact Hs
    iexact Hns
  ipureintro
  have hthl : (th.length : Int) = sint.Z a := by rw [Hth.1]; word
  have hell : (el.length : Int) = sint.Z c := by rw [Hel.1]; word
  refine genShape_txn _ rfl hcsl (by simp only; omega) (by simp only; omega) ?_ Hcsok.2 ?_ bud5 ?_
  · intro h
    have := congrArg List.length h
    simp only [List.length_append, List.length_nil] at this
    omega
  · intro op hop
    rcases List.mem_append.1 hop with h | h
    · exact Hth.2.1 op h
    · exact Hel.2.1 op h
  · have h := Ext_trans Hth.2.2 Hel.2.2
    have hopc : (opcN ⟨cs, th, el⟩ : Int) = M := by
      simp only [opcN]
      omega
    rw [hM] at h
    simp only
    rw [hopc]
    exact h


end proof

end etcd_txnlin
end EtcdGrove
end Perennial

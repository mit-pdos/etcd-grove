/-
The proof of `sort.Sort` with an optional premise on `Less` (`sort.«Sort».gapLessSpec`,
`Spec/sort/SortGapLess.lean`): `none` is `anyLessSpec` (`anyLessSpec_eq_none`); `some g` calls
`pdqsort` with the whole list the one unsorted range (`nearW_undone_whole`) and none left at the end
(`nearSorted_of_undone_nil`), `pdqsort.gapSpec` (`Proof/sort/pdqsortGap.lean`,
`notes/sort-gap-proof.md`).
-/
module

public import Spec.sort.SortGapLess
public import Proof.sort.GapSpecs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std
open sortGap

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.sort.Assumptions]

theorem sort.«Sort».wp_proofGapLess
    (wp_anyLess : sort.«Sort».anyLessSpec (GF := GF) (hG := hG))
    (wp_pdqsort : EtcdGrove.sort.pdqsort.gapSpec (GF := GF) (hG := hG))
    (wp_Len : _root_.Perennial.math.bits.Len.spec (GF := GF) (hG := hG)) :
    sort.«Sort».gapLessSpec (GF := GF) (hG := hG) := fun E x R l G => by
  cases G with
  | none => exact wp_anyLess E x R l
  | some g =>
  unfold sort.«Sort».gapLessSpecAt
  rw [show sorterGapSpec x R (some g) = sorterGap x R g.clk g.key from rfl]
  simp only [sortGapStart, sortGapOut]
  wp_start as ⟨#Hs, Hl, %Hlen, Hc⟩
  wp_auto
  wp_apply wp_gap_Len x R g.clk g.key l $$ [$Hs $Hl] as Hl
  wp_if_destruct
  · iapply HΦ
    iframe Hl
    isplitr
    · ipureintro; exact List.Perm.refl _
    iexists g.T0
    iframe
    ipureintro
    exact ⟨Int.le_refl _, nearSorted_short (by word)⟩
  wp_apply wp_Len with %n _
  wp_apply wp_pdqsort E x R g.clk g.key l (W64 0) (W64 l.length) n [] g.T0 g.T0 $$ [Hl Hc]
    with %l' %t1 ⟨Hl, Hc, %Hpost⟩
  · iframe Hl; iframe Hc; iframe #; ipureintro
    refine ⟨by word, by word, by word, Hlen, Int.le_refl _, fun _ h => by simp at h,
      fun _ h => by simp at h, nearW_undone_whole (by word)⟩
  obtain ⟨Ht1, Hperm, Hnear⟩ := Hpost
  iapply HΦ
  iframe Hl
  isplitr
  · ipureintro; exact Hperm
  iexists t1
  iframe
  ipureintro
  exact ⟨Ht1, nearSorted_of_undone_nil Hnear⟩

end proof

end EtcdGrove
end Perennial

/-
Lean-first (no Rocq counterpart).

The proof of `step`: by the error, `isWrite` and `outEqual`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.step
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.isWrite
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.mrun
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.outEqual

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

/-- A configuration's parts. -/
theorem cfgOwn_intro (c : mcfg) (g : GCfg) (xs : List Input) :
    (storeOwn c.st' g.st ∗ c.pend' ↦*□ xs ∗ ([∗list] x;m ∈ xs;g.pend, inOwn x m) : IProp GF) ⊢
      cfgOwn c g := by
  iintro ⟨#Hs, #Hp, #Hx⟩
  iunfold cfgOwn
  isplit
  · iexact Hs
  · iexists xs
    isplit
    · iexact Hp
    · iexact Hx

theorem step.wp_proof (wp_isWrite : isWrite.spec (GF := GF) (hG := hG))
    (wp_mrun : mrun.spec (GF := GF) (hG := hG))
    (wp_outEqual : outEqual.spec (GF := GF) (hG := hG)) :
    step.spec (GF := GF) (hG := hG) := by
  intro c g n x xm y ym
  wp_start as ⟨#Hc, #Hin, #Hout, %Hb⟩
  ihave %Hye := (show outOwn y ym ⊢ ⌜y.Err' = ym.err⌝ from by
    iintro H; iunfold outOwn at H; icases H with ⟨%Hp, -⟩; ipureintro; exact Hp.1) $$ Hout
  iunfold cfgOwn at Hc
  icases Hc with ⟨#Hcs, %xs, #Hcp, #Hxs⟩
  ihave %Hlp := ownSlice_len $$ Hcp
  ihave %Hlx := BigSepL2.bigSepL2_length $$ Hxs
  wp_auto
  cases hE : y.Err'
  · -- no error: `mrun`, then `outEqual`
    have hE' : ym.err = false := by rw [← Hye, hE]
    try wp_auto
    wp_apply wp_mrun x xm c.st' g.st $$ [] as %s' %o %ops ⟨#Hs', #Ho, #Hops⟩
    · isplit
      · iexact Hin
      isplit
      · ipureintro; exact Hb.2.1
      isplit
      · iexact Hcs
      · ipureintro; exact Hb.1.1
    wp_apply wp_outEqual x xm ops (mrunL xm g.st).2.2 y o ym (mrunL xm g.st).2.1 $$ []
    · isplit
      · iexact Hin
      isplit
      · iexact Hops
      isplit
      · iexact Hout
      · iexact Ho
    cases hq : outEqualL xm (mrunL xm g.st).2.2 ym (mrunL xm g.st).2.1
    · try wp_auto
      rw [show stepL g xm ym = [] by simp [stepL, hE', hq]]
      ihave Hn := ownSlice_nil (V := mcfg) (GF := GF) (DFrac.own 1)
      iapply HΦ
      isplitl [Hn]
      · iexact Hn
      · iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).2
        iempintro
    · try wp_auto
      wp_apply wp_slice_literal (l := [(⟨s', c.pend'⟩ : mcfg)])
      isplitr
      · ipureintro; rfl
      iintro %lsl ⟨Hl1, _⟩
      wp_auto
      iapply HΦ
      rw [show stepL g xm ym = [⟨(mrunL xm g.st).1, g.pend⟩] by simp [stepL, hE', hq]]
      iframe
      iapply (BigSepL2.bigSepL2_singleton (PROP := IProp GF)).2
      iapply cfgOwn_intro _ _ xs
      isplit
      · iexact Hs'
      isplit
      · iexact Hcp
      · iexact Hxs
  · have hE' : ym.err = true := by rw [← Hye, hE]
    try wp_auto
    wp_apply wp_isWrite x xm $$ []
    · iexact Hin
    cases hw : isWriteL xm
    · -- a failed read: `c`
      try wp_auto
      wp_apply wp_slice_literal (l := [c])
      isplitr
      · ipureintro; rfl
      iintro %lsl ⟨Hl1, _⟩
      wp_auto
      iapply HΦ
      rw [show stepL g xm ym = [g] by simp [stepL, hE', hw]]
      iframe
      iapply (BigSepL2.bigSepL2_singleton (PROP := IProp GF)).2
      iapply cfgOwn_intro _ _ xs
      isplit
      · iexact Hcs
      isplit
      · iexact Hcp
      · iexact Hxs
    · -- a failed write: pending
      try wp_auto
      wp_apply wp_slice_make3 (V := Input) (W64 0) (c.pend'.len + W64 1) ⟨by word, by word⟩
        as %o0 ⟨Ho, Hocap, -⟩
      rw [List.replicate_zero]
      wp_apply wp_slice_literal (l := [x])
      isplitr
      · ipureintro; rfl
      iintro %lsl ⟨Hl1, _⟩
      wp_apply wp_slice_append $$ [$Ho $Hocap $Hl1] as %o1 ⟨Ho, Hocap, -⟩
      wp_apply +noauto wp_slice_append $$ [$Ho $Hocap $Hcp] as %o2 ⟨Ho, Hocap, -⟩
      rw [List.nil_append, List.singleton_append]
      ipersist Ho
      wp_auto
      wp_apply wp_slice_literal (l := [(⟨c.st', o2⟩ : mcfg)])
      isplitr
      · ipureintro; rfl
      iintro %lsl2 ⟨Hl2, _⟩
      wp_auto
      iapply HΦ
      rw [show stepL g xm ym = [⟨g.st, xm :: g.pend⟩] by simp [stepL, hE', hw]]
      iframe
      iapply (BigSepL2.bigSepL2_singleton (PROP := IProp GF)).2
      iapply cfgOwn_intro _ _ (x :: xs)
      isplit
      · iexact Hcs
      isplit
      · iexact Ho
      · iapply (BigSepL2.bigSepL2_cons (PROP := IProp GF)).2
        isplit
        · iexact Hin
        · iexact Hxs

end proof

end etcd_txnlin
end EtcdGrove
end Perennial

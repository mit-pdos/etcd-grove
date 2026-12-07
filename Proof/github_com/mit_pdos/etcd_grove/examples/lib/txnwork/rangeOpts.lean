/-
Lean-first (no Rocq counterpart).

The proof of `rangeOpts`: the range end's option, `WithSort` (its body inlined for a sort by key in ascending order, whose closure writes the `order` it captured: the resource `R`), `WithLimit`, `WithKeysOnly()`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.rangeOpts
public import Spec.go_etcd_io.etcd.client.v3.WithFromKey
public import Spec.go_etcd_io.etcd.client.v3.WithRange
public import Spec.go_etcd_io.etcd.client.v3.WithSort
public import Spec.go_etcd_io.etcd.client.v3.WithLimit
public import Spec.go_etcd_io.etcd.client.v3.WithKeysOnly

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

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

theorem rangeOpts.wp_proof (wp_WithFromKey : EtcdGrove.WithFromKey.spec (GF := GF) (hG := hG))
    (wp_WithRange : EtcdGrove.WithRange.spec (GF := GF) (hG := hG))
    (wp_WithSort : EtcdGrove.WithSort.spec (GF := GF) (hG := hG))
    (wp_WithLimit : EtcdGrove.WithLimit.spec (GF := GF) (hG := hG))
    (wp_WithKeysOnly : EtcdGrove.WithKeysOnly.spec (GF := GF) (hG := hG)) :
    rangeOpts.spec (GF := GF) (hG := hG) := by
  intro e o
  wp_start
  iapply wp_fupd
  wp_auto
  wp_apply wp_slice_literal (l := ([] : List GoFunc))
  isplitr
  · ipureintro; rfl
  iintro %s0 ⟨Hs0, Hc0⟩
  ihave Ho := optsOwn_nil _ $$ [$Hs0 $Hc0]
  (try wp_auto)
  wp_join iprop(∃ s, end_ptr ↦ e ∗ opts_ptr ↦ s ∗ optsOwn s (endOptsM e)) with [«end» opts Ho]
    as ⟨%s1, «end», opts, Ho⟩
  · rw [show endOptsM go!"\x00" = [] ++ [withFromKeyM] by unfold endOptsM fromKeyS; rw [if_pos (by decide)]; rfl]
    wp_apply wp_WithFromKey as %f #Hf
    wp_apply wp_slice_literal (l := [f])
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hl1, _⟩
    iunfold optsOwn at Ho
    icases Ho with ⟨%fs, Hs, Hc, Hl⟩
    wp_apply wp_slice_append $$ [$Hs $Hc $Hl1] as %s' ⟨Hs', Hc', -⟩
    (try wp_auto)
    wp_join_done
    iexists s'
    iframe opts «end»
    iapply optsOwn_snoc $$ [$Hs' $Hc' $Hl $Hf]
  · have hfk := Hif
    clear Hif
    (try wp_auto)
    wp_if_destruct
    · wp_join_done
      iexists _
      iframe opts «end»
      rw [show endOptsM [] = [] by unfold endOptsM fromKeyS; simp]
      iexact Ho
    · rw [show endOptsM e = [] ++ [withRangeM e] by
        unfold endOptsM fromKeyS; rw [if_neg (show ¬ e = [W8 0] from hfk), if_neg Hif]; rfl]
      wp_apply (wp_WithRange e) as %f #Hf
      wp_apply wp_slice_literal (l := [f])
      isplitr
      · ipureintro; rfl
      iintro %lsl ⟨Hl1, _⟩
      iunfold optsOwn at Ho
      icases Ho with ⟨%fs, Hs, Hc, Hl⟩
      wp_apply wp_slice_append $$ [$Hs $Hc $Hl1] as %s' ⟨Hs', Hc', -⟩
      (try wp_auto)
      wp_join_done
      iexists s'
      iframe opts «end»
      iapply optsOwn_snoc $$ [$Hs' $Hc' $Hl $Hf]
  wp_join (Q := fun v => iprop(∃ f : GoFunc, ⌜v = #f⌝ ∗ ∃ R : IProp GF, R ∗
      optSpecRes f (withSortM o.Target' o.Order') R))
    at (App (App (Val #(functions go_etcd_io.etcd.client.v3.WithSort [])) _) _)
  · by_cases hb : o.Target' = W64 0 ∧ o.Order' = W64 1
    · obtain ⟨ht, hor⟩ := hb
      rw [ht, hor]
      iapply wp_fupd
      wp_func_call
      wp_call
      simp only [go_etcd_io.etcd.client.v3.SortAscend, go_etcd_io.etcd.client.v3.SortByKey]
      (try wp_auto)
      ipersist target
      imodintro
      iexists _
      isplitr
      · ipureintro; rfl
      iexists iprop(∃ v : w64, order_ptr ↦ v ∗ ⌜v = W64 1 ∨ v = W64 0⌝)
      isplitl [order]
      · iexists W64 1
        iframe order
        ipureintro; left; rfl
      unfold optSpecRes
      imodintro
      iintro %opp %op %o
      wp_start as ⟨⟨%v, Hord, %Hv⟩, Hop, #Hat⟩
      iapply wp_fupd
      simp only [go_etcd_io.etcd.client.v3.SortAscend, go_etcd_io.etcd.client.v3.SortByKey,
        go_etcd_io.etcd.client.v3.SortNone]
      (try wp_auto)
      wp_if_destruct
      · (try wp_auto)
        ihave %Hnn := typedPointsto_not_null _ _ _ $$ «$r0»
        ipersist «$r0»
        imodintro
        iapply HΦ
        iframe Hop
        isplitl [Hord]
        · iexists W64 0
          iframe Hord
          ipureintro; right; rfl
        unfold opFullAt opAt OpFields
        icases Hat with ⟨⟨%Hf, #He⟩, #Hk, %Ht, #Hv, #Hs⟩
        simp only [withSortM]
        iframe #
        isplitl []
        · ipureintro; simp_all
        isplitl []
        · ipureintro; simp_all
        unfold opSortAt
        simp only [↓reduceIte, and_self]
        iexact «$r0»
      · have hv0 : v = W64 0 := by rcases Hv with h | h <;> simp_all
        subst hv0
        (try wp_auto)
        ihave %Hnn := typedPointsto_not_null _ _ _ $$ «$r0»
        ipersist «$r0»
        imodintro
        iapply HΦ
        iframe Hop
        isplitl [Hord]
        · iexists W64 0
          iframe Hord
          ipureintro; right; rfl
        unfold opFullAt opAt OpFields
        icases Hat with ⟨⟨%Hf, #He⟩, #Hk, %Ht, #Hv, #Hs⟩
        simp only [withSortM]
        iframe #
        isplitl []
        · ipureintro; simp_all
        isplitl []
        · ipureintro; simp_all
        unfold opSortAt
        simp only [↓reduceIte, and_self]
        iexact «$r0»
    · wp_apply wp_WithSort as %f #Hf
      · ipureintro; exact hb
      iexists f
      isplitr
      · ipureintro; rfl
      iexists iprop(True)
      isplitr
      · ipureintro; trivial
      iapply optSpec_res $$ Hf
  iintro ⟨%f, %Hv, %R, HR, #Hf⟩
  subst Hv
  ihave Ho := optsOwnR_of_own _ _ R $$ Ho
  wp_apply wp_slice_literal (l := [f])
  isplitr
  · ipureintro; rfl
  iintro %lsl ⟨Hl1, _⟩
  iunfold optsOwnR at Ho
  icases Ho with ⟨%fs, Hs, Hc, Hl⟩
  wp_apply wp_slice_append $$ [$Hs $Hc $Hl1] as %s' ⟨Hs', Hc', -⟩
  ihave Ho := optsOwnR_snoc $$ [$Hs' $Hc' $Hl $Hf]
  (try wp_auto)
  wp_join iprop(∃ s, o_ptr ↦ o ∗ opts_ptr ↦ s ∗ optsOwnR s (endOptsM e ++ [withSortM o.Target' o.Order'] ++ (if 0 < sint.Z o.Limit' then [withLimitM o.Limit'] else [])) R) with [o opts Ho]
    as ⟨%s3, o, opts, Ho⟩
  · rw [if_pos (by word)]
    wp_apply (wp_WithLimit o.Limit') as %f' #Hf'
    wp_apply wp_slice_literal (l := [f'])
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hl1, _⟩
    iunfold optsOwnR at Ho
    icases Ho with ⟨%fs, Hs, Hc, Hl⟩
    wp_apply wp_slice_append $$ [$Hs $Hc $Hl1] as %s' ⟨Hs', Hc', -⟩
    (try wp_auto)
    wp_join_done
    iexists s'
    iframe o opts
    ihave #Hf'' := optSpec_res _ _ R $$ Hf'
    iapply optsOwnR_snoc $$ [$Hs' $Hc' $Hl $Hf'']
  · iexists _
    iframe o opts
    rw [if_neg (by word), List.append_nil]
    iexact Ho
  wp_join iprop(∃ s, opts_ptr ↦ s ∗ optsOwnR s (rangeOptsM e o) R) at (if: _ then _ else _)
    with [opts Ho] as ⟨%s4, opts, Ho⟩
  unfold rangeOptsM
  cases hk : o.KeysOnly'
  · (try wp_auto)
    wp_join_done
    iexists _
    iframe opts
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
    iexact Ho
  · (try wp_auto)
    simp only [↓reduceIte]
    wp_apply wp_WithKeysOnly as %f' #Hf'
    wp_apply wp_slice_literal (l := [f'])
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hl1, _⟩
    iunfold optsOwnR at Ho
    icases Ho with ⟨%fs, Hs, Hc, Hl⟩
    wp_apply wp_slice_append $$ [$Hs $Hc $Hl1] as %s' ⟨Hs', Hc', -⟩
    (try wp_auto)
    wp_join_done
    iexists s'
    iframe opts
    ihave #Hf'' := optSpec_res _ _ R $$ Hf'
    iapply optsOwnR_snoc $$ [$Hs' $Hc' $Hl $Hf'']
  iunfold optsOwnR at Ho
  icases Ho with ⟨%fs, Hs, -, Hl⟩
  ipersist Hs
  (try wp_auto)
  imodintro
  iapply HΦ
  iexists R
  iframe HR
  iapply optsAtRes_of_own $$ [$Hs $Hl]

end proof

end etcd_txnlin
end EtcdGrove
end Perennial

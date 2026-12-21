/-
Lean-first (no Rocq counterpart).

The proof of `liveBugShape`: by the kind; a transaction's checks, then the loop over its two branches.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.liveBugShape
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.sortNoneLimit
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.topTx
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.tooManyOps
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.txHasRange
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.branchOk
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.etcdIntervals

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

theorem liveBugShape.wp_proof (wp_sortNoneLimit : sortNoneLimit.spec (GF := GF) (hG := hG))
    (wp_topTx : topTx.spec (GF := GF) (hG := hG)) (wp_tooManyOps : tooManyOps.spec (GF := GF) (hG := hG))
    (wp_txHasRange : txHasRange.spec (GF := GF) (hG := hG)) (wp_branchOk : branchOk.spec (GF := GF) (hG := hG))
    (wp_etcdIntervals : etcdIntervals.spec (GF := GF) (hG := hG)) :
    liveBugShape.spec (GF := GF) (hG := hG) := by
  intro x m
  wp_start as ⟨#Hin, %Hw⟩
  ihave %Hx := (show inOwn x m ⊢ ⌜x.Kind' = m.kind ∧ x.Opt' = m.opt⌝ from by
    iintro H; iunfold inOwn at H; icases H with ⟨%Hp, -⟩; ipureintro; exact ⟨Hp.1, Hp.2.2.2.2.2.1⟩) $$ Hin
  wp_auto
  wp_if_destruct
  · wp_apply wp_sortNoneLimit
    rw [show liveBugShapeL m = sortNoneLimitL x.Opt' by
      unfold liveBugShapeL; rw [if_pos (by rw [← Hx.1]; exact Hif), Hx.2]]
    iapply HΦ; itrivial
  have Hk0 := Hif
  clear Hif
  wp_if_destruct
  rotate_left
  · rw [show liveBugShapeL m = false by
      unfold liveBugShapeL; rw [if_neg (by rw [← Hx.1]; exact Hk0), if_pos (by rw [← Hx.1]; exact Hif)]]
    iapply HΦ; itrivial
  have hU : liveBugShapeL m = (if tooManyOpsL m (topTxL m) (W64 128) then false
      else if (topTxL m).thn.length + (topTxL m).els.length = 0 then true
      else if txHasRangeL m (topTxL m) sortNoneLimitL then true
      else [(topTxL m).thn, (topTxL m).els].any fun ops =>
        (etcdIntervalsL m (topTxL m).idx ops).2.2 && !(branchOkL m (topTxL m).idx ops).2) := by
    unfold liveBugShapeL
    rw [if_neg (by rw [← Hx.1]; exact Hk0), if_neg (by rw [← Hx.1]; exact fun h => h Hif)]
  rw [hU]
  clear hU Hif
  wp_apply wp_topTx x m $$ [] as %t #Ht
  · iexact Hin
  ihave Ht2 := Ht
  iunfold txOwn at Ht2
  icases Ht2 with ⟨#Hcm, #Hth, #He, %Hidx⟩
  ihave %Hlt := ownSlice_len $$ Hth
  ihave %Hle := ownSlice_len $$ He
  wp_apply wp_tooManyOps x m t (topTxL m) (W64 128) $$ []
  · isplit
    · iexact Hin
    · iexact Ht
  cases htm : tooManyOpsL m (topTxL m) (W64 128)
  rotate_left
  · wp_auto
    rw [if_pos rfl]
    iapply HΦ; itrivial
  rw [if_neg Bool.false_ne_true]
  wp_auto
  wp_if_destruct
  · rw [if_pos (by word)]
    iapply HΦ; itrivial
  rw [if_neg (by word)]
  clear Hif
  wp_apply wp_txHasRange x m t (topTxL m) (functions sortNoneLimit []) sortNoneLimitL $$ []
  · isplit
    · iexact Hin
    · isplit
      · iexact Ht
      · imodintro
        iintro %o %Φ' !> - HΦ'
        wp_apply wp_sortNoneLimit
        iapply HΦ'; itrivial
  cases hhr : txHasRangeL m (topTxL m) sortNoneLimitL
  rotate_left
  · wp_auto
    rw [if_pos rfl]
    iapply HΦ; itrivial
  rw [if_neg Bool.false_ne_true]
  wp_auto
  wp_apply wp_slice_literal (V := GoSlice) [t.then', t.els']
  isplitr
  · ipureintro; rfl
  iintro %ls ⟨Hls, -⟩
  irename : (in_ptr ↦ x : IProp GF) => Hx
  have h2 : (max (max (2 : Int) 0) 0) = 2 := by decide
  simp only [go.arrayLiteralSize, List.foldl, Int.reduceAdd, h2]
  wp_auto
  obtain ⟨g, hg⟩ : ∃ g : List TOp → Bool, g = fun ops =>
      (etcdIntervalsL m (topTxL m).idx ops).2.2 && !(branchOkL m (topTxL m).idx ops).2 := ⟨_, rfl⟩
  rw [← hg]
  ihave HI : (∃ (k : w64) (o0 : GoSlice),
      "i" ∷ i_ptr ↦ k ∗ "ops" ∷ ops_ptr ↦ o0 ∗
      "Hls" ∷ slice.mk ls (W64 2) (W64 2) ↦* [t.then', t.els'] ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ 2 ∧
        (([(topTxL m).thn, (topTxL m).els].take (sint.nat k)).any g) = false⌝ : IProp GF) $$ [i ops Hls]
  · iexists W64 0, _
    iframe
    ipureintro
    have h0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ 2 := by constructor <;> word
    exact ⟨h0.1, h0.2, rfl⟩
  wp_for HI
  wp_if_destruct
  · have hk2 : sint.Z k < 2 := by word
    ihave Hsl : (∃ (s : GoSlice) (l : List TOp), ⌜[t.then', t.els'][sint.nat k]? = some s ∧
        [(topTxL m).thn, (topTxL m).els][sint.nat k]? = some l⌝ ∗ s ↦*□ l : IProp GF) $$ []
    · have hk : sint.nat k = 0 ∨ sint.nat k = 1 := by word
      rcases hk with hk | hk
      · iexists t.then', (topTxL m).thn
        rw [hk]
        isplit
        · ipureintro; exact ⟨rfl, rfl⟩
        · iexact Hth
      · iexists t.els', (topTxL m).els
        rw [hk]
        isplit
        · ipureintro; exact ⟨rfl, rfl⟩
        · iexact He
    icases Hsl with ⟨%s, %l, %Hsl2, #Hsl⟩
    obtain ⟨Hs, Hl⟩ := Hsl2
    have Hb' : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z (W64 2) := ⟨Hk.1, by word⟩
    simp only [Hb', _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index _ (sint.Z k) [t.then', t.els'] _ s Hk.1 $$ [Hls] as Hls
    · iframe; ipureintro; exact Hs
    have hk1 : sint.nat (k + W64 1) = sint.nat k + 1 := by word
    have hk2' : 0 ≤ sint.Z (k + W64 1) ∧ sint.Z (k + W64 1) ≤ 2 := by constructor <;> word
    have hidx : -1 ≤ sint.Z t.idx' := by rw [Hidx.1]; exact Hidx.2
    wp_apply wp_branchOk x m t.idx' s l $$ [] as %w1 %sym ⟨-, %Hsym⟩
    · isplit
      · iexact Hin
      · isplit
        · ipureintro; exact ⟨Hw, hidx⟩
        · iexact Hsl
    wp_apply wp_etcdIntervals x m t.idx' s l $$ [] as %ps %w2 %real ⟨-, -, %Hreal⟩
    · isplit
      · iexact Hin
      · isplit
        · ipureintro; exact ⟨Hw, hidx⟩
        · iexact Hsl
    rw [Hidx.1] at Hsym Hreal
    have hgl : g l = (real && !sym) := by rw [hg, Hsym, Hreal]
    have hmem : l ∈ [(topTxL m).thn, (topTxL m).els] := List.mem_of_getElem? Hl
    have hcont : g l = false → ([(topTxL m).thn, (topTxL m).els].take (sint.nat (k + W64 1))).any g = false := by
      intro h
      rw [hk1, List.take_add_one, Hl, Option.toList_some, List.any_append, Hk.2.2]
      simp [h]
    have htrue : g l = true → [(topTxL m).thn, (topTxL m).els].any g = true := by
      intro h; rw [List.any_eq_true]; exact ⟨l, hmem, h⟩
    cases real <;> cases sym
    · wp_auto
      wp_for_post
      iframe
      iexists k + W64 1, s
      iframe
      ipureintro; exact ⟨hk2'.1, hk2'.2, hcont (by rw [hgl]; try rfl)⟩
    · wp_auto
      wp_for_post
      iframe
      iexists k + W64 1, s
      iframe
      ipureintro; exact ⟨hk2'.1, hk2'.2, hcont (by rw [hgl]; try rfl)⟩
    · wp_auto
      wp_for_post
      rw [htrue (by rw [hgl]; try rfl)]
      iapply HΦ; itrivial
    · wp_auto
      wp_for_post
      iframe
      iexists k + W64 1, s
      iframe
      ipureintro; exact ⟨hk2'.1, hk2'.2, hcont (by rw [hgl]; try rfl)⟩
  · have hk : sint.nat k = 2 := by word
    rw [hk] at Hk
    rw [show [(topTxL m).thn, (topTxL m).els].take 2 = [(topTxL m).thn, (topTxL m).els] from rfl] at Hk
    rw [Hk.2.2]
    iapply HΦ; itrivial

end proof

end etcd_txnlin
end EtcdGrove
end Perennial

/-
Lean-first (no Rocq counterpart).

The proof of `closure` (as `linkv`'s): the outer loop's invariant is `CloInv`; a configuration
not yet in `out` is added and its successors (`succAt`: `mstep` of a pending input, `removeAt`)
pushed.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.closure
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.addConfig
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.mstep
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.removeAt
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.CloLemmas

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

theorem closure.wp_proof (wp_addConfig : addConfig.spec (GF := GF) (hG := hG))
    (wp_mstep : mstep.spec (GF := GF) (hG := hG)) (wp_removeAt : removeAt.spec (GF := GF) (hG := hG)) :
    closure.spec (GF := GF) (hG := hG) := by
  intro s cs gs dq n m
  wp_start as ⟨Hs, #Hcs, %Hn, %Hb⟩
  ihave %Hl := ownSlice_len $$ Hs
  ihave %Hlen := BigSepL2.bigSepL2_length $$ Hcs
  wp_auto
  wp_apply wp_slice_literal (V := mcfg) (l := [])
  isplitr
  · ipureintro; rfl
  iintro %osl ⟨Ho, Hocap⟩
  wp_auto
  wp_apply wp_slice_literal (V := mcfg) (l := [])
  isplitr
  · ipureintro; rfl
  iintro %wsl ⟨Hw0, Hw0cap⟩
  wp_auto
  wp_apply wp_slice_append $$ [$Hw0 $Hw0cap $Hs] as %w ⟨Hw, Hwcap, Hs⟩
  rw [List.nil_append]
  ihave HI : (∃ (so sw : GoSlice) (ocs wcs : List mcfg) (ogs wgs : List GCfg),
      "out" ∷ out_ptr ↦ so ∗ "Ho" ∷ so ↦* ocs ∗ "Hocap" ∷ ownSliceCap mcfg so (DFrac.own 1) ∗
      "work" ∷ work_ptr ↦ sw ∗ "Hw" ∷ sw ↦* wcs ∗
      "Hwcap" ∷ ownSliceCap mcfg sw (DFrac.own 1) ∗
      "#Hocs" ∷ ([∗list] c;g ∈ ocs;ogs, cfgOwn c g) ∗
      "#Hwcs" ∷ ([∗list] c;g ∈ wcs;wgs, cfgOwn c g) ∗
      "%Hinv" ∷ ⌜CloInv gs n m ogs wgs ∧ CfgSorted ogs⌝ : IProp GF) $$ [out Ho Hocap work Hw Hwcap]
  · iexists (slice.mk osl (W64 (go.arrayLiteralSize [])) (W64 (go.arrayLiteralSize []))), w,
      [], cs, [], gs
    iframe
    isplitl []
    · iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).2
      iempintro
    isplitl []
    · iexact Hcs
    ipureintro; exact ⟨cloInv_init gs n m Hb, List.Pairwise.nil⟩
  wp_for HI
  obtain ⟨Hinv, Hsort⟩ := Hinv
  ihave %Hwl := ownSlice_len $$ Hw
  ihave %Hwlen := BigSepL2.bigSepL2_length $$ Hwcs
  ihave %Hol := ownSlice_len $$ Ho
  ihave %Holen := BigSepL2.bigSepL2_length $$ Hocs
  by_cases Hz : 0 < sint.Z sw.len
  case neg =>
    have Hz' : ¬ sint.Z (W64 0) < sint.Z sw.len := by
      have h0 : sint.Z (W64 0) = 0 := rfl
      rw [h0]; exact Hz
    simp only [decide_eq_false Hz', Bool.false_eq_true, ↓reduceIte]
    wp_pures
    ipersist Ho
    wp_auto
    have hw0 : wcs = [] := List.eq_nil_of_length_eq_zero (by word)
    have hg0 : wgs = [] := List.eq_nil_of_length_eq_zero (by rw [← Hwlen, hw0]; rfl)
    subst hg0
    obtain ⟨h1, h3⟩ := cloInv_done gs n m Hn ogs Hinv
    iapply HΦ
    iframe
    isplitl []
    · iexact Ho
    isplitl []
    · iexact Hocs
    ipureintro; exact ⟨h1, Hsort, h3⟩
  wp_if_destruct
  · have Hpos : 0 < sint.Z sw.len := by
      have h0 : sint.Z (W64 0) = 0 := rfl
      rw [h0] at Hif; exact Hif
    obtain ⟨wc, d, rfl⟩ : ∃ wc d, wcs = wc ++ [d] := by
      rcases List.eq_nil_or_concat wcs with h0 | ⟨wc, d, h0⟩
      · exfalso; subst h0; simp only [List.length_nil] at Hwl; word
      · exact ⟨wc, d, by rw [h0, List.concat_eq_append]⟩
    obtain ⟨wg, h, rfl⟩ : ∃ wg h, wgs = wg ++ [h] := by
      rcases List.eq_nil_or_concat wgs with h0 | ⟨wg, h, h0⟩
      · exfalso; subst h0; simp at Hwlen
      · exact ⟨wg, h, by rw [h0, List.concat_eq_append]⟩
    simp only [List.length_append, List.length_singleton] at Hwl Hwlen
    icases (BigSepL2.bigSepL2_snoc (Φ := fun _ c g => cfgOwn (GF := GF) c g)).1 $$ Hwcs
      with ⟨#Hwc, #Hd⟩
    ihave %Hcw := ownSliceCap_wf $$ Hwcap
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word⟩)]
    wp_apply wp_load_slice_index sw (sint.Z (sw.len - W64 1)) (wc ++ [d]) _ d (by word) $$ [Hw]
      as Hw
    · iframe; ipureintro
      rw [show (sint.Z (sw.len - W64 1)).toNat = wc.length by word]; simp
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by word⟩)]
    icases ownSlice_slice_with_cap (W64 0) (sw.len - W64 1) sw (wc ++ [d])
      ⟨by word, by word, by word⟩ $$ [$Hw $Hwcap] with ⟨-, Hw, Hwcap⟩
    rw [show subslice (sint.nat (W64 0)) (sint.nat (sw.len - W64 1)) (wc ++ [d]) = wc by
      rw [show sint.nat (sw.len - W64 1) = wc.length by word, show sint.nat (W64 0) = 0 from rfl]
      simp [subslice]]
    wp_auto
    wp_apply wp_addConfig so ocs ogs d h $$ [$Ho $Hocap $Hocs $Hd] as %so' %ocs' ⟨Ho, Hocap, #Hocs'⟩
    · ipureintro; exact Hsort
    ihave %Hol' := ownSlice_len $$ Ho
    ihave %Holen' := BigSepL2.bigSepL2_length $$ Hocs'
    rw [length_addConfigL] at Holen'
    by_cases hm : h ∈ ogs
    · -- already in `out`: dropped
      rw [if_pos hm] at Holen'
      have hlen : so'.len = so.len := by word
      rw [show addConfigL ogs h = ogs from if_pos hm, decide_eq_true hlen]
      wp_auto
      wp_for_post
      iframe
      iexists so', (slice.slice sw mcfg (W64 0) (sw.len - W64 1)), ocs', wc, ogs, wg
      iframe
      isplitl []
      · iexact Hocs'
      isplitl []
      · iexact Hwc
      ipureintro; exact ⟨cloInv_skip gs n m ogs wg h Hinv hm, Hsort⟩
    · rw [if_neg hm] at Holen'
      have hlen : so'.len ≠ so.len := by intro he; rw [he] at Hol'; word
      rw [decide_eq_false hlen]
      have Hhb : Bounded n h := (Hinv.1 h (by simp)).2
      iunfold cfgOwn at Hd
      icases Hd with ⟨#Hds, %xs, #Hdp, #Hxs⟩
      ihave %Hpl := ownSlice_len $$ Hdp
      ihave %Hxl := BigSepL2.bigSepL2_length $$ Hxs
      wp_auto
      rename_i iu_ptr
      irename : (iu_ptr ↦ zero_val w64 : IProp GF) => Hiu
      ihave HJ : (∃ (j iv : w64) (e0 : Input) (sw' : GoSlice) (ncs : List mcfg),
          "i" ∷ i_ptr ↦ j ∗ "Hiu" ∷ iu_ptr ↦ iv ∗ "w" ∷ w_ptr ↦ e0 ∗
          "work" ∷ work_ptr ↦ sw' ∗ "Hw" ∷ sw' ↦* (wc ++ ncs) ∗
          "Hwcap" ∷ ownSliceCap mcfg sw' (DFrac.own 1) ∗
          "#Hn" ∷ ([∗list] c;g ∈ ncs;succsB h (sint.nat j) m, cfgOwn c g) ∗
          "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z d.pend'.len⌝ : IProp GF)
        $$ [i Hiu w work Hw Hwcap]
      · iexists W64 0, _, _, _, []
        rw [List.append_nil, show sint.nat (W64 0) = 0 from rfl]
        iframe
        isplitl []
        · rw [succsB_zero]
          iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).2
          iempintro
        ipureintro; word
      wp_for HJ
      wp_if_destruct
      · have Hb' : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z d.pend'.len := ⟨Hj.1, Hif⟩
        simp only [Hb', _root_.and_self, ↓reduceIte]
        list_elem xs (sint.nat j) as w
        list_elem h.pend (sint.nat j) as x
        wp_apply wp_load_slice_index d.pend' (sint.Z j) xs DFrac.discard w Hj.1 $$ [Hdp] as _
        · isplit
          · iexact Hdp
          · ipureintro; exact Hw_lookup
        ihave #Hwin := BigSepL2.bigSepL2_lookup (Φ := fun _ (a : Input) (b : InM) => inOwn (GF := GF) a b)
          Hw_lookup Hx_lookup $$ Hxs
        have hxw : WorkIn x := Hhb.2.1 x (List.mem_of_getElem? Hx_lookup)
        wp_apply wp_mstep w x d.st' h.st $$ [] as %nk %o ⟨#Hnk, -⟩
        · isplit
          · iexact Hwin
          isplit
          · ipureintro; exact hxw
          isplit
          · iexact Hds
          · ipureintro; exact Hhb.1
        have hsucc : succAt h (sint.nat j) = ⟨(mstepL x h.st).1, removeAtL h.pend (sint.nat j)⟩ := by
          have hx : pendAt h (sint.nat j) = x := by
            rw [pendAt_eq h _ (by word)]
            exact Option.some.inj ((List.getElem?_eq_getElem (by word)).symm.trans Hx_lookup)
          simp only [succAt, hx]
        ihave #Hnk2 := Hnk
        iunfold storeOwn at Hnk2
        icases Hnk2 with ⟨-, %Hrev⟩
        have hR : RevLe m (absCfg (succAt h (sint.nat j))) ↔ sint.Z nk.rev' ≤ sint.Z m := by
          rw [hsucc, Hrev]; rfl
        wp_if_destruct
        · wp_apply wp_removeAt d.pend' xs h.pend j $$ [] as %np ⟨%ys, #Hnp, #Hys⟩
          · isplit
            · iexact Hdp
            isplit
            · iexact Hxs
            · ipureintro; exact ⟨Hb'.1, by word⟩
          wp_apply wp_slice_literal (l := [(⟨nk, np⟩ : mcfg)])
          isplitr
          · ipureintro; rfl
          iintro %lsl ⟨Hl1, _⟩
          wp_apply wp_slice_append $$ [$Hw $Hwcap $Hl1] as %sw'' ⟨Hw, Hwcap, -⟩
          wp_for_post
          iframe
          iexists j + W64 1, _, _, sw'', ncs ++ [⟨nk, np⟩]
          rw [List.append_assoc]
          iframe
          rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word, succsB_succ,
            if_pos (hR.2 Hif), hsucc]
          isplitl []
          · iapply (BigSepL2.bigSepL2_snoc (Φ := fun _ c g => cfgOwn (GF := GF) c g)).2
            isplit
            · iexact Hn
            · iunfold cfgOwn
              isplit
              · dsimp only [mstepL]; iexact Hnk
              · iexists ys
                isplit
                · iexact Hnp
                · iexact Hys
          ipureintro; word
        · wp_for_post
          iframe
          iexists j + W64 1, _, _, sw', ncs
          iframe
          rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word, succsB_succ,
            if_neg (fun h' => Hif (hR.1 h')), List.append_nil]
          isplitl []
          · iexact Hn
          ipureintro; word
      · -- the inner loop's end: `h` is in `out`, its successors in `work`
        have hj : sint.nat j = h.pend.length := by word
        rw [hj]
        wp_for_post
        iframe
        iexists so', sw', ocs', wc ++ ncs, addConfigL ogs h, wg ++ succsB h h.pend.length m
        iframe
        isplitl []
        · iexact Hocs'
        isplitl []
        · iapply (BigSepL2.bigSepL2_append
            (Φ := fun _ (c : mcfg) (g : GCfg) => cfgOwn (GF := GF) c g)
            (Or.inl (by omega))).2
          isplit
          · iexact Hwc
          · iexact Hn
        ipureintro
        refine ⟨cloInv_congr gs n m _ _ _ (fun g' => ?_) (cloInv_add gs n m (by omega) ogs wg h Hinv hm),
          sorted_addConfigL ogs h Hsort⟩
        simp only [mem_addConfigL, List.mem_append, List.mem_singleton]
  · exfalso
    have h0 : sint.Z (W64 0) = 0 := rfl
    rw [h0] at Hif; exact Hif Hz

end proof

end etcd_txnlin
end EtcdGrove
end Perennial

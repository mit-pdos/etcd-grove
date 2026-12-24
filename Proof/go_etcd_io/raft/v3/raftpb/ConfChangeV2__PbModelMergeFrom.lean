/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/ConfChangeV2__PbModelMergeFrom.lean`: a nil source returns at
once; otherwise `Transition` is copied into a fresh cell if set; each source change (frozen, `ccsPtsC` at
`discard`) is merged into a fresh `ConfChangeSingle{}` (`ConfChangeSingle.PbModelMergeFrom`, from
`ccsDecSt_zero`) and appended to the destination's changes (the loop's invariant: the destination's
decoding state with the changes done appended); `Context` is copied into a fresh non-nil slice if set;
a non-empty source's unknown fields are appended: `cc2MergeC`. As `ConfChange`'s.
-/
module

public import Proof.AbstractBullets
public import Spec.go_etcd_io.raft.v3.raftpb.ConfChangeV2__PbModelMergeFrom
public import Spec.go_etcd_io.raft.v3.raftpb.ConfChangeSingle__PbModelMergeFrom
public import Proof.go_etcd_io.raft.v3.PbEncLoop

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -10.4% of this module's CPU (2026-12-24; notes/STATUS.md, "Build performance (2026-12-24)").
set_option abstractBullets 20

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

set_option goose.wp.extras true

set_option maxHeartbeats 4000000 in
theorem raftpb.ConfChangeV2.PbModelMergeFrom.wp_proof
    (wp_MergeS : raftpb.ConfChangeSingle.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    raftpb.ConfChangeV2.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src dq cs
  wp_start as ⟨Hst, Hsrc⟩
  iunfold cc2DecSt at Hst
  icases Hst with ⟨%v, %lsd, Hl, Ht, Hdch, Hdchc, Hdchs, Hd, Hu, Hucap⟩
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  wp_auto
  wp_if_destruct
  · exfalso; exact Hlnn rfl
  icases Hsrc with (%Hsn | Hm)
  · subst Hsn
    wp_auto
    iapply HΦ
    simp only [ite_true]
    isplitl
    · unfold cc2DecSt
      iexists v, lsd
      iframe
    · ileft; ipureintro; trivial
  iunfold cc2PtsC at Hm
  icases Hm with ⟨%pt, %sc, %ls, %csl, %Hsnn, HT, #HTc, HS, Hs, #Hch, HC, #HCc, #Hpb⟩
  ihave #Hpb0 := Hpb
  iunfold pbMsg at Hpb0
  icases Hpb0 with ⟨#Hinv, ⟨%us, #HU, #HUs⟩, %Huf⟩
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hch
  ihave %Hsl := ownSlice_len _ _ _ $$ Hs
  simp only [decide_eq_false Hsnn]
  wp_auto
  rcases cs with ⟨tr, chs, ctx, u⟩
  simp only at Huf Hll ⊢
  -- `Transition`
  rcases htr : tr with _ | t
  all_goals ihave #HTc' := HTc
  all_goals (iunfold optCell at HTc'; try simp only)
  all_goals first
    | (icases HTc' with %Hpt; subst Hpt; wp_auto)
    | (ihave %Hpt := typedPointsto_not_null pt _ _ $$ HTc'
       simp only [decide_eq_false Hpt, Bool.not_false]
       wp_auto)
  -- the changes
  all_goals
    ihave HI : (∃ (j : Nat) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "e" ∷ e_ptr ↦ ev ∗
        "Hs" ∷ sc ↦*{dq} ls ∗ "%Hj" ∷ ⌜j ≤ chs.length⌝ ∗
        "Hst" ∷ cc2DecSt l (cc2MergeC c ⟨tr, chs.take j, none, []⟩) : IProp GF)
        $$ [-HΦ m src HT HS HC]
    · iexists 0, _
      iframe
      isplitr
      · ipureintro; omega
      unfold cc2DecSt
      iexists _, lsd
      subst htr
      simp only [cc2MergeC, List.take_zero, List.map_nil, List.append_nil, Option.none_or,
        Option.some_or, PbDec.cellOwn]
      iframe
    wp_for HI
    by_cases hj : j < chs.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j sc.len Hsl.2 (by omega)
      simp only [decide_eq_true hc]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨x, hx⟩ : ∃ x, ls[j]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨ch, hch⟩ : ∃ ch, chs[j]? = some ch := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => ccsPtsC (GF := GF) a DFrac.discard b) hx
        hch $$ Hch
      wp_apply (wp_load_slice_index (V := Loc) sc (sint.Z (W64 (j : Int))) ls dq x h0) $$ [Hs] as Hs
      · iframe; ipureintro; rw [hsj]; exact hx
      try wp_auto
      ihave %Hxnn : ⌜x ≠ null⌝ $$ [Hx]
      · iunfold ccsPtsC at Hx
        icases Hx with ⟨%p1, %p2, %Hn, -⟩
        ipureintro; exact Hn
      ihave Hcs : ccsDecSt «$r0_ptr» ccsEmpty $$ [«$r0»]
      · iapply ccsDecSt_zero; iexact «$r0»
      wp_apply (wp_MergeS «$r0_ptr» ccsEmpty x DFrac.discard ch) $$ [Hcs] as ⟨Hcs, -⟩
      · iframe; iright; iexact Hx
      rw [ite_eq_right_of_eq_false _ _ (eq_false Hxnn)]
      iunfold cc2DecSt at Hst
      icases Hst with ⟨%v1, %ls1, Hl, Ht, Hdch, Hdchc, Hdchs, Hd, Hu, Hucap⟩
      ihave %Hls1 := BigSepL2.bigSepL2_length $$ Hdchs
      wp_auto
      wp_apply (wp_slice_literal (V := Loc) [«$r0_ptr»])
      isplitr
      · ipureintro; rfl
      iintro %sl2 ⟨Hsl2, -⟩
      wp_auto
      wp_apply wp_slice_append $$ [$Hdch $Hdchc $Hsl2] as %s' ⟨Hdch, Hdchc, -⟩
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), x
      rw [hw]
      iframe
      isplitr
      · ipureintro; exact hj
      have hm : (cc2MergeC c ⟨tr, chs.take (j + 1), none, []⟩).changes =
          (cc2MergeC c ⟨tr, chs.take j, none, []⟩).changes ++ [ccsMergeC ccsEmpty ch] := by
        simp only [cc2MergeC, List.take_add_one, hch, Option.toList_some, List.map_append,
          List.map_cons, List.map_nil, List.append_assoc]
      ihave Hdchs := (BigSepL2.bigSepL2_snoc (Φ := fun _ q ch => ccsDecSt (GF := GF) q ch)).2 $$
        [$Hdchs $Hcs]
      unfold cc2DecSt
      iexists _, (ls1 ++ [«$r0_ptr»])
      rw [hm]
      simp only [cc2MergeC]
      iframe
    · have hc := rangeIdx_end j sc.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = chs.length := by omega
      subst hjl
      rw [List.take_length]
      iunfold cc2DecSt at Hst
      icases Hst with ⟨%v, %lsd, Hl, Ht, Hdch, Hdchc, Hdchs, Hd, Hu, Hucap⟩
      try wp_auto
      -- `Context`
      rcases ctx with _ | d
      all_goals ihave #HCc' := HCc
      all_goals (iunfold bytesC at HCc'; try simp only)
      all_goals first
        | (icases HCc' with %Hcs; subst Hcs; wp_auto)
        | (icases HCc' with ⟨%Hcs, #Hcsb⟩
           simp only [decide_eq_false Hcs, Bool.not_false]
           wp_auto
           wp_apply (wp_slice_literal_nonnull (V := w8) [])
           isplitr
           · ipureintro; rfl
           iintro %p %Hp ⟨Hsl, Hslc⟩
           wp_auto
           ihave %Hdl := ownSlice_len _ _ _ $$ Hcsb
           rcases Classical.em (d = []) with hb | hb
           all_goals first
             | (subst hb
                have hdl0 : csl.len = W64 0 := by simp at Hdl; word
                have hsz : (W64 (go.arrayLiteralSize ([] : List keyed_element)) : w64) = W64 0 := rfl
                rw [hsz] at *
                wp_bind
                iapply (wp_slice_append_fits (V := w8) (slice.mk p (W64 0) (W64 0)) csl _
                  ⟨show 0 ≤ sint.Z (W64 0) by decide, by rw [hdl0]; decide⟩
                  (by rw [hdl0]; show sint.Z (W64 0) + sint.Z (W64 0) ≤ sint.Z (W64 0); decide))
                wp_apply (wp_slice_copy_of_len_zero (V := w8) _ csl hdl0)
                isplitr
                · ipureintro; exact isPanic_intoVal _
                imodintro
                wp_auto
                rw [hdl0]
                have hptr : (slice.slice (slice.mk p (W64 0) (W64 0)) w8 (W64 0) (W64 0 + W64 0)).ptr = p := by
                  simp only [slice.slice, sliceIndexRef]
                  rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]
                have hSl : (slice.slice (slice.mk p (W64 0) (W64 0)) w8 (W64 0) (W64 0 + W64 0)).len = W64 0 := by
                  simp only [slice.slice]; decide
                have hSc : (slice.slice (slice.mk p (W64 0) (W64 0)) w8 (W64 0) (W64 0 + W64 0)).cap = W64 0 := by
                  simp only [slice.slice]; decide
                have hdnn : slice.slice (slice.mk p (W64 0) (W64 0)) w8 (W64 0) (W64 0 + W64 0) ≠ slice.nil := by
                  intro e; apply Hp; rw [← hptr, e]; rfl
                ihave Hd' : (slice.slice (slice.mk p (W64 0) (W64 0)) w8 (W64 0) (W64 0 + W64 0) ↦* ([] : List w8))
                  $$ []
                · iapply ownSlice_empty (V := w8) (DFrac.own 1) _ (by rw [hSl]; rfl) (by rw [hSc]; decide)
                  rw [hptr]
                  iapply array_empty _ _ Hp
                ihave Hdcap : ownSliceCap w8 (slice.slice (slice.mk p (W64 0) (W64 0)) w8 (W64 0) (W64 0 + W64 0))
                  (DFrac.own 1) $$ []
                · iapply ownSliceCap_empty (V := w8) _ (by rw [hSl, hSc]) (by rw [hSl]; decide))
             | (wp_apply wp_slice_append $$ [$Hsl $Hslc $Hcsb] as %d' ⟨Hd', Hdcap, -⟩
                ihave %Hdl' := ownSlice_len _ _ _ $$ Hd'
                have hdnn : d' ≠ slice.nil := by
                  intro e; apply hb
                  apply List.eq_nil_of_length_eq_zero
                  have h1 := Hdl'.1
                  rw [e, List.nil_append] at h1
                  rw [h1]; rfl))
      -- the unknown fields
      all_goals (ihave %Hul := ownSlice_len _ _ _ $$ HUs)
      all_goals wp_if_destruct
      all_goals first
        | (wp_apply wp_slice_append $$ [$Hu $Hucap $HUs] as %u' ⟨Hu, Hucap, -⟩)
        | (have hu0 : u = [] := by
             apply List.eq_nil_of_length_eq_zero; rw [Hul.1]; word
           subst hu0)
      -- the merged conf change, the source given back
      all_goals
        subst htr
        iapply HΦ
        rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn)]
        isplitr [HT HS Hs HC]
        · unfold cc2DecSt
          iexists _, lsd
          iframe Hl
          simp only [cc2MergeC, Option.some_or, Option.none_or, PbDec.cellOwn, PbDec.bytesOwn,
            List.append_nil] at *
          all_goals (try iframe)
          all_goals (try (ipureintro; assumption))
        · iright
          iapply (cc2PtsC_fold src dq (⟨_, chs, _, _⟩ : CC2C) _ sc ls _ Hsnn) $$ HT HTc HS Hs Hch HC HCc Hpb

end proof

end EtcdGrove
end Perennial

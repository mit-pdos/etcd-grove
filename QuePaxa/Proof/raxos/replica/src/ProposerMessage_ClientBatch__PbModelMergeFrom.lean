/-
The proof of `QuePaxa/Spec/raxos/replica/src/ProposerMessage_ClientBatch__PbModelMergeFrom.lean`
(`LeaseLeasesResponse`'s without its `Header`): a range loop over `src`'s `Messages`:
each element cloned (a new `ProposerMessage_ClientBatch_SingleMessage{}`, `ProposerMessage_ClientBatch_SingleMessage`'s `PbModelMergeFrom` of it: `qpPmSingleMergeC_empty`) and
appended; then `src`'s unknown fields appended; `qpPmBatchMergeC`.
-/
module

public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_ClientBatch__PbModelMergeFrom
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage__PbModelMergeFrom
public import Proof.go_etcd_io.raft.v3.PbEncLoop
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode EtcdPb QpxPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.replica.src.Assumptions]

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
/-- The content while the elements are appended: `c` with the first `j` of `src`'s elements. -/
def qpPmBatchMergeAt (c cs : QpPmBatchC) (j : Nat) : QpPmBatchC :=
  ⟨(qpPmBatchMergeC c cs).sender, c.msgs ++ cs.msgs.take j, c.id, c.uf⟩

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem QpxProposerMessage_ClientBatch.PbModelMergeFrom.wp_proof
    (wp_SlotMerge : QpxProposerMessage_ClientBatch_SingleMessage.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    QpxProposerMessage_ClientBatch.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src cs
  wp_start as ⟨Hst, Hsrc⟩
  iunfold qpPmBatchDecSt at Hst
  icases Hst with ⟨%v, Hl, %Hs, Hks, Hu, Hucap⟩
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  wp_auto
  wp_if_destruct
  · exfalso; exact Hlnn rfl
  icases Hsrc with (%Hsn | #Hro)
  · subst Hsn
    wp_auto
    iapply HΦ
    simp only [ite_true]
    unfold qpPmBatchDecSt
    iexists v
    iframe
    ipureintro; exact Hs
  iunfold qpPmBatchRoC at Hro
  icases Hro with ⟨%Hsnn, #Hsubs, #Hpb, %Huf⟩
  iunfold qpPmBatchSubs at Hsubs
  icases Hsubs with ⟨%sss, %sps, #HsSe, #HsId, #HsP, #HsS, #Hsk⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hssl := ownSlice_len _ _ _ $$ HsS
  ihave %Hsll := BigSepL2.bigSepL2_length $$ Hsk
  simp only [decide_eq_false Hsnn]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  obtain ⟨rcs, hrcs⟩ : ∃ rcs, rcs = cs := ⟨cs, rfl⟩
  rcases cs with ⟨sx, sks, se, u⟩
  rcases c with ⟨cx, cks, ce, cu⟩
  try simp only at Hul Huf Hsll Hs ⊢
  all_goals try wp_auto
  -- `Sender`
  wp_if_destruct
  all_goals try wp_auto
  -- the content so far
  all_goals
    ihave Hst : qpPmBatchDecSt (GF := GF) l (qpPmBatchMergeAt rc rcs 0) $$ [Hl Hks Hu Hucap]
    · subst hrc hrcs
      unfold qpPmBatchDecSt qpPmBatchMergeAt qpPmBatchMergeC
      iexists _
      iframe Hl
      simp only [List.take_zero, List.append_nil]
      iframe
      try (ipureintro; first | rfl | simp_all)
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "e" ∷ e_ptr ↦ ev ∗
        "Hst" ∷ qpPmBatchDecSt (GF := GF) l (qpPmBatchMergeAt rc rcs j) ∗
        "%Hj" ∷ ⌜j ≤ sks.length⌝ : IProp GF) $$ [i e Hst]
    · iexists 0, _
      iframe
      ipureintro; omega
    wp_for HI
    by_cases hj : j < sks.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j sss.len Hssl.2 (by omega)
      try simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, sps[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, sks[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => qpPmSingleRoC (GF := GF) a b) hp hen $$ Hsk
      ihave %Hpn : ⌜p ≠ null⌝ $$ [Hx]
      · iunfold qpPmSingleRoC at Hx; icases Hx with ⟨%H, -⟩; ipureintro; exact H
      wp_apply (wp_load_slice_index (V := Loc) sss (sint.Z (W64 (j : Int))) sps DFrac.discard p h0) as -
      · isplitr
        · iexact HsS
        ipureintro; rw [hsj]; exact hp
      try wp_auto
      ihave Hcs : qpPmSingleDecSt (GF := GF) «$r0_ptr» qpPmSingleEmpty $$ [«$r0»]
      · unfold qpPmSingleDecSt
        iexists _
        iframe «$r0»
        simp only [qpPmSingleEmpty]
        isplitr
        · ipureintro; rfl
        isplitr
        · iapply ownSlice_nil
        · iapply ownSliceCap_nil
      try wp_auto
      wp_apply (wp_SlotMerge «$r0_ptr» qpPmSingleEmpty p en) $$ [Hcs] as Hcs
      · iframe Hcs; iright; iexact Hx
      rw [ite_eq_right_of_eq_false _ _ (eq_false Hpn), qpPmSingleMergeC_empty]
      try wp_auto
      iunfold qpPmBatchDecSt at Hst
      icases Hst with ⟨%v1, Hl, %Hs1, ⟨%ps, Hps, Hpscap, Hbig⟩, Hu, Hucap⟩
      try wp_auto
      wp_apply (wp_slice_literal_nonnull (V := Loc) [«$r0_ptr»])
      isplitr
      · ipureintro; rfl
      iintro %pl %Hpl ⟨Hsl, Hslc⟩
      wp_auto
      wp_apply wp_slice_append $$ [$Hps $Hpscap $Hsl] as %ns ⟨Hps, Hpscap, -⟩
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), p
      rw [hw]
      iframe
      have hrk : rcs.msgs = sks := by subst hrcs; rfl
      isplitl
      · unfold qpPmBatchDecSt
        iexists _
        iframe Hl
        simp only [qpPmBatchMergeAt]
        iframe Hu Hucap
        isplitr
        · ipureintro; exact Hs1
        iexists (ps ++ [«$r0_ptr»])
        iframe Hps Hpscap
        rw [hrk, List.take_add_one, hen]
        simp only [Option.toList_some, ← List.append_assoc]
        iapply BigSepL2.bigSepL2_snoc.2
        iframe
      ipureintro; omega
    · have hc := rangeIdx_end j sss.len Hssl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = sks.length := by omega
      subst hjl
      iunfold qpPmBatchDecSt at Hst
      icases Hst with ⟨%v1, Hl, %Hs1, Hks, Hu, Hucap⟩
      try wp_auto
      -- `Id`
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
      wp_if_destruct
      all_goals try wp_auto
      -- the unknown fields
      all_goals wp_if_destruct
      all_goals first
        | (wp_apply wp_slice_append $$ [$Hu $Hucap $HUs] as %u' ⟨Hu, Hucap, -⟩)
        | (have hu0 : u = [] := by
             apply List.eq_nil_of_length_eq_zero; rw [Hul.1]; word
           subst hu0)
      all_goals
        try wp_auto
        iapply HΦ
        rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn)]
        subst hrc hrcs
        unfold qpPmBatchDecSt
        iexists _
        iframe Hl
        simp only [qpPmBatchMergeAt, qpPmBatchMergeC, List.take_length, List.append_nil] at Hs1 ⊢
        first
          | (have hne : ¬ se = [] := by
               have : se.length ≠ 0 := by have := ‹sint.Z (W64 0) < sint.Z (W64 ↑se.length)›; word
               intro h; rw [h] at this; exact this rfl
             simp only [hne, ↓reduceIte])
          | (have he : se = [] := by
               have : se.length = 0 := by have := ‹¬sint.Z (W64 0) < sint.Z (W64 ↑se.length)›; word
               exact List.eq_nil_of_length_eq_zero this
             simp only [he, ↓reduceIte])
        iframe
        try (ipureintro; simp_all)

end proof

end EtcdGrove
end Perennial

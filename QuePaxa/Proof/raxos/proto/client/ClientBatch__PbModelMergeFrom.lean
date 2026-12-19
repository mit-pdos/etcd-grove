/-
The proof of `QuePaxa/Spec/raxos/proto/client/ClientBatch__PbModelMergeFrom.lean`: the source's frozen sender
copied if non-zero; each frozen message merged into a new one (`ClientBatch_SingleMessage.PbModelMergeFrom`),
appended (the loop keeps the batch merged with the source's first `j` messages, as `ConfChangeV2`'s,
`ConfChangeV2__PbModelMergeFrom.lean`); the id copied if non-empty; the unknown fields appended.
-/
module

public import QuePaxa.Spec.raxos.proto.client.ClientBatch__PbModelMergeFrom
public import QuePaxa.Spec.raxos.proto.client.ClientBatch_SingleMessage__PbModelMergeFrom
public import Proof.go_etcd_io.raft.v3.PbEncLoop
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Perennial.raxos.msg Perennial.EtcdGrove

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.proto.client.Assumptions]

theorem cbMergeC_take_succ (c : CbC) (se : w64) (tms : List CbSingleC) (j : Nat) (s : CbSingleC)
    (h : tms[j]? = some s) :
    (cbMergeC c ⟨se, tms.take (j + 1), [], []⟩) =
      { cbMergeC c ⟨se, tms.take j, [], []⟩ with
        msgs := (cbMergeC c ⟨se, tms.take j, [], []⟩).msgs ++ [s] } := by
  simp [cbMergeC, List.take_add_one, h]

set_option goose.wp.extras true

set_option maxHeartbeats 8000000 in
theorem raxos.proto.client.ClientBatch.PbModelMergeFrom.wp_proof
    (wp_MergeS : raxos.proto.client.ClientBatch_SingleMessage.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    raxos.proto.client.ClientBatch.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l src c t
  wp_start as ⟨Hst, #Hro⟩
  iunfold cbDecSt at Hst
  icases Hst with ⟨%v, %ps, Hl, %Hv, Hms, Hmscap, Hss, Hu, Hucap⟩
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  iunfold cbRoC at Hro
  icases Hro with ⟨%sms, %sps, %Hsnn, #HS, #HM, #HMs, #Hsss, #HI, #Hpb, %Hlv, #Hpkg⟩
  iunfold cbHidden at Hpb
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hsss
  ihave %Hsl := ownSlice_len _ _ _ $$ HMs
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  (try wp_auto)
  wp_if_destruct
  · exfalso; exact Hlnn rfl
  simp only [decide_eq_false Hsnn]
  (try wp_auto)
  rcases t with ⟨tse, tms, tid, tu⟩
  simp only at Hll Hul Hlv ⊢
  -- `Sender`
  wp_if_destruct
  · (try wp_auto)
    ihave Hst : cbDecSt (GF := GF) l (cbMergeC c ⟨W64 0, tms.take 0, [], []⟩) $$ [Hl Hms Hmscap Hss Hu Hucap]
    · unfold cbDecSt
      iexists _, ps
      iframe Hl
      simp only [cbMergeC, List.take_zero, List.append_nil, ↓reduceIte]
      iframe
      ipureintro
      refine ⟨?_, Hv.2.1, Hv.2.2⟩
      first
        | (simp only [show (W64 0 : w64) = 0 from rfl, ↓reduceIte]; exact Hv.1)
        | (rw [if_neg (by intro h; exact Hif (by rw [h]; rfl))])
    ihave HI : (∃ (j : Nat) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "e" ∷ e_ptr ↦ ev ∗ "%Hj" ∷ ⌜j ≤ tms.length⌝ ∗
        "Hst" ∷ cbDecSt l (cbMergeC c ⟨W64 0, tms.take j, [], []⟩) : IProp GF) $$ [i e Hst]
    · iexists 0, _
      iframe
      ipureintro; omega
    wp_for HI
    by_cases hj : j < tms.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j sms.len Hsl.2 (by omega)
      simp only [decide_eq_true hc]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨x, hx⟩ : ∃ x, sps[j]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨s, hs⟩ : ∃ s, tms[j]? = some s := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ s p => cbSingleRoC (GF := GF) p s) hs hx $$ Hsss
      wp_apply (wp_load_slice_index (V := Loc) sms (sint.Z (W64 (j : Int))) sps DFrac.discard x h0) $$ [] as -
      · iframe HMs; ipureintro; rw [hsj]; exact hx
      try wp_auto
      ihave He := cbSingleDecSt_empty (GF := GF) «$r0_ptr» _ rfl rfl (stateOk_zero _) $$ «$r0»
      wp_apply (wp_MergeS «$r0_ptr» x cbSingleEmpty s) $$ [$He $Hx] as He
      rw [cbSingleMergeC_empty]
      iunfold cbDecSt at Hst
      icases Hst with ⟨%v1, %ps1, Hl, %Hv1, Hms, Hmscap, Hss, Hu, Hucap⟩
      try wp_auto
      wp_apply (wp_slice_literal (V := Loc) [«$r0_ptr»])
      isplitr
      · ipureintro; rfl
      iintro %sl2 ⟨Hsl2, -⟩
      try wp_auto
      wp_apply wp_slice_append $$ [$Hms $Hmscap $Hsl2] as %s' ⟨Hms, Hmscap, -⟩
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), x
      rw [hw]
      iframe
      isplitr
      · ipureintro; exact hj
      rw [cbMergeC_take_succ c _ tms j s hs]
      unfold cbDecSt
      iexists _, (ps1 ++ [«$r0_ptr»])
      simp only []
      iframe Hl
      iframe
      isplitr
      · ipureintro; exact Hv1
      first
        | (iapply BigSepL2.bigSepL2_nil.2; itrivial)
        | (iapply (BigSepL2.bigSepL2_snoc (Φ := fun _ s p => cbSingleDecSt (GF := GF) p s)).2
           iframe)
    · have hc := rangeIdx_end j sms.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = tms.length := by omega
      subst hjl
      rw [List.take_length]
      iunfold cbDecSt at Hst
      icases Hst with ⟨%v1, %ps1, Hl, %Hv1, Hms, Hmscap, Hss, Hu, Hucap⟩
      try wp_auto
      -- `Id`
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
      wp_if_destruct
      all_goals (try wp_auto)
      -- the unknown fields
      all_goals wp_if_destruct
      all_goals first
        | (wp_apply wp_slice_append $$ [$Hu $Hucap $HUs] as %u' ⟨Hu, Hucap, -⟩)
        | (have hu0 : tu = [] := by
             apply List.eq_nil_of_length_eq_zero; rw [Hul.1]; word
           subst hu0)
      all_goals
        (try wp_auto)
        iapply HΦ
        unfold cbDecSt cbMergeC
        iexists _, ps1
        iframe Hl
        simp only [cbMergeC, List.append_nil] at Hv1 ⊢
        first
          | (have hne : ¬ tid = [] := by
               have : tid.length ≠ 0 := by have := ‹sint.Z (W64 0) < sint.Z (W64 ↑tid.length)›; word
               intro h; rw [h] at this; exact this rfl
             simp only [hne, ↓reduceIte])
          | (have he : tid = [] := by
               have : tid.length = 0 := by have := ‹¬sint.Z (W64 0) < sint.Z (W64 ↑tid.length)›; word
               exact List.eq_nil_of_length_eq_zero this
             simp only [he, ↓reduceIte])
        iframe
        ipureintro
        simp_all

  · (try wp_auto)
    ihave Hst : cbDecSt (GF := GF) l (cbMergeC c ⟨tse, tms.take 0, [], []⟩) $$ [Hl Hms Hmscap Hss Hu Hucap]
    · unfold cbDecSt
      iexists _, ps
      iframe Hl
      simp only [cbMergeC, List.take_zero, List.append_nil, ↓reduceIte]
      iframe
      ipureintro
      refine ⟨?_, Hv.2.1, Hv.2.2⟩
      first
        | (simp only [show (tse : w64) = 0 from rfl, ↓reduceIte]; exact Hv.1)
        | (rw [if_neg (by intro h; exact Hif (by rw [h]; rfl))])
    ihave HI : (∃ (j : Nat) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "e" ∷ e_ptr ↦ ev ∗ "%Hj" ∷ ⌜j ≤ tms.length⌝ ∗
        "Hst" ∷ cbDecSt l (cbMergeC c ⟨tse, tms.take j, [], []⟩) : IProp GF) $$ [i e Hst]
    · iexists 0, _
      iframe
      ipureintro; omega
    wp_for HI
    by_cases hj : j < tms.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j sms.len Hsl.2 (by omega)
      simp only [decide_eq_true hc]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨x, hx⟩ : ∃ x, sps[j]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨s, hs⟩ : ∃ s, tms[j]? = some s := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ s p => cbSingleRoC (GF := GF) p s) hs hx $$ Hsss
      wp_apply (wp_load_slice_index (V := Loc) sms (sint.Z (W64 (j : Int))) sps DFrac.discard x h0) $$ [] as -
      · iframe HMs; ipureintro; rw [hsj]; exact hx
      try wp_auto
      ihave He := cbSingleDecSt_empty (GF := GF) «$r0_ptr» _ rfl rfl (stateOk_zero _) $$ «$r0»
      wp_apply (wp_MergeS «$r0_ptr» x cbSingleEmpty s) $$ [$He $Hx] as He
      rw [cbSingleMergeC_empty]
      iunfold cbDecSt at Hst
      icases Hst with ⟨%v1, %ps1, Hl, %Hv1, Hms, Hmscap, Hss, Hu, Hucap⟩
      try wp_auto
      wp_apply (wp_slice_literal (V := Loc) [«$r0_ptr»])
      isplitr
      · ipureintro; rfl
      iintro %sl2 ⟨Hsl2, -⟩
      try wp_auto
      wp_apply wp_slice_append $$ [$Hms $Hmscap $Hsl2] as %s' ⟨Hms, Hmscap, -⟩
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), x
      rw [hw]
      iframe
      isplitr
      · ipureintro; exact hj
      rw [cbMergeC_take_succ c _ tms j s hs]
      unfold cbDecSt
      iexists _, (ps1 ++ [«$r0_ptr»])
      simp only []
      iframe Hl
      iframe
      isplitr
      · ipureintro; exact Hv1
      first
        | (iapply BigSepL2.bigSepL2_nil.2; itrivial)
        | (iapply (BigSepL2.bigSepL2_snoc (Φ := fun _ s p => cbSingleDecSt (GF := GF) p s)).2
           iframe)
    · have hc := rangeIdx_end j sms.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = tms.length := by omega
      subst hjl
      rw [List.take_length]
      iunfold cbDecSt at Hst
      icases Hst with ⟨%v1, %ps1, Hl, %Hv1, Hms, Hmscap, Hss, Hu, Hucap⟩
      try wp_auto
      -- `Id`
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
      wp_if_destruct
      all_goals (try wp_auto)
      -- the unknown fields
      all_goals wp_if_destruct
      all_goals first
        | (wp_apply wp_slice_append $$ [$Hu $Hucap $HUs] as %u' ⟨Hu, Hucap, -⟩)
        | (have hu0 : tu = [] := by
             apply List.eq_nil_of_length_eq_zero; rw [Hul.1]; word
           subst hu0)
      all_goals
        (try wp_auto)
        iapply HΦ
        unfold cbDecSt cbMergeC
        iexists _, ps1
        iframe Hl
        simp only [cbMergeC, List.append_nil] at Hv1 ⊢
        first
          | (have hne : ¬ tid = [] := by
               have : tid.length ≠ 0 := by have := ‹sint.Z (W64 0) < sint.Z (W64 ↑tid.length)›; word
               intro h; rw [h] at this; exact this rfl
             simp only [hne, ↓reduceIte])
          | (have he : tid = [] := by
               have : tid.length = 0 := by have := ‹¬sint.Z (W64 0) < sint.Z (W64 ↑tid.length)›; word
               exact List.eq_nil_of_length_eq_zero this
             simp only [he, ↓reduceIte])
        iframe
        ipureintro
        simp_all


end proof

end Perennial

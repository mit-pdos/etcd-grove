/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/ConfState__PbModelAppend.lean`: each element of the four lists
appended as its tag and varint (a loop each, whose invariant is the prefix written so far,
`repW64Enc`), `AutoLeave` as its tag and varint, then the unknown fields: `csEncC` (`csEncC_unfold`).
As `ConfChange`'s.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.ConfState__PbModelAppend
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint
public import Net.Spec.models_lab.pbcodec.EncodeBool

@[expose] public section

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
theorem raftpb.ConfState.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG)) :
    raftpb.ConfState.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l dq c al b bs cached
  wp_start as ⟨Hm, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hk := sliceKeep_refl (V := w8) b Hwf
  iunfold csPtsCC at Hm
  icases Hm with ⟨%sv, %sl, %so, %sn, %pa, %Hl, HV, Hv, HL, Hl2, HO, Ho, HN, Hn2, HA, #HAc, %Hal, #Hpb⟩
  ihave #Hpb0 := Hpb
  iunfold pbMsg at Hpb0
  icases Hpb0 with ⟨#Hinv, ⟨%us, #HU, #HUs⟩, %Huf⟩
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  -- `voters`
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : w64), "i1" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e1" ∷ e_ptr ↦ ev ∗ "Hv" ∷ sv ↦*{dq} c.voters ∗ "%Hj" ∷ ⌜j ≤ c.voters.length⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ repW64Enc 1 (c.voters.take j)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc : IProp GF)
        $$ [i b e Hv Hb Hcap Hk]
    · iexists 0, _, _
      rw [List.take_zero, show repW64Enc 1 ([] : List w64) = [] from rfl]
      simp only [List.append_assoc, List.append_nil]
      iframe
      first
        | (ipureintro; omega)
        | (isplitr
           · ipureintro; omega
           iexact Hk)
    wp_for HI
    ihave %Hsl := ownSlice_len _ _ _ $$ Hv
    by_cases hj : j < c.voters.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j sv.len Hsl.2 (by omega)
      simp only [decide_eq_true hc]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨x, hx⟩ : ∃ x, c.voters[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
      wp_apply (wp_load_slice_index (V := w64) sv (sint.Z (W64 (j : Int))) c.voters dq x h0) $$ [Hv] as Hv
      · iframe; ipureintro; rw [hsj]; exact hx
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, x
      rw [hw, repW64Enc_take_succ 1 c.voters j x hx]
      simp only [List.append_assoc]
      iframe
      ipureintro; exact hj
    have hc := rangeIdx_end j sv.len Hsl.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl := rangeIdx_eq j c.voters.length Hj hj
    subst hjl
    rw [List.take_length]
    clear Hsl hj hc Hj
    try wp_auto
  -- `learners`
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : w64), "i2" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e2" ∷ e_ptr ↦ ev ∗ "Hl2" ∷ sl ↦*{dq} c.learners ∗ "%Hj" ∷ ⌜j ≤ c.learners.length⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ repW64Enc 1 c.voters ++ repW64Enc 2 (c.learners.take j)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc : IProp GF)
        $$ [i b e Hl2 Hb Hcap Hk]
    · iexists 0, _, _
      rw [List.take_zero, show repW64Enc 2 ([] : List w64) = [] from rfl]
      simp only [List.append_assoc, List.append_nil]
      iframe
      first
        | (ipureintro; omega)
        | (isplitr
           · ipureintro; omega
           iexact Hk)
    wp_for HI
    ihave %Hsl := ownSlice_len _ _ _ $$ Hl2
    by_cases hj : j < c.learners.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j sl.len Hsl.2 (by omega)
      simp only [decide_eq_true hc]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨x, hx⟩ : ∃ x, c.learners[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
      wp_apply (wp_load_slice_index (V := w64) sl (sint.Z (W64 (j : Int))) c.learners dq x h0) $$ [Hl2] as Hl2
      · iframe; ipureintro; rw [hsj]; exact hx
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, x
      rw [hw, repW64Enc_take_succ 2 c.learners j x hx]
      simp only [List.append_assoc]
      iframe
      ipureintro; exact hj
    have hc := rangeIdx_end j sl.len Hsl.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl := rangeIdx_eq j c.learners.length Hj hj
    subst hjl
    rw [List.take_length]
    clear Hsl hj hc Hj
    try wp_auto
  -- `votersOutgoing`
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : w64), "i3" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e3" ∷ e_ptr ↦ ev ∗ "Ho" ∷ so ↦*{dq} c.votersOutgoing ∗ "%Hj" ∷ ⌜j ≤ c.votersOutgoing.length⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ repW64Enc 1 c.voters ++ repW64Enc 2 c.learners ++ repW64Enc 3 (c.votersOutgoing.take j)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc : IProp GF)
        $$ [i b e Ho Hb Hcap Hk]
    · iexists 0, _, _
      rw [List.take_zero, show repW64Enc 3 ([] : List w64) = [] from rfl]
      simp only [List.append_assoc, List.append_nil]
      iframe
      first
        | (ipureintro; omega)
        | (isplitr
           · ipureintro; omega
           iexact Hk)
    wp_for HI
    ihave %Hsl := ownSlice_len _ _ _ $$ Ho
    by_cases hj : j < c.votersOutgoing.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j so.len Hsl.2 (by omega)
      simp only [decide_eq_true hc]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨x, hx⟩ : ∃ x, c.votersOutgoing[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
      wp_apply (wp_load_slice_index (V := w64) so (sint.Z (W64 (j : Int))) c.votersOutgoing dq x h0) $$ [Ho] as Ho
      · iframe; ipureintro; rw [hsj]; exact hx
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, x
      rw [hw, repW64Enc_take_succ 3 c.votersOutgoing j x hx]
      simp only [List.append_assoc]
      iframe
      ipureintro; exact hj
    have hc := rangeIdx_end j so.len Hsl.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl := rangeIdx_eq j c.votersOutgoing.length Hj hj
    subst hjl
    rw [List.take_length]
    clear Hsl hj hc Hj
    try wp_auto
  -- `learnersNext`
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : w64), "i4" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e4" ∷ e_ptr ↦ ev ∗ "Hn2" ∷ sn ↦*{dq} c.learnersNext ∗ "%Hj" ∷ ⌜j ≤ c.learnersNext.length⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ repW64Enc 1 c.voters ++ repW64Enc 2 c.learners ++ repW64Enc 3 c.votersOutgoing ++ repW64Enc 4 (c.learnersNext.take j)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc : IProp GF)
        $$ [i b e Hn2 Hb Hcap Hk]
    · iexists 0, _, _
      rw [List.take_zero, show repW64Enc 4 ([] : List w64) = [] from rfl]
      simp only [List.append_assoc, List.append_nil]
      iframe
      first
        | (ipureintro; omega)
        | (isplitr
           · ipureintro; omega
           iexact Hk)
    wp_for HI
    ihave %Hsl := ownSlice_len _ _ _ $$ Hn2
    by_cases hj : j < c.learnersNext.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j sn.len Hsl.2 (by omega)
      simp only [decide_eq_true hc]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨x, hx⟩ : ∃ x, c.learnersNext[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
      wp_apply (wp_load_slice_index (V := w64) sn (sint.Z (W64 (j : Int))) c.learnersNext dq x h0) $$ [Hn2] as Hn2
      · iframe; ipureintro; rw [hsj]; exact hx
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, x
      rw [hw, repW64Enc_take_succ 4 c.learnersNext j x hx]
      simp only [List.append_assoc]
      iframe
      ipureintro; exact hj
    have hc := rangeIdx_end j sn.len Hsl.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl := rangeIdx_eq j c.learnersNext.length Hj hj
    subst hjl
    rw [List.take_length]
    clear Hsl hj hc Hj
    try wp_auto
  -- `AutoLeave`
  all_goals rcases hal : c.autoLeave with _ | bl
  all_goals ihave #HAc' := HAc
  all_goals (iunfold optCell at HAc'; try simp only [hal])
  all_goals first
    | (icases HAc' with %Hpa; subst Hpa; wp_auto)
    | (ihave %Hpa := typedPointsto_not_null pa _ _ $$ HAc'
       simp only [decide_eq_false Hpa, Bool.not_false]
       wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
       wp_apply wp_EncodeBool
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1])
  -- the unknown fields, then the result
  all_goals
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b9 ⟨Hb, Hcap, -, Hk1⟩
    ihave Hk := sliceKeep_trans b _ b9 Hwf.1 $$ [$Hk $Hk1]
    iapply HΦ
    isplitl [HV Hv HL Hl2 HO Ho HN Hn2 HA]
    · first
        | (ihave #HAc2 : optCell pa c.autoLeave $$ []
           · rw [hal]; iexact HAc
           iapply (csPtsCC_fold l dq c al sv sl so sn pa Hl Hal) $$ HV Hv HL Hl2 HO Ho HN Hn2 HA HAc2 Hpb)
        | (ihave #HAc2 : optCell null c.autoLeave $$ []
           · rw [hal]; iexact HAc
           iapply (csPtsCC_fold l dq c al sv sl so sn null Hl Hal) $$ HV Hv HL Hl2 HO Ho HN Hn2 HA HAc2 Hpb)
    rw [csEncC_unfold, hal]
    try (cases bl)
    all_goals simp only [Wire.tag, boolVarint, List.append_assoc, List.nil_append, List.append_nil,
      Bool.false_eq_true, ↓reduceIte]
    all_goals iframe

set_option maxHeartbeats 4000000 in
/-- **On an owned conf state** (`specOwned`, 2026-12-12, pbfrac): the frozen proof at `1`, the unknown fields
read through their own points-to. -/
theorem raftpb.ConfState.PbModelAppend.wp_proofOwned
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG)) :
    raftpb.ConfState.PbModelAppend.specOwned (GF := GF) (hG := hG) := by
  intro l c sc b bs cached
  wp_start as ⟨Hm, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hk := sliceKeep_refl (V := w8) b Hwf
  iunfold csOwnP at Hm
  icases Hm with ⟨%st, %sv, %sl, %so, %sn, %us, %pa, %Hl, Hst, HV, Hv, HL, Hl2, HO, Ho, HN, Hn2, HA, #HAc,
    HU, HUs, Hsc, %Huf⟩
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  -- `voters`
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : w64), "i1" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e1" ∷ e_ptr ↦ ev ∗ "Hv" ∷ sv ↦* c.voters ∗ "%Hj" ∷ ⌜j ≤ c.voters.length⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ repW64Enc 1 (c.voters.take j)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc : IProp GF)
        $$ [i b e Hv Hb Hcap Hk]
    · iexists 0, _, _
      rw [List.take_zero, show repW64Enc 1 ([] : List w64) = [] from rfl]
      simp only [List.append_assoc, List.append_nil]
      iframe
      first
        | (ipureintro; omega)
        | (isplitr
           · ipureintro; omega
           iexact Hk)
    wp_for HI
    ihave %Hsl := ownSlice_len _ _ _ $$ Hv
    by_cases hj : j < c.voters.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j sv.len Hsl.2 (by omega)
      simp only [decide_eq_true hc]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨x, hx⟩ : ∃ x, c.voters[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
      wp_apply (wp_load_slice_index (V := w64) sv (sint.Z (W64 (j : Int))) c.voters (DFrac.own 1) x h0) $$ [Hv] as Hv
      · iframe; ipureintro; rw [hsj]; exact hx
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, x
      rw [hw, repW64Enc_take_succ 1 c.voters j x hx]
      simp only [List.append_assoc]
      iframe
      ipureintro; exact hj
    have hc := rangeIdx_end j sv.len Hsl.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl := rangeIdx_eq j c.voters.length Hj hj
    subst hjl
    rw [List.take_length]
    clear Hsl hj hc Hj
    try wp_auto
  -- `learners`
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : w64), "i2" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e2" ∷ e_ptr ↦ ev ∗ "Hl2" ∷ sl ↦* c.learners ∗ "%Hj" ∷ ⌜j ≤ c.learners.length⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ repW64Enc 1 c.voters ++ repW64Enc 2 (c.learners.take j)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc : IProp GF)
        $$ [i b e Hl2 Hb Hcap Hk]
    · iexists 0, _, _
      rw [List.take_zero, show repW64Enc 2 ([] : List w64) = [] from rfl]
      simp only [List.append_assoc, List.append_nil]
      iframe
      first
        | (ipureintro; omega)
        | (isplitr
           · ipureintro; omega
           iexact Hk)
    wp_for HI
    ihave %Hsl := ownSlice_len _ _ _ $$ Hl2
    by_cases hj : j < c.learners.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j sl.len Hsl.2 (by omega)
      simp only [decide_eq_true hc]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨x, hx⟩ : ∃ x, c.learners[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
      wp_apply (wp_load_slice_index (V := w64) sl (sint.Z (W64 (j : Int))) c.learners (DFrac.own 1) x h0) $$ [Hl2] as Hl2
      · iframe; ipureintro; rw [hsj]; exact hx
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, x
      rw [hw, repW64Enc_take_succ 2 c.learners j x hx]
      simp only [List.append_assoc]
      iframe
      ipureintro; exact hj
    have hc := rangeIdx_end j sl.len Hsl.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl := rangeIdx_eq j c.learners.length Hj hj
    subst hjl
    rw [List.take_length]
    clear Hsl hj hc Hj
    try wp_auto
  -- `votersOutgoing`
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : w64), "i3" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e3" ∷ e_ptr ↦ ev ∗ "Ho" ∷ so ↦* c.votersOutgoing ∗ "%Hj" ∷ ⌜j ≤ c.votersOutgoing.length⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ repW64Enc 1 c.voters ++ repW64Enc 2 c.learners ++ repW64Enc 3 (c.votersOutgoing.take j)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc : IProp GF)
        $$ [i b e Ho Hb Hcap Hk]
    · iexists 0, _, _
      rw [List.take_zero, show repW64Enc 3 ([] : List w64) = [] from rfl]
      simp only [List.append_assoc, List.append_nil]
      iframe
      first
        | (ipureintro; omega)
        | (isplitr
           · ipureintro; omega
           iexact Hk)
    wp_for HI
    ihave %Hsl := ownSlice_len _ _ _ $$ Ho
    by_cases hj : j < c.votersOutgoing.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j so.len Hsl.2 (by omega)
      simp only [decide_eq_true hc]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨x, hx⟩ : ∃ x, c.votersOutgoing[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
      wp_apply (wp_load_slice_index (V := w64) so (sint.Z (W64 (j : Int))) c.votersOutgoing (DFrac.own 1) x h0) $$ [Ho] as Ho
      · iframe; ipureintro; rw [hsj]; exact hx
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, x
      rw [hw, repW64Enc_take_succ 3 c.votersOutgoing j x hx]
      simp only [List.append_assoc]
      iframe
      ipureintro; exact hj
    have hc := rangeIdx_end j so.len Hsl.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl := rangeIdx_eq j c.votersOutgoing.length Hj hj
    subst hjl
    rw [List.take_length]
    clear Hsl hj hc Hj
    try wp_auto
  -- `learnersNext`
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : w64), "i4" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e4" ∷ e_ptr ↦ ev ∗ "Hn2" ∷ sn ↦* c.learnersNext ∗ "%Hj" ∷ ⌜j ≤ c.learnersNext.length⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ repW64Enc 1 c.voters ++ repW64Enc 2 c.learners ++ repW64Enc 3 c.votersOutgoing ++ repW64Enc 4 (c.learnersNext.take j)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc : IProp GF)
        $$ [i b e Hn2 Hb Hcap Hk]
    · iexists 0, _, _
      rw [List.take_zero, show repW64Enc 4 ([] : List w64) = [] from rfl]
      simp only [List.append_assoc, List.append_nil]
      iframe
      first
        | (ipureintro; omega)
        | (isplitr
           · ipureintro; omega
           iexact Hk)
    wp_for HI
    ihave %Hsl := ownSlice_len _ _ _ $$ Hn2
    by_cases hj : j < c.learnersNext.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j sn.len Hsl.2 (by omega)
      simp only [decide_eq_true hc]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨x, hx⟩ : ∃ x, c.learnersNext[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
      wp_apply (wp_load_slice_index (V := w64) sn (sint.Z (W64 (j : Int))) c.learnersNext (DFrac.own 1) x h0) $$ [Hn2] as Hn2
      · iframe; ipureintro; rw [hsj]; exact hx
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, x
      rw [hw, repW64Enc_take_succ 4 c.learnersNext j x hx]
      simp only [List.append_assoc]
      iframe
      ipureintro; exact hj
    have hc := rangeIdx_end j sn.len Hsl.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl := rangeIdx_eq j c.learnersNext.length Hj hj
    subst hjl
    rw [List.take_length]
    clear Hsl hj hc Hj
    try wp_auto
  -- `AutoLeave`
  all_goals rcases hal : c.autoLeave with _ | bl
  all_goals ihave #HAc' := HAc
  all_goals (iunfold optCell at HAc'; try simp only [hal])
  all_goals first
    | (icases HAc' with %Hpa; subst Hpa; wp_auto)
    | (ihave %Hpa := typedPointsto_not_null pa _ _ $$ HAc'
       simp only [decide_eq_false Hpa, Bool.not_false]
       wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
       wp_apply wp_EncodeBool
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1])
  -- the unknown fields, then the result
  all_goals
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b9 ⟨Hb, Hcap, HUs, Hk1⟩
    ihave Hk := sliceKeep_trans b _ b9 Hwf.1 $$ [$Hk $Hk1]
    iapply HΦ
    isplitl [Hst HV Hv HL Hl2 HO Ho HN Hn2 HA HU HUs Hsc]
    · unfold csOwnP
      first
        | (iexists st, sv, sl, so, sn, us, pa
           ihave #HAc2 : optCell pa c.autoLeave $$ []
           · rw [hal]; iexact HAc
           iframe
           isplitr
           · ipureintro; exact Hl
           isplitr
           · iexact HAc2
           ipureintro; exact Huf)
        | (iexists st, sv, sl, so, sn, us, null
           ihave #HAc2 : optCell null c.autoLeave $$ []
           · rw [hal]; iexact HAc
           iframe
           isplitr
           · ipureintro; exact Hl
           isplitr
           · iexact HAc2
           ipureintro; exact Huf)
    rw [csEncC_unfold, hal]
    try (cases bl)
    all_goals simp only [Wire.tag, boolVarint, List.append_assoc, List.nil_append, List.append_nil,
      Bool.false_eq_true, ↓reduceIte]
    all_goals iframe

end proof

end EtcdGrove
end Perennial

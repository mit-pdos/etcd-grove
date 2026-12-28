/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/ConfState__PbModelTextFields.lean`: a loop per list, `AutoLeave` if set, and the unknown fields, whole by `pbMsg`'s `ufWire`.
-/
module

public import Net.Proof.models_lab.pbtext.AnySpecs
public import Spec.go_etcd_io.raft.v3.raftpb.ConfState__PbModelTextFields
public import Net.Spec.models_lab.pbtext.Encoder__WriteName
public import Net.Spec.models_lab.pbtext.Encoder__WriteUint
public import Net.Spec.models_lab.pbtext.Encoder__WriteBool
public import Net.Spec.models_lab.pbtext.Encoder__WriteUnknown
public import Net.Proof.models_lab.pbtext.WireLemmas
public import Proof.go_etcd_io.raft.v3.PbEncLoop
public import Proof.go_etcd_io.raft.v3.PbSnapEnc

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
variable [go_etcd_io.raft.v3.raftpb.Assumptions]

set_option goose.wp.extras true

set_option maxHeartbeats 1000000 in
theorem raftpb.ConfState.PbModelTextFields.wp_proof
    (wp_WriteName : models_lab.pbtext.Encoder.WriteName.spec (GF := GF) (hG := hG))
    (wp_WriteUint : models_lab.pbtext.Encoder.WriteUint.spec (GF := GF) (hG := hG))
    (wp_WriteBool : models_lab.pbtext.Encoder.WriteBool.spec (GF := GF) (hG := hG))
    (wp_WriteUnknown : models_lab.pbtext.Encoder.WriteUnknown.spec (GF := GF) (hG := hG)) :
    raftpb.ConfState.PbModelTextFields.spec (GF := GF) (hG := hG) := by
  have wp_WriteName := models_lab.pbtext.Encoder.WriteName.any wp_WriteName
  have wp_WriteUint := models_lab.pbtext.Encoder.WriteUint.any wp_WriteUint
  have wp_WriteBool := models_lab.pbtext.Encoder.WriteBool.any wp_WriteBool
  have wp_WriteUnknown := models_lab.pbtext.Encoder.WriteUnknown.any wp_WriteUnknown
  intro p e dq c al
  wp_start as ⟨Hm, He⟩
  iunfold csPtsCC at Hm
  icases Hm with ⟨%sv, %sl, %so, %sn, %pa, %Hl, HV, Hv, HL, Hl2, HO, Ho, HN, Hn2, HA, #HAc, %Hal, #Hpb⟩
  ihave #Hpb0 := Hpb
  iunfold pbMsg at Hpb0
  icases Hpb0 with ⟨-, ⟨%us, #HU, #HUs⟩, %Huf⟩
  have hft : (#false : val) ≠ #true := false_neq_true
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  -- `voters`
  ihave HI : (∃ (j : Nat) (nv : w64), "i" ∷ i_ptr ↦ W64 j ∗ "v" ∷ v_ptr ↦ nv ∗ "Hv" ∷ sv ↦*{dq} c.voters ∗
      "He" ∷ models_lab.pbtext.ownEncoder e ∗ "%Hj" ∷ ⌜j ≤ c.voters.length⌝ : IProp GF) $$ [i v Hv He]
  · iexists 0, _
    iframe
    ipureintro; omega
  wp_for HI
  ihave %Hsl := ownSlice_len _ _ _ $$ Hv
  by_cases hj : j < c.voters.length
  · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j sv.len Hsl.2 (by omega)
    simp only [decide_eq_true hc]
    try simp only [_root_.decide_true, ↓reduceIte]
    wp_auto
    simp only [h0, hc, _root_.and_self, ↓reduceIte]
    wp_apply (wp_load_slice_index (V := w64) sv (sint.Z (W64 (j : Int))) c.voters dq (c.voters[j]'hj) h0) $$ [Hv] as Hv
    · iframe; ipureintro; rw [hsj]; exact List.getElem?_eq_getElem hj
    try wp_auto
    wp_apply wp_WriteName $$ [$He] as He
    try wp_auto
    wp_apply wp_WriteUint $$ [$He] as He
    try wp_auto
    wp_for_post
    iframe
    iexists (j + 1), _
    rw [hw]
    iframe
    ipureintro; exact hj
  have hc := rangeIdx_end j sv.len Hsl.2 (by omega) (by omega)
  simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
  try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
  clear Hsl hj hc Hj
  try wp_auto
  -- `learners`
  ihave HI : (∃ (j : Nat) (nv : w64), "i" ∷ i_ptr ↦ W64 j ∗ "v" ∷ v_ptr ↦ nv ∗ "Hl2" ∷ sl ↦*{dq} c.learners ∗
      "He" ∷ models_lab.pbtext.ownEncoder e ∗ "%Hj" ∷ ⌜j ≤ c.learners.length⌝ : IProp GF) $$ [i v Hl2 He]
  · iexists 0, _
    iframe
    ipureintro; omega
  wp_for HI
  ihave %Hsl := ownSlice_len _ _ _ $$ Hl2
  by_cases hj : j < c.learners.length
  · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j sl.len Hsl.2 (by omega)
    simp only [decide_eq_true hc]
    try simp only [_root_.decide_true, ↓reduceIte]
    wp_auto
    simp only [h0, hc, _root_.and_self, ↓reduceIte]
    wp_apply (wp_load_slice_index (V := w64) sl (sint.Z (W64 (j : Int))) c.learners dq (c.learners[j]'hj) h0) $$ [Hl2] as Hl2
    · iframe; ipureintro; rw [hsj]; exact List.getElem?_eq_getElem hj
    try wp_auto
    wp_apply wp_WriteName $$ [$He] as He
    try wp_auto
    wp_apply wp_WriteUint $$ [$He] as He
    try wp_auto
    wp_for_post
    iframe
    iexists (j + 1), _
    rw [hw]
    iframe
    ipureintro; exact hj
  have hc := rangeIdx_end j sl.len Hsl.2 (by omega) (by omega)
  simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
  try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
  clear Hsl hj hc Hj
  try wp_auto
  -- `voters_outgoing`
  ihave HI : (∃ (j : Nat) (nv : w64), "i" ∷ i_ptr ↦ W64 j ∗ "v" ∷ v_ptr ↦ nv ∗ "Ho" ∷ so ↦*{dq} c.votersOutgoing ∗
      "He" ∷ models_lab.pbtext.ownEncoder e ∗ "%Hj" ∷ ⌜j ≤ c.votersOutgoing.length⌝ : IProp GF) $$ [i v Ho He]
  · iexists 0, _
    iframe
    ipureintro; omega
  wp_for HI
  ihave %Hsl := ownSlice_len _ _ _ $$ Ho
  by_cases hj : j < c.votersOutgoing.length
  · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j so.len Hsl.2 (by omega)
    simp only [decide_eq_true hc]
    try simp only [_root_.decide_true, ↓reduceIte]
    wp_auto
    simp only [h0, hc, _root_.and_self, ↓reduceIte]
    wp_apply (wp_load_slice_index (V := w64) so (sint.Z (W64 (j : Int))) c.votersOutgoing dq (c.votersOutgoing[j]'hj) h0) $$ [Ho] as Ho
    · iframe; ipureintro; rw [hsj]; exact List.getElem?_eq_getElem hj
    try wp_auto
    wp_apply wp_WriteName $$ [$He] as He
    try wp_auto
    wp_apply wp_WriteUint $$ [$He] as He
    try wp_auto
    wp_for_post
    iframe
    iexists (j + 1), _
    rw [hw]
    iframe
    ipureintro; exact hj
  have hc := rangeIdx_end j so.len Hsl.2 (by omega) (by omega)
  simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
  try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
  clear Hsl hj hc Hj
  try wp_auto
  -- `learners_next`
  ihave HI : (∃ (j : Nat) (nv : w64), "i" ∷ i_ptr ↦ W64 j ∗ "v" ∷ v_ptr ↦ nv ∗ "Hn2" ∷ sn ↦*{dq} c.learnersNext ∗
      "He" ∷ models_lab.pbtext.ownEncoder e ∗ "%Hj" ∷ ⌜j ≤ c.learnersNext.length⌝ : IProp GF) $$ [i v Hn2 He]
  · iexists 0, _
    iframe
    ipureintro; omega
  wp_for HI
  ihave %Hsl := ownSlice_len _ _ _ $$ Hn2
  by_cases hj : j < c.learnersNext.length
  · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j sn.len Hsl.2 (by omega)
    simp only [decide_eq_true hc]
    try simp only [_root_.decide_true, ↓reduceIte]
    wp_auto
    simp only [h0, hc, _root_.and_self, ↓reduceIte]
    wp_apply (wp_load_slice_index (V := w64) sn (sint.Z (W64 (j : Int))) c.learnersNext dq (c.learnersNext[j]'hj) h0) $$ [Hn2] as Hn2
    · iframe; ipureintro; rw [hsj]; exact List.getElem?_eq_getElem hj
    try wp_auto
    wp_apply wp_WriteName $$ [$He] as He
    try wp_auto
    wp_apply wp_WriteUint $$ [$He] as He
    try wp_auto
    wp_for_post
    iframe
    iexists (j + 1), _
    rw [hw]
    iframe
    ipureintro; exact hj
  have hc := rangeIdx_end j sn.len Hsl.2 (by omega) (by omega)
  simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
  try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
  clear Hsl hj hc Hj
  try wp_auto
  -- `auto_leave`, and the unknown fields
  rcases hal : c.autoLeave with _ | bl
  all_goals ihave #HAc' := HAc
  all_goals (iunfold optCell at HAc'; try simp only [hal])
  all_goals first
    | (icases HAc' with %Hpa; subst Hpa; wp_auto)
    | (ihave %Hpa := typedPointsto_not_null pa _ _ $$ HAc'
       simp only [decide_eq_false Hpa, Bool.not_false]
       wp_auto
       wp_apply wp_WriteName $$ [$He] as He
       try wp_auto
       wp_apply wp_WriteBool $$ [$He] as He
       try wp_auto)
  all_goals
    wp_apply (wp_WriteUnknown e us DFrac.discard c.uf (TextWire.wfields_of_ufWire Huf)) $$ [$He $HUs] as ⟨He, -⟩
    try wp_auto
    iapply HΦ
    iframe He
    have hfold := csPtsCC_fold (GF := GF) p dq c al sv sl so sn _ Hl Hal
    rw [hal] at hfold
    iapply hfold $$ HV Hv HL Hl2 HO Ho HN Hn2 HA HAc Hpb

end proof

end EtcdGrove
end Perennial

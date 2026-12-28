/-
The proof of `QuePaxa/Spec/raxos/replica/src/RecorderResponse__PbModelAppend.lean` (#37 S4 QuePaxa, pb37-h-qpx3; `mvccpb.Event`'s, `S` in place of the enum, the flag added as `PutRequest`'s): for each present
sub-message, its size (`PbModelSize(cached)`, exact: uncached, or under its witness), its tag and length
prefix, its encoding (its `PbModelAppend`, of that length: the size check passes), then the unknown
fields; `qpRrEnc_unfold`.
-/
module

public import QuePaxa.Spec.raxos.replica.src.RecorderResponse__PbModelAppend
public import QuePaxa.Spec.raxos.replica.src.RecorderResponse_Proposal__PbModelSize
public import QuePaxa.Spec.raxos.replica.src.RecorderResponse_Proposal__PbModelAppend
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint
public import Net.Spec.models_lab.pbcodec.EncodeBool
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Proof.github_com.mit_pdos.etcd_grove.OmegaOnly
public import Proof.github_com.mit_pdos.etcd_grove.ClearPropsLenient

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
variable [models_lab.pbcodec.Assumptions]

theorem qpRrSubFresh_hdr2 (pk pp : Loc) (t : w64) (h : QpRrPropC) (ok : Option QpRrPropC) (b : Bool) (u : List w8) (fr : Bool) :
    (if fr then qpRrSubFresh (GF := GF) pk pp ⟨t, some h, ok, b, u⟩ else True) ⊢
      (if fr then qpRrPropFresh pk h else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold qpRrSubFresh; iintro ⟨H, -⟩; iexact H

theorem qpRrSubFresh_kv2 (pk pp : Loc) (t : w64) (oh : Option QpRrPropC) (k : QpRrPropC) (b : Bool) (u : List w8) (fr : Bool) :
    (if fr then qpRrSubFresh (GF := GF) pk pp ⟨t, oh, some k, b, u⟩ else True) ⊢
      (if fr then qpRrPropFresh pp k else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold qpRrSubFresh; iintro ⟨-, H⟩; iexact H

instance ite_persistent2 (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem uint_nat_of_sint (X : w64) (n : Nat) (h : sint.Z X = n) : uint.nat X = n := by word

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem QpxRecorderResponse.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_PropSize : QpxRecorderResponse_Proposal.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_PropAppend : QpxRecorderResponse_Proposal.PbModelAppend.spec (GF := GF) (hG := hG)) :
    QpxRecorderResponse.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l dq du pk pp us c b bs cached Hl hm hbnd
  wp_start as ⟨HT, HH, HP, HB, #Hh, #Hk, #Hsf, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hn2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have hn3 : uint.nat (W64 3) < 2 ^ 61 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  have ht0 : uint.nat (W64 0) < 8 := by decide
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨t, oh, ok, nf, u⟩
  obtain ⟨hm1, hm2⟩ := hm
  try simp only at hbnd hrc hm1 hm2 ⊢
  -- `S`
  wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗
      "HT" ∷ l.[raxos.replica.src.RecorderResponse, go!"S"] ↦{dq} t ∗
      "Hb" ∷ bk ↦* (bs ++ (if t = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat t))) ∗
      "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗ sliceKeep w8 b bk)
    with [b m HT Hb Hcap Hkp] as ⟨%bk0, b, m, HT, Hb, Hcap, Hkp⟩
  · first
      | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
         ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
         wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
         ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
         try wp_auto
         first | wp_join_done | skip
         (first
           | (iexists _
              rw [if_neg (show ¬ t = 0 by assumption), ← List.append_assoc bs]
              iframe
              try iframe
              try iexact Hkp
              done)
           | (isplitr
              · ipureintro; rfl
              iexists _
              rw [if_neg (show ¬ t = 0 by assumption), ← List.append_assoc bs]
              iframe
              try iframe
              try iexact Hkp
              done)))
      | (try wp_auto
         first | wp_join_done | skip
         (first
           | (iexists _
              rw [if_pos (show (W64 0 : w64) = 0 from rfl), List.append_nil]
              iframe
              try iframe
              try iexact Hkp
              done)
           | (isplitr
              · ipureintro; rfl
              iexists _
              rw [if_pos (show (W64 0 : w64) = 0 from rfl), List.append_nil]
              iframe
              try iframe
              try iexact Hkp
              done)))
  · first
      | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
         ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
         wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
         ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
         try wp_auto
         first | wp_join_done | skip
         (first
           | (iexists _
              rw [if_neg (show ¬ t = 0 by assumption), ← List.append_assoc bs]
              iframe
              try iframe
              try iexact Hkp
              done)
           | (isplitr
              · ipureintro; rfl
              iexists _
              rw [if_neg (show ¬ t = 0 by assumption), ← List.append_assoc bs]
              iframe
              try iframe
              try iexact Hkp
              done)))
      | (try wp_auto
         first | wp_join_done | skip
         (first
           | (iexists _
              rw [if_pos (show (W64 0 : w64) = 0 from rfl), List.append_nil]
              iframe
              try iframe
              try iexact Hkp
              done)
           | (isplitr
              · ipureintro; rfl
              iexists _
              rw [if_pos (show (W64 0 : w64) = 0 from rfl), List.append_nil]
              iframe
              try iframe
              try iexact Hkp
              done)))
  rcases oh with _ | h <;> rcases ok with _ | k
  all_goals simp only [optQpRrProp, optQpRrProp, qpRrSize, optLenSize, Option.map] at hbnd hm1 hm2 ⊢
  -- `F`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜pk ≠ null⌝ $$ [Hh]
       · iunfold qpRrPropRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       ihave #Hhf := qpRrSubFresh_hdr2 pk _ _ _ _ _ _ cached $$ Hsf
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_PropSize pk h cached cached) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, -⟩
       have hk1 : sint.Z k1 = qpRrPropSize h := Hk1 (by cases cached <;> simp) (by omega)
       try wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       iunfold qpRrPropRoC at Hh
       icases Hh with ⟨-, #Hhc, #Hhpb, -⟩
       iunfold qpRrPropCells at Hhc
       icases Hhc with ⟨%hks, #Hhfl, #Hhk⟩
       iunfold pbMsg at Hhpb
       icases Hhpb with ⟨-, ⟨%hus, #HhU, #HhUs⟩, -⟩
       wp_apply (wp_PropAppend pk DFrac.discard DFrac.discard DFrac.discard hks hus h b2 _ cached Hphn (hm1 h rfl))
         $$ [$Hhfl $Hhk $HhU $HhUs $Hb $Hcap] as %b3 ⟨-, -, -, -, Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       have hlen : (qpRrPropEnc h).length = qpRrPropSize h := by first | exact qpRrPropEnc_length _ | exact qpRrPropEnc_length _
       simp only [List.length_append, hlen] at Hb2l Hb3l
       wp_if_destruct
       rotate_left
       · (exfalso; (clear_props_except? [Hwf, Hbl, hbnd, hk1, hlen, Hb2l, Hb3l, Hif]; word))
       all_goals (try wp_auto))
  -- `M`
  all_goals first
    | (icases Hk with %Hpk
       subst Hpk
       try wp_auto)
    | (ihave %Hpkn : ⌜pp ≠ null⌝ $$ [Hk]
       · iunfold qpRrPropRoC at Hk; icases Hk with ⟨%H, -⟩; ipureintro; exact H
       ihave #Hkf := qpRrSubFresh_kv2 _ pp _ _ _ _ _ cached $$ Hsf
       try wp_auto
       try simp only [decide_eq_false Hpkn, Bool.not_false]
       try wp_auto
       wp_apply (wp_PropSize pp k cached cached) $$ [$Hpkg $Hk $Hkf] as %k2 ⟨%Hk2, -⟩
       have hk2 : sint.Z k2 = qpRrPropSize k := Hk2 (by cases cached <;> simp) (by omega)
       try wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb4l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       iunfold qpRrPropRoC at Hk
       icases Hk with ⟨-, #Hkc, #Hkpb, -⟩
       iunfold qpRrPropCells at Hkc
       icases Hkc with ⟨%kks, #Hkfl, #Hkk⟩
       iunfold pbMsg at Hkpb
       icases Hkpb with ⟨-, ⟨%kus, #HkU, #HkUs⟩, -⟩
       wp_apply (wp_PropAppend pp DFrac.discard DFrac.discard DFrac.discard kks kus k b2 _ cached Hpkn (hm2 k rfl))
         $$ [$Hkfl $Hkk $HkU $HkUs $Hb $Hcap] as %b3 ⟨-, -, -, -, Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb5l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       have hlen : (qpRrPropEnc k).length = qpRrPropSize k := by first | exact qpRrPropEnc_length _ | exact qpRrPropEnc_length _
       simp only [List.length_append, hlen] at Hb4l Hb5l
       wp_if_destruct
       rotate_left
       · (exfalso; (clear_props_except? [Hwf, Hbl, hbnd, hk2, hlen, Hb4l, Hb5l, Hif, hk1, Hb2l, Hb3l]; word))
       all_goals (try wp_auto))
  -- `ClientBatchesNotFound`
  all_goals (try wp_auto)
  all_goals wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1'⟩
                  ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1']
                  wp_apply wp_EncodeBool
                  wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1'⟩
                  ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1']))
  all_goals (try wp_auto)
  -- the unknown fields, then the result
  all_goals
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hkp $Hk1']
    iapply HΦ
    rw [qpRrEnc_unfold]
    simp only []
    try rw [uint_nat_of_sint _ _ hk1]
    try rw [uint_nat_of_sint _ _ hk2]
    simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, ite_true,
      ite_false, Bool.false_eq_true, ↓reduceIte, show uint.nat (W64 1) = 1 from rfl]
    iframe

set_option maxHeartbeats 400000000 in
/-- `specFail`: at any content, `nil` only if the content marshals (`wp_proof`'s code path; per sub-message, the
success spec when it marshals, its `specFail` when not, whose error is returned at once, from inside the loop
for a repeated field). -/
theorem QpxRecorderResponse.PbModelAppend.wp_proofFail
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_PropSize : QpxRecorderResponse_Proposal.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_PropAppend : QpxRecorderResponse_Proposal.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_PropAppendFail : QpxRecorderResponse_Proposal.PbModelAppend.specFail (GF := GF) (hG := hG)) :
    QpxRecorderResponse.PbModelAppend.specFail (GF := GF) (hG := hG) := by
  intro l dq du pk pp us c b bs cached Hl hbnd
  wp_start as ⟨HT, HH, HP, HB, #Hh, #Hk, #Hsf, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hn2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have hn3 : uint.nat (W64 3) < 2 ^ 61 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  have ht0 : uint.nat (W64 0) < 8 := by decide
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨t, oh, ok, nf, u⟩
  try simp only at hbnd hrc ⊢
  -- `S`
  wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗
      "HT" ∷ l.[raxos.replica.src.RecorderResponse, go!"S"] ↦{dq} t ∗
      "Hb" ∷ bk ↦* (bs ++ (if t = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat t))) ∗
      "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗ sliceKeep w8 b bk)
    with [b m HT Hb Hcap Hkp] as ⟨%bk0, b, m, HT, Hb, Hcap, Hkp⟩
  · first
      | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
         ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
         wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
         ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
         try wp_auto
         first | wp_join_done | skip
         (first
           | (iexists _
              rw [if_neg (show ¬ t = 0 by assumption), ← List.append_assoc bs]
              iframe
              try iframe
              try iexact Hkp
              done)
           | (isplitr
              · ipureintro; rfl
              iexists _
              rw [if_neg (show ¬ t = 0 by assumption), ← List.append_assoc bs]
              iframe
              try iframe
              try iexact Hkp
              done)))
      | (try wp_auto
         first | wp_join_done | skip
         (first
           | (iexists _
              rw [if_pos (show (W64 0 : w64) = 0 from rfl), List.append_nil]
              iframe
              try iframe
              try iexact Hkp
              done)
           | (isplitr
              · ipureintro; rfl
              iexists _
              rw [if_pos (show (W64 0 : w64) = 0 from rfl), List.append_nil]
              iframe
              try iframe
              try iexact Hkp
              done)))
  · first
      | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
         ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
         wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
         ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
         try wp_auto
         first | wp_join_done | skip
         (first
           | (iexists _
              rw [if_neg (show ¬ t = 0 by assumption), ← List.append_assoc bs]
              iframe
              try iframe
              try iexact Hkp
              done)
           | (isplitr
              · ipureintro; rfl
              iexists _
              rw [if_neg (show ¬ t = 0 by assumption), ← List.append_assoc bs]
              iframe
              try iframe
              try iexact Hkp
              done)))
      | (try wp_auto
         first | wp_join_done | skip
         (first
           | (iexists _
              rw [if_pos (show (W64 0 : w64) = 0 from rfl), List.append_nil]
              iframe
              try iframe
              try iexact Hkp
              done)
           | (isplitr
              · ipureintro; rfl
              iexists _
              rw [if_pos (show (W64 0 : w64) = 0 from rfl), List.append_nil]
              iframe
              try iframe
              try iexact Hkp
              done)))
  rcases oh with _ | h <;> rcases ok with _ | k
  all_goals simp only [optQpRrProp, optQpRrProp, qpRrSize, optLenSize, Option.map] at hbnd ⊢
  -- `F`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜pk ≠ null⌝ $$ [Hh]
       · iunfold qpRrPropRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       ihave #Hhf := qpRrSubFresh_hdr2 pk _ _ _ _ _ _ cached $$ Hsf
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_PropSize pk h cached cached) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, -⟩
       have hk1 : sint.Z k1 = qpRrPropSize h := Hk1 (by cases cached <;> simp) (by omega)
       try wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       iunfold qpRrPropRoC at Hh
       icases Hh with ⟨-, #Hhc, #Hhpb, -⟩
       iunfold qpRrPropCells at Hhc
       icases Hhc with ⟨%hks, #Hhfl, #Hhk⟩
       iunfold pbMsg at Hhpb
       icases Hhpb with ⟨-, ⟨%hus, #HhU, #HhUs⟩, -⟩
       by_cases hfok : ∀ s ∈ h.ids, models_lab.pbcodec.utf8Valid s = true
       rotate_left
       · wp_apply (wp_PropAppendFail pk DFrac.discard DFrac.discard DFrac.discard hks hus h b2 _ cached Hphn)
           $$ [$Hhfl $Hhk $HhU $HhUs $Hb $Hcap] as %b3 %err ⟨-, -, -, -, Hbuf, Hk1', %Herr⟩
         ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
         have hne : err ≠ GoInterface.nil := fun h' => hfok (Herr h')
         obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
           cases err
           · exact ⟨_, rfl⟩
           · exact absurd rfl hne
         try simp only
         try wp_auto
         iapply HΦ
         iframe
         ipureintro
         intro h'
         exact absurd h' hne
       wp_apply (wp_PropAppend pk DFrac.discard DFrac.discard DFrac.discard hks hus h b2 _ cached Hphn hfok)
         $$ [$Hhfl $Hhk $HhU $HhUs $Hb $Hcap] as %b3 ⟨-, -, -, -, Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       have hlen : (qpRrPropEnc h).length = qpRrPropSize h := by first | exact qpRrPropEnc_length _ | exact qpRrPropEnc_length _
       simp only [List.length_append, hlen] at Hb2l Hb3l
       wp_if_destruct
       rotate_left
       · (exfalso; (clear_props_except? [Hwf, Hbl, hbnd, hk1, hlen, Hb2l, Hb3l, Hif]; word))
       all_goals (try wp_auto))
  -- `M`
  all_goals first
    | (icases Hk with %Hpk
       subst Hpk
       try wp_auto)
    | (ihave %Hpkn : ⌜pp ≠ null⌝ $$ [Hk]
       · iunfold qpRrPropRoC at Hk; icases Hk with ⟨%H, -⟩; ipureintro; exact H
       ihave #Hkf := qpRrSubFresh_kv2 _ pp _ _ _ _ _ cached $$ Hsf
       try wp_auto
       try simp only [decide_eq_false Hpkn, Bool.not_false]
       try wp_auto
       wp_apply (wp_PropSize pp k cached cached) $$ [$Hpkg $Hk $Hkf] as %k2 ⟨%Hk2, -⟩
       have hk2 : sint.Z k2 = qpRrPropSize k := Hk2 (by cases cached <;> simp) (by omega)
       try wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb4l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       iunfold qpRrPropRoC at Hk
       icases Hk with ⟨-, #Hkc, #Hkpb, -⟩
       iunfold qpRrPropCells at Hkc
       icases Hkc with ⟨%kks, #Hkfl, #Hkk⟩
       iunfold pbMsg at Hkpb
       icases Hkpb with ⟨-, ⟨%kus, #HkU, #HkUs⟩, -⟩
       by_cases hmok : ∀ s ∈ k.ids, models_lab.pbcodec.utf8Valid s = true
       rotate_left
       · wp_apply (wp_PropAppendFail pp DFrac.discard DFrac.discard DFrac.discard kks kus k b2 _ cached Hpkn)
           $$ [$Hkfl $Hkk $HkU $HkUs $Hb $Hcap] as %b3 %err ⟨-, -, -, -, Hbuf, Hk1', %Herr⟩
         ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
         have hne : err ≠ GoInterface.nil := fun h' => hmok (Herr h')
         obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
           cases err
           · exact ⟨_, rfl⟩
           · exact absurd rfl hne
         try simp only
         try wp_auto
         iapply HΦ
         iframe
         ipureintro
         intro h'
         exact absurd h' hne
       wp_apply (wp_PropAppend pp DFrac.discard DFrac.discard DFrac.discard kks kus k b2 _ cached Hpkn hmok)
         $$ [$Hkfl $Hkk $HkU $HkUs $Hb $Hcap] as %b3 ⟨-, -, -, -, Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb5l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       have hlen : (qpRrPropEnc k).length = qpRrPropSize k := by first | exact qpRrPropEnc_length _ | exact qpRrPropEnc_length _
       simp only [List.length_append, hlen] at Hb4l Hb5l
       wp_if_destruct
       rotate_left
       · (exfalso; (clear_props_except? [Hwf, Hbl, hbnd, hk2, hlen, Hb4l, Hb5l, Hif, hk1, Hb2l, Hb3l]; word))
       all_goals (try wp_auto))
  -- `ClientBatchesNotFound`
  all_goals (try wp_auto)
  all_goals wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1'⟩
                  ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1']
                  wp_apply wp_EncodeBool
                  wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1'⟩
                  ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1']))
  all_goals (try wp_auto)
  -- the unknown fields, then the result
  all_goals
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hkp $Hk1']
    iapply HΦ
    iframe
    ipureintro
    intro _
    refine ⟨?_, ?_⟩ <;> intro k' hk' <;> cases hk' <;> assumption

/-! ## At every size (`specExact`): the same path, a sub-message's size known only once compared with what was appended -/

set_option maxHeartbeats 400000000 in
theorem QpxRecorderResponse.PbModelAppend.wp_proofExact
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_PropSize : QpxRecorderResponse_Proposal.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_PropAppend : QpxRecorderResponse_Proposal.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_PropAppendFail : QpxRecorderResponse_Proposal.PbModelAppend.specFail (GF := GF) (hG := hG)) :
    QpxRecorderResponse.PbModelAppend.specExact (GF := GF) (hG := hG) := by
  intro l dq du pk pp us c b bs cached Hl
  wp_start as ⟨HT, HH, HP, HB, #Hh, #Hk, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hn2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have hn3 : uint.nat (W64 3) < 2 ^ 61 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  have ht0 : uint.nat (W64 0) < 8 := by decide
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨t, oh, ok, nf, u⟩
  try simp only at hrc ⊢
  -- `S`
  wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗
      "HT" ∷ l.[raxos.replica.src.RecorderResponse, go!"S"] ↦{dq} t ∗
      "Hb" ∷ bk ↦* (bs ++ (if t = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat t))) ∗
      "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗ sliceKeep w8 b bk)
    with [b m HT Hb Hcap Hkp] as ⟨%bk0, b, m, HT, Hb, Hcap, Hkp⟩
  · first
      | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
         ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
         wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
         ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
         try wp_auto
         first | wp_join_done | skip
         (first
           | (iexists _
              rw [if_neg (show ¬ t = 0 by assumption), ← List.append_assoc bs]
              iframe
              try iframe
              try iexact Hkp
              done)
           | (isplitr
              · ipureintro; rfl
              iexists _
              rw [if_neg (show ¬ t = 0 by assumption), ← List.append_assoc bs]
              iframe
              try iframe
              try iexact Hkp
              done)))
      | (try wp_auto
         first | wp_join_done | skip
         (first
           | (iexists _
              rw [if_pos (show (W64 0 : w64) = 0 from rfl), List.append_nil]
              iframe
              try iframe
              try iexact Hkp
              done)
           | (isplitr
              · ipureintro; rfl
              iexists _
              rw [if_pos (show (W64 0 : w64) = 0 from rfl), List.append_nil]
              iframe
              try iframe
              try iexact Hkp
              done)))
  · first
      | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
         ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
         wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
         ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
         try wp_auto
         first | wp_join_done | skip
         (first
           | (iexists _
              rw [if_neg (show ¬ t = 0 by assumption), ← List.append_assoc bs]
              iframe
              try iframe
              try iexact Hkp
              done)
           | (isplitr
              · ipureintro; rfl
              iexists _
              rw [if_neg (show ¬ t = 0 by assumption), ← List.append_assoc bs]
              iframe
              try iframe
              try iexact Hkp
              done)))
      | (try wp_auto
         first | wp_join_done | skip
         (first
           | (iexists _
              rw [if_pos (show (W64 0 : w64) = 0 from rfl), List.append_nil]
              iframe
              try iframe
              try iexact Hkp
              done)
           | (isplitr
              · ipureintro; rfl
              iexists _
              rw [if_pos (show (W64 0 : w64) = 0 from rfl), List.append_nil]
              iframe
              try iframe
              try iexact Hkp
              done)))
  rcases oh with _ | h <;> rcases ok with _ | k
  all_goals simp only [optQpRrProp, optQpRrProp, qpRrSize, optLenSize, Option.map] at ⊢
  -- `F`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜pk ≠ null⌝ $$ [Hh]
       · iunfold qpRrPropRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_PropSize pk h cached false) $$ [$Hpkg $Hh] as %k1 ⟨-, -⟩
       · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
       obtain ⟨kv1, hkv1⟩ : ∃ x, x = k1 := ⟨_, rfl⟩
       try wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       iunfold qpRrPropRoC at Hh
       icases Hh with ⟨-, #Hhc, #Hhpb, -⟩
       iunfold qpRrPropCells at Hhc
       icases Hhc with ⟨%hks, #Hhfl, #Hhk⟩
       iunfold pbMsg at Hhpb
       icases Hhpb with ⟨-, ⟨%hus, #HhU, #HhUs⟩, -⟩
       by_cases hfok : ∀ s ∈ h.ids, models_lab.pbcodec.utf8Valid s = true
       rotate_left
       · wp_apply (wp_PropAppendFail pk DFrac.discard DFrac.discard DFrac.discard hks hus h b2 _ cached Hphn)
           $$ [$Hhfl $Hhk $HhU $HhUs $Hb $Hcap] as %b3 %err ⟨-, -, -, -, Hbuf, Hk1', %Herr⟩
         ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
         have hne : err ≠ GoInterface.nil := fun h' => hfok (Herr h')
         obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
           cases err
           · exact ⟨_, rfl⟩
           · exact absurd rfl hne
         try simp only
         try wp_auto
         iapply HΦ
         iframe
         iintro %h'
         exact absurd h' hne
       wp_apply (wp_PropAppend pk DFrac.discard DFrac.discard DFrac.discard hks hus h b2 _ cached Hphn hfok)
         $$ [$Hhfl $Hhk $HhU $HhUs $Hb $Hcap] as %b3 ⟨-, -, -, -, Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       have hlen : (qpRrPropEnc h).length = qpRrPropSize h := by first | exact qpRrPropEnc_length _ | exact qpRrPropEnc_length _
       simp only [List.length_append, hlen] at Hb2l Hb3l
       wp_if_destruct
       rotate_left
       · wp_alloc pe as Hpe
         try wp_auto
         iapply HΦ
         iframe
         iintro %He
         simp [interface.mkOk] at He
       have hk1 : sint.Z kv1 = qpRrPropSize h := by
         clear_props_except? [hkv1, Hwf, Hbl, hlen, Hb2l, Hb3l, Hif]; word
       all_goals (try wp_auto))
  -- `M`
  all_goals first
    | (icases Hk with %Hpk
       subst Hpk
       try wp_auto)
    | (ihave %Hpkn : ⌜pp ≠ null⌝ $$ [Hk]
       · iunfold qpRrPropRoC at Hk; icases Hk with ⟨%H, -⟩; ipureintro; exact H
       try wp_auto
       try simp only [decide_eq_false Hpkn, Bool.not_false]
       try wp_auto
       wp_apply (wp_PropSize pp k cached false) $$ [$Hpkg $Hk] as %k2 ⟨-, -⟩
       · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
       obtain ⟨kv2, hkv2⟩ : ∃ x, x = k2 := ⟨_, rfl⟩
       try wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb4l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       iunfold qpRrPropRoC at Hk
       icases Hk with ⟨-, #Hkc, #Hkpb, -⟩
       iunfold qpRrPropCells at Hkc
       icases Hkc with ⟨%kks, #Hkfl, #Hkk⟩
       iunfold pbMsg at Hkpb
       icases Hkpb with ⟨-, ⟨%kus, #HkU, #HkUs⟩, -⟩
       by_cases hmok : ∀ s ∈ k.ids, models_lab.pbcodec.utf8Valid s = true
       rotate_left
       · wp_apply (wp_PropAppendFail pp DFrac.discard DFrac.discard DFrac.discard kks kus k b2 _ cached Hpkn)
           $$ [$Hkfl $Hkk $HkU $HkUs $Hb $Hcap] as %b3 %err ⟨-, -, -, -, Hbuf, Hk1', %Herr⟩
         ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
         have hne : err ≠ GoInterface.nil := fun h' => hmok (Herr h')
         obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
           cases err
           · exact ⟨_, rfl⟩
           · exact absurd rfl hne
         try simp only
         try wp_auto
         iapply HΦ
         iframe
         iintro %h'
         exact absurd h' hne
       wp_apply (wp_PropAppend pp DFrac.discard DFrac.discard DFrac.discard kks kus k b2 _ cached Hpkn hmok)
         $$ [$Hkfl $Hkk $HkU $HkUs $Hb $Hcap] as %b3 ⟨-, -, -, -, Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb5l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       have hlen : (qpRrPropEnc k).length = qpRrPropSize k := by first | exact qpRrPropEnc_length _ | exact qpRrPropEnc_length _
       simp only [List.length_append, hlen] at Hb4l Hb5l
       wp_if_destruct
       rotate_left
       · wp_alloc pe as Hpe
         try wp_auto
         iapply HΦ
         iframe
         iintro %He
         simp [interface.mkOk] at He
       have hk2 : sint.Z kv2 = qpRrPropSize k := by
         clear_props_except? [hkv2, Hwf, Hbl, hlen, Hb4l, Hb5l, Hif]; word
       all_goals (try wp_auto))
  -- `ClientBatchesNotFound`
  all_goals (try wp_auto)
  all_goals wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1'⟩
                  ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1']
                  wp_apply wp_EncodeBool
                  wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1'⟩
                  ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1']))
  all_goals (try wp_auto)
  -- the unknown fields, then the result
  all_goals
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hkp $Hk1']
    iapply HΦ
    iframe HT HH HP HB HU HUs
    iintro -
    rw [qpRrEnc_unfold]
    simp only []
    try rw [← hkv1, uint_nat_of_sint _ _ hk1]
    try rw [← hkv2, uint_nat_of_sint _ _ hk2]
    simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, ite_true,
      ite_false, Bool.false_eq_true, ↓reduceIte, show uint.nat (W64 1) = 1 from rfl]
    isplitl [Hb]
    · iexact Hb
    isplitl [Hcap]
    · iexact Hcap
    ipureintro
    refine ⟨?_, ?_⟩ <;> intro k' hk' <;> cases hk' <;> assumption

end proof

end EtcdGrove
end Perennial

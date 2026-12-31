/-
The proof of `QuePaxa/Spec/raxos/replica/src/ProposerMessage_Proposal__PbModelAppend.lean` (`RecorderResponse.Proposal`'s
scalars and strings, then `DecideResponse`'s elements): each non-zero `int64`'s tag and varint; a range loop over
`Ids` (each string's tag, the string with its length, then `ValidString`: true, every string being UTF-8); a range
loop over `ClientBatches` (each element's tag, its size by its `PbModelSize(cached)`, under its witness when cached,
its encoding by its `PbModelAppend`, whose length is that size, so the size check passes); then the unknown fields.
The bytes before the elements are `qpPmPropPreBI` (the scalars' and the strings').
-/
module

public import Proof.AbstractBullets
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_Proposal__PbModelAppend
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendString
public import Net.Spec.models_lab.pbcodec.AppendVarint
public import Net.Spec.models_lab.pbcodec.ValidString
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base
public import Net.Proof.models_lab.pbcodec.WireDefs
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_ClientBatch__PbModelSize
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_ClientBatch__PbModelAppend
public import Proof.go_etcd_io.raft.v3.PbEncLoop
public import Proof.github_com.mit_pdos.etcd_grove.OmegaOnly
public import Proof.github_com.mit_pdos.etcd_grove.ClearPropsLenient

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -7% of this module's CPU (2026-12-21; notes/STATUS.md, "Build performance (2026-12-21)").
set_option abstractBullets 20

-- Build speed: the unused-variables linter cost 2.4s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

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

theorem qpPmPropSubFresh_kv2 (ps : List Loc) (c : QpPmPropC) (j : Nat) (p : Loc) (k : QpPmBatchC)
    (hp : ps[j]? = some p) (hk : c.batches[j]? = some k) (fr : Bool) :
    (if fr then qpPmPropSubFresh (GF := GF) ps c else True) ⊢ (if fr then guardF (qpPmBatchSize k) (qpPmBatchFresh p k) else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold qpPmPropSubFresh
    iintro #H
    iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => guardF (qpPmBatchSize b) (qpPmBatchFresh (GF := GF) a b)) hp hk)
    iexact H

instance qpPmProp_ite_persistent2 (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem qpPmBatchGuard_elim (p : Loc) (k : QpPmBatchC) (fr : Bool) (h : qpPmBatchSize k < 2 ^ 63) :
    (if fr then guardF (qpPmBatchSize k) (qpPmBatchFresh (GF := GF) p k) else True) ⊢
      (if fr then qpPmBatchFresh p k else True) := by
  cases fr
  · exact .rfl
  · simp only [↓reduceIte]; exact guardF_elim _ _ h

theorem qpPmProp_uint_nat_of_sint (X : w64) (n : Nat) (h : sint.Z X = n) : uint.nat X = n := by word

theorem qpPmBatchRecSize_bound (c : QpPmPropC) (j : Nat) (k : QpPmBatchC) (hk : c.batches[j]? = some k) (n : Nat)
    (hb : n + qpPmPropSize c < 2 ^ 48) : qpPmBatchSize k < 2 ^ 48 := by
  have := qpPmBatchRepSize_mem_le c.batches k (List.mem_of_getElem? hk)
  unfold qpPmBatchRecSize at this
  unfold qpPmPropSize at hb
  omega

/-- The bytes before the elements: the scalars'. -/
def qpPmPropPreB (c : QpPmPropC) : List w8 :=
  (if c.priority = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat c.priority)) ++
  (if c.proposerId = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat c.proposerId)) ++
  (if c.threadId = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.threadId))

/-- The bytes before the elements: the scalars' and the strings'. -/
def qpPmPropPreBI (c : QpPmPropC) : List w8 := qpPmPropPreB c ++ c.ids.flatMap (bytesRec 4)

theorem qpPmPropPreBI_le (c : QpPmPropC) :
    (qpPmPropPreBI c).length + qpPmBatchRepSize c.batches ≤ qpPmPropSize c := by
  have h := qpPmPropEnc_length c
  rw [qpPmPropEnc_unfold] at h
  simp only [List.length_append, flatMap_qpPmBatchRec_length 5 (by decide)] at h
  unfold qpPmPropPreBI qpPmPropPreB
  simp only [List.length_append]
  omega

theorem qpPmBatchAppend_bound (c : QpPmPropC) (ks : List QpPmBatchC) (j : Nat) (k : QpPmBatchC)
    (hk : ks[j]? = some k) (bs pre tg : List w8) (htg : tg.length = 1)
    (hpre : pre.length + qpPmBatchRepSize ks ≤ qpPmPropSize c) (x : w64) (hx : uint.nat x = qpPmBatchSize k)
    (hb : bs.length + qpPmPropSize c < 2 ^ 48) :
    (bs ++ pre ++ (ks.take j).flatMap (qpPmBatchRec 5) ++ tg ++ varintEnc (uint.nat x)).length + qpPmBatchSize k <
      2 ^ 48 := by
  have h1 := flatMap_qpPmBatchRec_length 5 (by decide) (ks.take j)
  have h2 := qpPmBatchRepSize_take_succ ks j k hk
  have h3 : qpPmBatchRepSize (ks.take (j + 1)) ≤ qpPmBatchRepSize ks := by
    unfold qpPmBatchRepSize
    conv => rhs; rw [← List.take_append_drop (j + 1) ks]
    rw [List.map_append, List.sum_append]; omega
  have h4 := qpPmBatchRec_length 5 (by decide) k
  unfold qpPmBatchRec at h4
  simp only [List.length_append, qpPmBatchEnc_length, Wire.tag_length_small 5 2 (by decide)] at h4
  simp only [List.length_append, h1, htg, hx]
  unfold qpPmBatchRecSize at h2
  have h5 : (varintEnc (qpPmBatchSize k)).length = varintSize (qpPmBatchSize k) := rfl
  omega

/-- An element's witness gives its elements' witnesses (as `qpPmBatchFresh_split`). -/
theorem qpPmBatchFresh_subIf (p : Loc) (k : QpPmBatchC) (ss : GoSlice) (ps : List Loc) (fr : Bool) :
    (p.[raxos.replica.src.ProposerMessage_ClientBatch, go!"Messages"] ↦□ ss : IProp GF) -∗ ss ↦*□ ps -∗
      (if fr then qpPmBatchFresh p k else True) -∗ (if fr then qpPmBatchSubFresh ps k else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro - - -
    itrivial
  · simp only [↓reduceIte]
    unfold qpPmBatchFresh
    iintro #HP #HS ⟨-, %ss', %ps', #HP', #HS', #Hsf⟩
    ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
    subst e2
    ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HS HS'
    subst e3
    iexact Hsf

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem QpxProposerMessage_Proposal.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_SlotSize : QpxProposerMessage_ClientBatch.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SlotAppend : QpxProposerMessage_ClientBatch.PbModelAppend.spec (GF := GF) (hG := hG)) :
    QpxProposerMessage_Proposal.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l dq d1 ds du s1 ss ps us c b bs cached Hl hm hbnd
  obtain ⟨hutf1, hutf⟩ := hm
  wp_start as ⟨Hf, HS1, HP, HS, #Hks, #Hsf, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  iunfold qpPmPropFields at Hf
  icases Hf with ⟨HF1, HF2, HF3, HF4⟩
  ihave %Hsl1 := ownSlice_len _ _ _ $$ HS1
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hn2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have hn3 : uint.nat (W64 3) < 2 ^ 61 := by decide
  have hn4 : uint.nat (W64 4) < 2 ^ 61 := by decide
  have hn5 : uint.nat (W64 5) < 2 ^ 61 := by decide
  have ht0 : uint.nat (W64 0) < 8 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  have hbnd' := hbnd
  rcases c with ⟨x, y, z, kl, ks, u⟩
  simp only at hutf1 hutf Hsl1 Hll hbnd ⊢
  -- `Priority`, `ProposerId`, `ThreadId`, each joined at the bytes so far (`qpPmPropPreB` after the
  -- three): the cases do not multiply, and the rest of the function is proved once
  wp_join iprop(∃ bc : GoSlice, b_ptr ↦ bc ∗
      bc ↦* (bs ++ (if x = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat x))) ∗
      ownSliceCap w8 bc (DFrac.own 1) ∗ sliceKeep w8 b bc ∗ m_ptr ↦ l ∗
      l.[raxos.replica.src.ProposerMessage_Proposal, go!"Priority"] ↦{dq} x) at next
      with [b Hb Hcap Hkp m HF1] as ⟨%bc0, b, Hb, Hcap, Hkp, m, HF1⟩
  · wp_if_destruct
    all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                    ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                    wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                    ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                    try wp_auto))
    all_goals
      wp_join_done
      iexists _
      try simp only [show (W64 0 : w64) = 0 from rfl] at *
      try (have hx : ¬ x = 0 := by assumption
           rw [if_neg hx])
      try (have hx : x = 0 := by assumption
           rw [if_pos hx])
      try simp only [ite_true, ↓reduceIte]
      try simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil,
        show uint.nat (W64 1) = 1 from rfl, show uint.nat (W64 0) = 0 from rfl]
      iframe
      try iexact Hkp
  wp_join iprop(∃ bc : GoSlice, b_ptr ↦ bc ∗
      bc ↦* (bs ++ (if x = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat x)) ++ (if y = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat y))) ∗
      ownSliceCap w8 bc (DFrac.own 1) ∗ sliceKeep w8 b bc ∗ m_ptr ↦ l ∗
      l.[raxos.replica.src.ProposerMessage_Proposal, go!"ProposerId"] ↦{dq} y) at next
      with [b Hb Hcap Hkp m HF2] as ⟨%bc1, b, Hb, Hcap, Hkp, m, HF2⟩
  · wp_if_destruct
    all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                    ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                    wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                    ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                    try wp_auto))
    all_goals
      wp_join_done
      iexists _
      try simp only [show (W64 0 : w64) = 0 from rfl] at *
      try (have hy : ¬ y = 0 := by assumption
           rw [if_neg hy])
      try (have hy : y = 0 := by assumption
           rw [if_pos hy])
      try simp only [ite_true, ↓reduceIte]
      try simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil,
        show uint.nat (W64 2) = 2 from rfl, show uint.nat (W64 0) = 0 from rfl]
      iframe
      try iexact Hkp
  wp_join iprop(∃ bc : GoSlice, b_ptr ↦ bc ∗
      bc ↦* (bs ++ qpPmPropPreB rc) ∗
      ownSliceCap w8 bc (DFrac.own 1) ∗ sliceKeep w8 b bc ∗ m_ptr ↦ l ∗
      l.[raxos.replica.src.ProposerMessage_Proposal, go!"ThreadId"] ↦{dq} z) at next
      with [b Hb Hcap Hkp m HF3] as ⟨%bc2, b, Hb, Hcap, Hkp, m, HF3⟩
  · wp_if_destruct
    all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                    ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                    wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                    ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                    try wp_auto))
    all_goals
      wp_join_done
      iexists _
      subst hrc
      simp only [qpPmPropPreB, List.append_assoc]
      try simp only [show (W64 0 : w64) = 0 from rfl] at *
      try (have hz : ¬ z = 0 := by assumption
           rw [if_neg hz])
      try (have hz : z = 0 := by assumption
           rw [if_pos hz])
      try simp only [ite_true, ↓reduceIte]
      try simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil,
        show uint.nat (W64 3) = 3 from rfl, show uint.nat (W64 0) = 0 from rfl]
      iframe
      try iexact Hkp
  -- `Ids`
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : GoString), "i1" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e1" ∷ e_ptr ↦ ev ∗ "HS1" ∷ s1 ↦*{d1} kl ∗ "%Hj" ∷ ⌜j ≤ kl.length⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ qpPmPropPreB rc ++ (kl.take j).flatMap (bytesRec 4)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc : IProp GF)
        $$ [i b e HS1 Hb Hcap Hkp]
    · iexists 0, _, _
      subst hrc
      simp only [qpPmPropPreB, List.take_zero, List.flatMap_nil, List.append_nil, List.append_assoc]
      try simp only [show (W64 0 : w64) = 0 from rfl] at *
      try (have hx : ¬ x = 0 := by assumption
           rw [if_neg hx])
      try (have hx : x = 0 := by assumption
           rw [if_pos hx])
      try (have hy : ¬ y = 0 := by assumption
           rw [if_neg hy])
      try (have hy : y = 0 := by assumption
           rw [if_pos hy])
      try (have hz : ¬ z = 0 := by assumption
           rw [if_neg hz])
      try (have hz : z = 0 := by assumption
           rw [if_pos hz])
      try simp only [ite_true, ↓reduceIte]
      try simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil,
        show uint.nat (W64 1) = 1 from rfl, show uint.nat (W64 2) = 2 from rfl,
        show uint.nat (W64 3) = 3 from rfl, show uint.nat (W64 0) = 0 from rfl]
      iframe
      first
        | (ipureintro; omega)
        | (isplitr
           · ipureintro; omega
           iexact Hkp)
    wp_for HI
    by_cases hj : j < kl.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j s1.len Hsl1.2 (by omega)
      try simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨en, hen⟩ : ∃ en, kl[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      wp_apply (wp_load_slice_index (V := GoString) s1 (sint.Z (W64 (j : Int))) kl d1 en h0) $$ [HS1] as HS1
      · iframe; ipureintro; rw [hsj]; exact hen
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_AppendString $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_ValidString
      have hv : models_lab.pbcodec.utf8Valid en = true := hutf1 en (List.mem_of_getElem? hen)
      rw [hv]
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, en
      rw [hw]
      have hlist : bs ++ qpPmPropPreB rc ++ (kl.take (j + 1)).flatMap (bytesRec 4) =
          bs ++ qpPmPropPreB rc ++ (kl.take j).flatMap (bytesRec 4) ++ Wire.tag 4 2 ++ Wire.FVal.payload (.len en) := by
        rw [flatMap_bytesRec_take_succ 4 kl j en hen]
        simp only [bytesRec, Wire.FVal.payload, List.append_assoc]
      rw [hlist]
      try simp only [show uint.nat (W64 4) = 4 from rfl, show uint.nat (W64 2) = 2 from rfl]
      iframe
      ipureintro; exact hj
    have hc := rangeIdx_end j s1.len Hsl1.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl : j = kl.length := by omega
    subst hjl
    rw [List.take_length]
    have e0 : bs ++ qpPmPropPreB rc ++ kl.flatMap (bytesRec 4) =
        bs ++ qpPmPropPreBI rc ++ (ks.take 0).flatMap (qpPmBatchRec 5) := by
      subst hrc; simp [qpPmPropPreBI, List.append_assoc]
    rw [e0]
    clear Hj hj hc
    try wp_auto
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS" ∷ ss ↦*{ds} ps ∗ "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ qpPmPropPreBI rc ++ (ks.take j).flatMap (qpPmBatchRec 5)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc : IProp GF)
        $$ [i b e HS Hb Hcap Hk]
    · iexists 0, _, _
      iframe
      first
        | (ipureintro; omega)
        | (isplitr
           · ipureintro; omega
           iexact Hk)
    wp_for HI
    by_cases hj : j < ks.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ss.len Hsl.2 (by omega)
      try simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, ks[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      have hen' : rc.batches[j]? = some en := by subst hrc; exact hen
      have hkb : qpPmBatchSize en < 2 ^ 48 := qpPmBatchRecSize_bound rc j en hen' bs.length (by subst hrc; exact hbnd')
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => qpPmBatchRoC (GF := GF) a b) hp hen $$ Hks
      ihave #Hxg := qpPmPropSubFresh_kv2 ps rc j p en hp hen' cached $$ [Hsf]
      · subst hrc; iexact Hsf
      ihave #Hxf := qpPmBatchGuard_elim p en cached (by omega) $$ Hxg
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps ds p h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_SlotSize p en cached cached (fun h _ => h)) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, -⟩
      have hkw : sint.Z kw = qpPmBatchSize en := Hkw (by omega)
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
      ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      ihave #Hx2 := Hx
      iunfold qpPmBatchRoC at Hx2
      icases Hx2 with ⟨%Hpn, #Hkc, #Hkpb, -⟩
      iunfold qpPmBatchSubs at Hkc
      icases Hkc with ⟨%kss, %kps, #HkSn, #HkId, #HkMs, #HkSs, #HkEl⟩
      iunfold pbMsg at Hkpb
      icases Hkpb with ⟨-, ⟨%kus, #HkU, #HkUs⟩, -⟩
      ihave #Hksf := qpPmBatchFresh_subIf p en kss kps cached $$ HkMs HkSs Hxf
      have hutfk := hutf en (by subst hrc; exact List.mem_of_getElem? hen)
      have hbk := qpPmBatchAppend_bound _ ks j en hen bs (qpPmPropPreBI rc) (Wire.tag 5 2)
        (Wire.tag_length_small _ _ (by decide)) (by subst hrc; exact qpPmPropPreBI_le _) kw
        (qpPmProp_uint_nat_of_sint _ _ hkw) hbnd
      wp_apply (wp_SlotAppend p DFrac.discard DFrac.discard DFrac.discard kss kps kus en b2 _ cached Hpn hutfk hbk)
        $$ [$Hpkg $HkSn $HkId $HkMs $HkSs $HkEl $Hksf $HkU $HkUs $Hb $Hcap] as %b3 ⟨-, -, -, -, -, -, Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hk $Hk1]
      ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      have hlen : (qpPmBatchEnc en).length = qpPmBatchSize en := qpPmBatchEnc_length _
      simp only [List.length_append, hlen] at Hb2l Hb3l
      rw [qpPmProp_uint_nat_of_sint _ _ hkw]
      wp_if_destruct
      all_goals first
        | (exfalso; (clear_props_except [Hwf, Hsl1, hc, h0, hkb, Hkw, hkw, hlen, Hb2l, Hb3l, Hif]; word))
        | skip
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      have hlist : bs ++ qpPmPropPreBI rc ++ (ks.take (j + 1)).flatMap (qpPmBatchRec 5) =
          bs ++ qpPmPropPreBI rc ++ (ks.take j).flatMap (qpPmBatchRec 5) ++ Wire.tag 5 2 ++
            varintEnc (qpPmBatchSize en) ++ qpPmBatchEnc en := by
        rw [flatMap_qpPmBatchRec_take_succ 5 ks j en hen]
        simp only [qpPmBatchRec, List.append_assoc]
      rw [hlist]
      iframe
      ipureintro; exact hj
    · have hc := rangeIdx_end j ss.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = ks.length := by omega
      subst hjl
      rw [List.take_length]
      try wp_auto
      -- the unknown fields, then the result
      wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
      ihave Hk := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hk $Hk1']
      try wp_auto
      iapply HΦ
      subst hrc
      iunfold qpPmPropFields
      rw [qpPmPropEnc_unfold]
      simp only [qpPmPropPreBI, qpPmPropPreB, List.append_assoc]
      iframe

set_option maxHeartbeats 400000000 in
/-- `specFail`: at any content, `nil` only if the content marshals (`wp_proof`'s code path; per sub-message, the
success spec when it marshals, its `specFail` when not, whose error is returned at once, from inside the loop
for a repeated field). -/
theorem QpxProposerMessage_Proposal.PbModelAppend.wp_proofFail
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_SlotSize : QpxProposerMessage_ClientBatch.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SlotAppend : QpxProposerMessage_ClientBatch.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_SlotAppendFail : QpxProposerMessage_ClientBatch.PbModelAppend.specFail (GF := GF) (hG := hG)) :
    QpxProposerMessage_Proposal.PbModelAppend.specFail (GF := GF) (hG := hG) := by
  intro l dq d1 ds du s1 ss ps us c b bs cached Hl hbnd
  wp_start as ⟨Hf, HS1, HP, HS, #Hks, #Hsf, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  iunfold qpPmPropFields at Hf
  icases Hf with ⟨HF1, HF2, HF3, HF4⟩
  ihave %Hsl1 := ownSlice_len _ _ _ $$ HS1
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hn2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have hn3 : uint.nat (W64 3) < 2 ^ 61 := by decide
  have hn4 : uint.nat (W64 4) < 2 ^ 61 := by decide
  have hn5 : uint.nat (W64 5) < 2 ^ 61 := by decide
  have ht0 : uint.nat (W64 0) < 8 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  have hbnd' := hbnd
  rcases c with ⟨x, y, z, kl, ks, u⟩
  simp only at Hsl1 Hll hbnd ⊢
  -- `Priority`, `ProposerId`, `ThreadId`, each joined at the bytes so far (`qpPmPropPreB` after the
  -- three): the cases do not multiply, and the rest of the function is proved once
  wp_join iprop(∃ bc : GoSlice, b_ptr ↦ bc ∗
      bc ↦* (bs ++ (if x = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat x))) ∗
      ownSliceCap w8 bc (DFrac.own 1) ∗ sliceKeep w8 b bc ∗ m_ptr ↦ l ∗
      l.[raxos.replica.src.ProposerMessage_Proposal, go!"Priority"] ↦{dq} x) at next
      with [b Hb Hcap Hkp m HF1] as ⟨%bc0, b, Hb, Hcap, Hkp, m, HF1⟩
  · wp_if_destruct
    all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                    ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                    wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                    ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                    try wp_auto))
    all_goals
      wp_join_done
      iexists _
      try simp only [show (W64 0 : w64) = 0 from rfl] at *
      try (have hx : ¬ x = 0 := by assumption
           rw [if_neg hx])
      try (have hx : x = 0 := by assumption
           rw [if_pos hx])
      try simp only [ite_true, ↓reduceIte]
      try simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil,
        show uint.nat (W64 1) = 1 from rfl, show uint.nat (W64 0) = 0 from rfl]
      iframe
      try iexact Hkp
  wp_join iprop(∃ bc : GoSlice, b_ptr ↦ bc ∗
      bc ↦* (bs ++ (if x = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat x)) ++ (if y = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat y))) ∗
      ownSliceCap w8 bc (DFrac.own 1) ∗ sliceKeep w8 b bc ∗ m_ptr ↦ l ∗
      l.[raxos.replica.src.ProposerMessage_Proposal, go!"ProposerId"] ↦{dq} y) at next
      with [b Hb Hcap Hkp m HF2] as ⟨%bc1, b, Hb, Hcap, Hkp, m, HF2⟩
  · wp_if_destruct
    all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                    ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                    wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                    ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                    try wp_auto))
    all_goals
      wp_join_done
      iexists _
      try simp only [show (W64 0 : w64) = 0 from rfl] at *
      try (have hy : ¬ y = 0 := by assumption
           rw [if_neg hy])
      try (have hy : y = 0 := by assumption
           rw [if_pos hy])
      try simp only [ite_true, ↓reduceIte]
      try simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil,
        show uint.nat (W64 2) = 2 from rfl, show uint.nat (W64 0) = 0 from rfl]
      iframe
      try iexact Hkp
  wp_join iprop(∃ bc : GoSlice, b_ptr ↦ bc ∗
      bc ↦* (bs ++ qpPmPropPreB rc) ∗
      ownSliceCap w8 bc (DFrac.own 1) ∗ sliceKeep w8 b bc ∗ m_ptr ↦ l ∗
      l.[raxos.replica.src.ProposerMessage_Proposal, go!"ThreadId"] ↦{dq} z) at next
      with [b Hb Hcap Hkp m HF3] as ⟨%bc2, b, Hb, Hcap, Hkp, m, HF3⟩
  · wp_if_destruct
    all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                    ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                    wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                    ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                    try wp_auto))
    all_goals
      wp_join_done
      iexists _
      subst hrc
      simp only [qpPmPropPreB, List.append_assoc]
      try simp only [show (W64 0 : w64) = 0 from rfl] at *
      try (have hz : ¬ z = 0 := by assumption
           rw [if_neg hz])
      try (have hz : z = 0 := by assumption
           rw [if_pos hz])
      try simp only [ite_true, ↓reduceIte]
      try simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil,
        show uint.nat (W64 3) = 3 from rfl, show uint.nat (W64 0) = 0 from rfl]
      iframe
      try iexact Hkp
  -- `Ids`
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : GoString), "i1" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e1" ∷ e_ptr ↦ ev ∗ "HS1" ∷ s1 ↦*{d1} kl ∗ "%Hj" ∷ ⌜j ≤ kl.length⌝ ∗
        "%Hok1" ∷ ⌜∀ k ∈ kl.take j, models_lab.pbcodec.utf8Valid k = true⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ qpPmPropPreB rc ++ (kl.take j).flatMap (bytesRec 4)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc : IProp GF)
        $$ [i b e HS1 Hb Hcap Hkp]
    · iexists 0, _, _
      subst hrc
      simp only [qpPmPropPreB, List.take_zero, List.flatMap_nil, List.append_nil, List.append_assoc]
      try simp only [show (W64 0 : w64) = 0 from rfl] at *
      try (have hx : ¬ x = 0 := by assumption
           rw [if_neg hx])
      try (have hx : x = 0 := by assumption
           rw [if_pos hx])
      try (have hy : ¬ y = 0 := by assumption
           rw [if_neg hy])
      try (have hy : y = 0 := by assumption
           rw [if_pos hy])
      try (have hz : ¬ z = 0 := by assumption
           rw [if_neg hz])
      try (have hz : z = 0 := by assumption
           rw [if_pos hz])
      try simp only [ite_true, ↓reduceIte]
      try simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil,
        show uint.nat (W64 1) = 1 from rfl, show uint.nat (W64 2) = 2 from rfl,
        show uint.nat (W64 3) = 3 from rfl, show uint.nat (W64 0) = 0 from rfl]
      iframe
      try iframe Hkp
      ipureintro
      simp
    wp_for HI
    by_cases hj : j < kl.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j s1.len Hsl1.2 (by omega)
      try simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨en, hen⟩ : ∃ en, kl[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      wp_apply (wp_load_slice_index (V := GoString) s1 (sint.Z (W64 (j : Int))) kl d1 en h0) $$ [HS1] as HS1
      · iframe; ipureintro; rw [hsj]; exact hen
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_AppendString $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_ValidString
      cases hv : models_lab.pbcodec.utf8Valid en
      · -- a failing check: the error, from inside the loop at once
        try rw [hv]
        try wp_auto
        wp_alloc pe as Hpe
        try wp_auto
        wp_for_post
        iapply HΦ
        iunfold qpPmPropFields
        iframe
        ipureintro
        intro h
        simp [interface.mkOk] at h
      try rw [hv]
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, en
      rw [hw]
      have hlist : bs ++ qpPmPropPreB rc ++ (kl.take (j + 1)).flatMap (bytesRec 4) =
          bs ++ qpPmPropPreB rc ++ (kl.take j).flatMap (bytesRec 4) ++ Wire.tag 4 2 ++ Wire.FVal.payload (.len en) := by
        rw [flatMap_bytesRec_take_succ 4 kl j en hen]
        simp only [bytesRec, Wire.FVal.payload, List.append_assoc]
      rw [hlist]
      try simp only [show uint.nat (W64 4) = 4 from rfl, show uint.nat (W64 2) = 2 from rfl]
      iframe
      ipureintro
      refine ⟨hj, ?_⟩
      rw [List.take_succ, hen]
      intro s hs
      simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hs
      rcases hs with hs | rfl
      · exact Hok1 s hs
      · exact hv
    have hc := rangeIdx_end j s1.len Hsl1.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl : j = kl.length := by omega
    subst hjl
    rw [List.take_length] at Hok1 ⊢
    have e0 : bs ++ qpPmPropPreB rc ++ kl.flatMap (bytesRec 4) =
        bs ++ qpPmPropPreBI rc ++ (ks.take 0).flatMap (qpPmBatchRec 5) := by
      subst hrc; simp [qpPmPropPreBI, List.append_assoc]
    rw [e0]
    clear Hj hj hc
    try wp_auto
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS" ∷ ss ↦*{ds} ps ∗ "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "%Hok" ∷ ⌜∀ k ∈ ks.take j, (models_lab.pbcodec.utf8Valid k.id = true ∧ ∀ s ∈ k.msgs, models_lab.pbcodec.utf8Valid s.name = true)⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ qpPmPropPreBI rc ++ (ks.take j).flatMap (qpPmBatchRec 5)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc : IProp GF)
        $$ [i b e HS Hb Hcap Hk]
    · iexists 0, _, _
      iframe
      try iframe Hk
      ipureintro
      simp
    wp_for HI
    by_cases hj : j < ks.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ss.len Hsl.2 (by omega)
      try simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, ks[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      have hen' : rc.batches[j]? = some en := by subst hrc; exact hen
      have hkb : qpPmBatchSize en < 2 ^ 48 := qpPmBatchRecSize_bound rc j en hen' bs.length (by subst hrc; exact hbnd')
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => qpPmBatchRoC (GF := GF) a b) hp hen $$ Hks
      ihave #Hxg := qpPmPropSubFresh_kv2 ps rc j p en hp hen' cached $$ [Hsf]
      · subst hrc; iexact Hsf
      ihave #Hxf := qpPmBatchGuard_elim p en cached (by omega) $$ Hxg
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps ds p h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_SlotSize p en cached cached (fun h _ => h)) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, -⟩
      have hkw : sint.Z kw = qpPmBatchSize en := Hkw (by omega)
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
      ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      ihave #Hx2 := Hx
      iunfold qpPmBatchRoC at Hx2
      icases Hx2 with ⟨%Hpn, #Hkc, #Hkpb, -⟩
      iunfold qpPmBatchSubs at Hkc
      icases Hkc with ⟨%kss, %kps, #HkSn, #HkId, #HkMs, #HkSs, #HkEl⟩
      iunfold pbMsg at Hkpb
      icases Hkpb with ⟨-, ⟨%kus, #HkU, #HkUs⟩, -⟩
      ihave #Hksf := qpPmBatchFresh_subIf p en kss kps cached $$ HkMs HkSs Hxf
      have hbk := qpPmBatchAppend_bound _ ks j en hen bs (qpPmPropPreBI rc) (Wire.tag 5 2)
        (Wire.tag_length_small _ _ (by decide)) (by subst hrc; exact qpPmPropPreBI_le _) kw
        (qpPmProp_uint_nat_of_sint _ _ hkw) hbnd
      by_cases hutfk : (models_lab.pbcodec.utf8Valid en.id = true ∧ ∀ s ∈ en.msgs, models_lab.pbcodec.utf8Valid s.name = true)
      · wp_apply (wp_SlotAppend p DFrac.discard DFrac.discard DFrac.discard kss kps kus en b2 _ cached Hpn hutfk hbk)
          $$ [$Hpkg $HkSn $HkId $HkMs $HkSs $HkEl $Hksf $HkU $HkUs $Hb $Hcap] as %b3 ⟨-, -, -, -, -, -, Hb, Hcap, Hk1⟩
        ihave Hk := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hk $Hk1]
        ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
        try wp_auto
        have hlen : (qpPmBatchEnc en).length = qpPmBatchSize en := qpPmBatchEnc_length _
        simp only [List.length_append, hlen] at Hb2l Hb3l
        rw [qpPmProp_uint_nat_of_sint _ _ hkw]
        wp_if_destruct
        all_goals first
          | (exfalso; (clear_props_except [Hwf, Hsl1, hc, h0, hkb, Hkw, hkw, hlen, Hb2l, Hb3l, Hif]; word))
          | skip
        try wp_auto
        wp_for_post
        iframe
        iexists (j + 1), _, p
        rw [hw]
        have hlist : bs ++ qpPmPropPreBI rc ++ (ks.take (j + 1)).flatMap (qpPmBatchRec 5) =
            bs ++ qpPmPropPreBI rc ++ (ks.take j).flatMap (qpPmBatchRec 5) ++ Wire.tag 5 2 ++
              varintEnc (qpPmBatchSize en) ++ qpPmBatchEnc en := by
          rw [flatMap_qpPmBatchRec_take_succ 5 ks j en hen]
          simp only [qpPmBatchRec, List.append_assoc]
        rw [hlist]
        iframe
        ipureintro
        refine ⟨hj, ?_⟩
        rw [List.take_succ, hen]
        intro k hk
        simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hk
        rcases hk with hk | rfl
        · exact Hok k hk
        · exact hutfk
      · -- an invalid element: its append fails, and its error is returned from inside the loop
        wp_apply (wp_SlotAppendFail p DFrac.discard DFrac.discard DFrac.discard kss kps kus en b2 _ cached Hpn hbk)
          $$ [$Hpkg $HkSn $HkId $HkMs $HkSs $HkEl $Hksf $HkU $HkUs $Hb $Hcap] as %b3 %err ⟨-, -, -, -, -, -, Hbuf, Hk1, %Herr⟩
        ihave Hk := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hk $Hk1]
        have hne : err ≠ GoInterface.nil := fun h => hutfk (Herr h)
        obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
          cases err
          · exact ⟨_, rfl⟩
          · exact absurd rfl hne
        try simp only
        try wp_auto
        wp_for_post
        iapply HΦ
        iunfold qpPmPropFields
        iframe
        ipureintro
        intro h
        exact absurd h hne
    · have hc := rangeIdx_end j ss.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = ks.length := by omega
      subst hjl
      rw [List.take_length] at Hok ⊢
      try wp_auto
      -- the unknown fields, then the result
      wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
      ihave Hk := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hk $Hk1']
      try wp_auto
      iapply HΦ
      iunfold qpPmPropFields
      iframe
      ipureintro
      intro _
      exact ⟨Hok1, Hok⟩

/-! ## At every size (`specExact`): the same path, a sub-message's size known only once compared with what was appended -/

set_option maxHeartbeats 400000000 in
theorem QpxProposerMessage_Proposal.PbModelAppend.wp_proofExact
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_SlotSize : QpxProposerMessage_ClientBatch.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SlotAppend : QpxProposerMessage_ClientBatch.PbModelAppend.specExact (GF := GF) (hG := hG)) :
    QpxProposerMessage_Proposal.PbModelAppend.specExact (GF := GF) (hG := hG) := by
  intro l dq d1 ds du s1 ss ps us c b bs cached Hl
  wp_start as ⟨Hf, HS1, HP, HS, #Hks, #Hsf, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  iunfold qpPmPropFields at Hf
  icases Hf with ⟨HF1, HF2, HF3, HF4⟩
  ihave %Hsl1 := ownSlice_len _ _ _ $$ HS1
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hn2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have hn3 : uint.nat (W64 3) < 2 ^ 61 := by decide
  have hn4 : uint.nat (W64 4) < 2 ^ 61 := by decide
  have hn5 : uint.nat (W64 5) < 2 ^ 61 := by decide
  have ht0 : uint.nat (W64 0) < 8 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨x, y, z, kl, ks, u⟩
  simp only at Hsl1 Hll ⊢
  -- `Priority`, `ProposerId`, `ThreadId`, each joined at the bytes so far (`qpPmPropPreB` after the
  -- three): the cases do not multiply, and the rest of the function is proved once
  wp_join iprop(∃ bc : GoSlice, b_ptr ↦ bc ∗
      bc ↦* (bs ++ (if x = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat x))) ∗
      ownSliceCap w8 bc (DFrac.own 1) ∗ sliceKeep w8 b bc ∗ m_ptr ↦ l ∗
      l.[raxos.replica.src.ProposerMessage_Proposal, go!"Priority"] ↦{dq} x) at next
      with [b Hb Hcap Hkp m HF1] as ⟨%bc0, b, Hb, Hcap, Hkp, m, HF1⟩
  · wp_if_destruct
    all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                    ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                    wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                    ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                    try wp_auto))
    all_goals
      wp_join_done
      iexists _
      try simp only [show (W64 0 : w64) = 0 from rfl] at *
      try (have hx : ¬ x = 0 := by assumption
           rw [if_neg hx])
      try (have hx : x = 0 := by assumption
           rw [if_pos hx])
      try simp only [ite_true, ↓reduceIte]
      try simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil,
        show uint.nat (W64 1) = 1 from rfl, show uint.nat (W64 0) = 0 from rfl]
      iframe
      try iexact Hkp
  wp_join iprop(∃ bc : GoSlice, b_ptr ↦ bc ∗
      bc ↦* (bs ++ (if x = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat x)) ++ (if y = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat y))) ∗
      ownSliceCap w8 bc (DFrac.own 1) ∗ sliceKeep w8 b bc ∗ m_ptr ↦ l ∗
      l.[raxos.replica.src.ProposerMessage_Proposal, go!"ProposerId"] ↦{dq} y) at next
      with [b Hb Hcap Hkp m HF2] as ⟨%bc1, b, Hb, Hcap, Hkp, m, HF2⟩
  · wp_if_destruct
    all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                    ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                    wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                    ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                    try wp_auto))
    all_goals
      wp_join_done
      iexists _
      try simp only [show (W64 0 : w64) = 0 from rfl] at *
      try (have hy : ¬ y = 0 := by assumption
           rw [if_neg hy])
      try (have hy : y = 0 := by assumption
           rw [if_pos hy])
      try simp only [ite_true, ↓reduceIte]
      try simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil,
        show uint.nat (W64 2) = 2 from rfl, show uint.nat (W64 0) = 0 from rfl]
      iframe
      try iexact Hkp
  wp_join iprop(∃ bc : GoSlice, b_ptr ↦ bc ∗
      bc ↦* (bs ++ qpPmPropPreB rc) ∗
      ownSliceCap w8 bc (DFrac.own 1) ∗ sliceKeep w8 b bc ∗ m_ptr ↦ l ∗
      l.[raxos.replica.src.ProposerMessage_Proposal, go!"ThreadId"] ↦{dq} z) at next
      with [b Hb Hcap Hkp m HF3] as ⟨%bc2, b, Hb, Hcap, Hkp, m, HF3⟩
  · wp_if_destruct
    all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                    ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                    wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                    ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                    try wp_auto))
    all_goals
      wp_join_done
      iexists _
      subst hrc
      simp only [qpPmPropPreB, List.append_assoc]
      try simp only [show (W64 0 : w64) = 0 from rfl] at *
      try (have hz : ¬ z = 0 := by assumption
           rw [if_neg hz])
      try (have hz : z = 0 := by assumption
           rw [if_pos hz])
      try simp only [ite_true, ↓reduceIte]
      try simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil,
        show uint.nat (W64 3) = 3 from rfl, show uint.nat (W64 0) = 0 from rfl]
      iframe
      try iexact Hkp
  -- `Ids`
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : GoString), "i1" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e1" ∷ e_ptr ↦ ev ∗ "HS1" ∷ s1 ↦*{d1} kl ∗ "%Hj" ∷ ⌜j ≤ kl.length⌝ ∗
        "%Hok1" ∷ ⌜∀ k ∈ kl.take j, models_lab.pbcodec.utf8Valid k = true⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ qpPmPropPreB rc ++ (kl.take j).flatMap (bytesRec 4)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) : IProp GF)
        $$ [i b e HS1 Hb Hcap]
    · iexists 0, _, _
      subst hrc
      simp only [qpPmPropPreB, List.take_zero, List.flatMap_nil, List.append_nil, List.append_assoc]
      try simp only [show (W64 0 : w64) = 0 from rfl] at *
      try (have hx : ¬ x = 0 := by assumption
           rw [if_neg hx])
      try (have hx : x = 0 := by assumption
           rw [if_pos hx])
      try (have hy : ¬ y = 0 := by assumption
           rw [if_neg hy])
      try (have hy : y = 0 := by assumption
           rw [if_pos hy])
      try (have hz : ¬ z = 0 := by assumption
           rw [if_neg hz])
      try (have hz : z = 0 := by assumption
           rw [if_pos hz])
      try simp only [ite_true, ↓reduceIte]
      try simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil,
        show uint.nat (W64 1) = 1 from rfl, show uint.nat (W64 2) = 2 from rfl,
        show uint.nat (W64 3) = 3 from rfl, show uint.nat (W64 0) = 0 from rfl]
      iframe
      ipureintro
      simp
    wp_for HI
    by_cases hj : j < kl.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j s1.len Hsl1.2 (by omega)
      try simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨en, hen⟩ : ∃ en, kl[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      wp_apply (wp_load_slice_index (V := GoString) s1 (sint.Z (W64 (j : Int))) kl d1 en h0) $$ [HS1] as HS1
      · iframe; ipureintro; rw [hsj]; exact hen
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      wp_apply wp_AppendString $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      wp_apply wp_ValidString
      cases hv : models_lab.pbcodec.utf8Valid en
      · -- a failing check: the error, from inside the loop at once
        try rw [hv]
        try wp_auto
        wp_alloc pe as Hpe
        try wp_auto
        wp_for_post
        iapply HΦ
        iunfold qpPmPropFields
        iframe
        iintro %h
        simp [interface.mkOk] at h
      try rw [hv]
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, en
      rw [hw]
      have hlist : bs ++ qpPmPropPreB rc ++ (kl.take (j + 1)).flatMap (bytesRec 4) =
          bs ++ qpPmPropPreB rc ++ (kl.take j).flatMap (bytesRec 4) ++ Wire.tag 4 2 ++ Wire.FVal.payload (.len en) := by
        rw [flatMap_bytesRec_take_succ 4 kl j en hen]
        simp only [bytesRec, Wire.FVal.payload, List.append_assoc]
      rw [hlist]
      try simp only [show uint.nat (W64 4) = 4 from rfl, show uint.nat (W64 2) = 2 from rfl]
      iframe
      ipureintro
      refine ⟨hj, ?_⟩
      rw [List.take_succ, hen]
      intro s hs
      simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hs
      rcases hs with hs | rfl
      · exact Hok1 s hs
      · exact hv
    have hc := rangeIdx_end j s1.len Hsl1.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl : j = kl.length := by omega
    subst hjl
    rw [List.take_length] at Hok1 ⊢
    have e0 : bs ++ qpPmPropPreB rc ++ kl.flatMap (bytesRec 4) =
        bs ++ qpPmPropPreBI rc ++ (ks.take 0).flatMap (qpPmBatchRec 5) := by
      subst hrc; simp [qpPmPropPreBI, List.append_assoc]
    rw [e0]
    clear Hj hj hc
    try wp_auto
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS" ∷ ss ↦*{ds} ps ∗ "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "%Hok" ∷ ⌜∀ k ∈ ks.take j, (models_lab.pbcodec.utf8Valid k.id = true ∧ ∀ s ∈ k.msgs, models_lab.pbcodec.utf8Valid s.name = true)⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ qpPmPropPreBI rc ++ (ks.take j).flatMap (qpPmBatchRec 5)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) : IProp GF)
        $$ [i b e HS Hb Hcap]
    · iexists 0, _, _
      iframe
      ipureintro
      simp
    wp_for HI
    by_cases hj : j < ks.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ss.len Hsl.2 (by omega)
      try simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, ks[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      have hen' : rc.batches[j]? = some en := by subst hrc; exact hen
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => qpPmBatchRoC (GF := GF) a b) hp hen $$ Hks
      ihave #Hxg := qpPmPropSubFresh_kv2 ps rc j p en hp hen' cached $$ [Hsf]
      · subst hrc; iexact Hsf
      ihave #Hxf := guardF_ite cached (qpPmBatchSize en) (qpPmBatchFresh p en) $$ Hxg
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps ds p h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_SlotSize p en cached (cached && decide (qpPmBatchSize en < 2 ^ 63)) (fun h h' => guardFr h h'))
        $$ [$Hpkg $Hx $Hxf] as %kw ⟨-, -⟩
      obtain ⟨kwv, hkwv⟩ : ∃ x, x = kw := ⟨_, rfl⟩
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      ihave #Hx2 := Hx
      iunfold qpPmBatchRoC at Hx2
      icases Hx2 with ⟨%Hpn, #Hkc, #Hkpb, -⟩
      iunfold qpPmBatchSubs at Hkc
      icases Hkc with ⟨%kss, %kps, #HkSn, #HkId, #HkMs, #HkSs, #HkEl⟩
      iunfold pbMsg at Hkpb
      icases Hkpb with ⟨-, ⟨%kus, #HkU, #HkUs⟩, -⟩
      wp_apply (wp_SlotAppend p DFrac.discard DFrac.discard DFrac.discard kss kps kus en b2 _ cached Hpn) $$ [$Hpkg $HkSn $HkId $HkMs $HkSs $HkEl $HkU $HkUs $Hb $Hcap]
        as %b3 %err ⟨-, -, -, -, -, -, Hr⟩
      rcases err with ei | _
      · try simp only
        try wp_auto
        wp_for_post
        iapply HΦ
        iunfold qpPmPropFields
        iframe
        iintro %h
        cases h
      ihave ⟨Hb, Hcap, %hutfk⟩ := Hr $$ []
      · ipureintro; rfl
      ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      have hlen : (qpPmBatchEnc en).length = qpPmBatchSize en := qpPmBatchEnc_length _
      simp only [List.length_append, hlen] at Hb2l Hb3l
      wp_if_destruct
      rotate_left
      · wp_alloc pe as Hpe
        try wp_auto
        wp_for_post
        iapply HΦ
        iunfold qpPmPropFields
        iframe
        iintro %He
        simp [interface.mkOk] at He
      have hkw : sint.Z kwv = qpPmBatchSize en := by
        clear_props_except? [hkwv, Hwf, hlen, Hb2l, Hb3l, Hif]; word
      rw [← hkwv, qpPmProp_uint_nat_of_sint _ _ hkw]
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      have hlist : bs ++ qpPmPropPreBI rc ++ (ks.take (j + 1)).flatMap (qpPmBatchRec 5) =
          bs ++ qpPmPropPreBI rc ++ (ks.take j).flatMap (qpPmBatchRec 5) ++ Wire.tag 5 2 ++
            varintEnc (qpPmBatchSize en) ++ qpPmBatchEnc en := by
        rw [flatMap_qpPmBatchRec_take_succ 5 ks j en hen]
        simp only [qpPmBatchRec, List.append_assoc]
      rw [hlist]
      iframe
      ipureintro
      refine ⟨hj, ?_⟩
      rw [List.take_succ, hen]
      intro k hk
      simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hk
      rcases hk with hk | rfl
      · exact Hok k hk
      · exact hutfk
    · have hc := rangeIdx_end j ss.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = ks.length := by omega
      subst hjl
      rw [List.take_length] at Hok ⊢
      try wp_auto
      -- the unknown fields, then the result
      wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
      try wp_auto
      iapply HΦ
      iunfold qpPmPropFields
      iframe HF1 HF2 HF3 HF4 HS1 HP HS HU HUs
      iintro -
      subst hrc
      rw [qpPmPropEnc_unfold]
      simp only [qpPmPropPreBI, qpPmPropPreB, List.append_assoc]
      iframe
      ipureintro
      exact ⟨Hok1, Hok⟩

end proof

end EtcdGrove
end Perennial

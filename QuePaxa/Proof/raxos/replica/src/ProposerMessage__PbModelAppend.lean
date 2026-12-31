/-
The proof of `QuePaxa/Spec/raxos/replica/src/ProposerMessage__PbModelAppend.lean` (#37 S4 QuePaxa, pb37-h-qpx5;
`RecorderResponse`'s with `Decisions`' elements): each non-zero `int64`'s tag and varint; the `Proposal`, if present,
its tag, its size (its `PbModelSize(cached)`, under its witness when cached) and its bytes (its `PbModelAppend`, under
its elements' witnesses and the size bound `qpPmPAppend_bound`), the length check passing; then a range loop over
`DecidedSlots` (`Decisions`'), then the unknown fields: `qpPmEnc c` (`qpPmEnc_preB`). The bytes before the loop are
normalised to `qpPmB2` (the two first `int64`s') and `qpPmPreB` (all but the elements').
-/
module

public import Proof.AbstractBullets
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage__PbModelAppend
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_Proposal__PbModelSize
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_Proposal__PbModelAppend
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_DecidedSlot__PbModelSize
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_DecidedSlot__PbModelAppend
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Proof.go_etcd_io.raft.v3.PbEncLoop
public import Proof.github_com.mit_pdos.etcd_grove.OmegaOnly
public import Proof.github_com.mit_pdos.etcd_grove.ClearPropsLenient

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -6% of this module's CPU (2026-12-21; notes/STATUS.md, "Build performance (2026-12-21)").
set_option abstractBullets 20

-- Build speed: the unused-variables linter cost 2.8s of this module's CPU (2026-12-18; notes/STATUS.md,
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

instance qpPm_ite_persistent2 (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem qpPm_uint_nat_of_sint (X : w64) (n : Nat) (h : sint.Z X = n) : uint.nat X = n := by word

/-- The present `Proposal`'s witness, from the parent's sub-messages'. -/
theorem qpPmSubFresh_p2 (pk : Loc) (ps : List Loc) (c : QpPmC) (h : QpPmPropC) (hp : c.p = some h) (fr : Bool) :
    (if fr then qpPmSubFresh (GF := GF) pk ps c else True) ⊢ (if fr then qpPmPropFresh pk h else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold qpPmSubFresh; rw [hp]; iintro ⟨#H, -⟩; iexact H

theorem qpPmSubFresh_kv2 (pk : Loc) (ps : List Loc) (c : QpPmC) (j : Nat) (p : Loc) (k : QpPmSlotC)
    (hp : ps[j]? = some p) (hk : c.slots[j]? = some k) (fr : Bool) :
    (if fr then qpPmSubFresh (GF := GF) pk ps c else True) ⊢ (if fr then guardF (qpPmSlotSize k) (qpPmSlotFresh p k) else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold qpPmSubFresh
    iintro ⟨-, #H⟩
    iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => guardF (qpPmSlotSize b) (qpPmSlotFresh (GF := GF) a b)) hp hk)
    iexact H

theorem qpPmSlotGuard_elim (p : Loc) (k : QpPmSlotC) (fr : Bool) (h : qpPmSlotSize k < 2 ^ 63) :
    (if fr then guardF (qpPmSlotSize k) (qpPmSlotFresh (GF := GF) p k) else True) ⊢
      (if fr then qpPmSlotFresh p k else True) := by
  cases fr
  · exact .rfl
  · simp only [↓reduceIte]; exact guardF_elim _ _ h

/-- A `Proposal`'s witness gives its elements' witnesses (as `qpPmPropFresh_split`). -/
theorem qpPm_propFresh_sub (pk : Loc) (h : QpPmPropC) (ss : GoSlice) (ps : List Loc) (fr : Bool) :
    (pk.[raxos.replica.src.ProposerMessage_Proposal, go!"ClientBatches"] ↦□ ss : IProp GF) -∗ ss ↦*□ ps -∗
      (if fr then qpPmPropFresh pk h else True) -∗ (if fr then qpPmPropSubFresh ps h else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro - - -
    itrivial
  · simp only [↓reduceIte]
    unfold qpPmPropFresh
    iintro #HP #HS ⟨-, %ss', %ps', #HP', #HS', #Hsf⟩
    ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
    subst e2
    ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HS HS'
    subst e3
    iexact Hsf

theorem qpPmSlotRecSize_bound (c : QpPmC) (j : Nat) (k : QpPmSlotC) (hk : c.slots[j]? = some k) (n : Nat)
    (hb : n + qpPmSize c < 2 ^ 48) : qpPmSlotSize k < 2 ^ 48 := by
  have := qpPmSlotRepSize_mem_le c.slots k (List.mem_of_getElem? hk)
  unfold qpPmSlotRecSize at this
  unfold qpPmSize at hb
  omega

/-- The bytes of the two first `int64`s. -/
def qpPmB2 (c : QpPmC) : List w8 :=
  (if c.sender = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat c.sender)) ++
  (if c.index = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat c.index))

/-- The bytes before the elements: the `int64`s' and the `Proposal`'s. -/
def qpPmPreB (c : QpPmC) : List w8 :=
  qpPmB2 c ++
  (match c.p with
    | none => [] | some k => Wire.tag 3 2 ++ (varintEnc (qpPmPropSize k) ++ qpPmPropEnc k)) ++
  (if c.s = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat c.s))

theorem qpPmEnc_preB (c : QpPmC) : qpPmEnc c = qpPmPreB c ++ c.slots.flatMap (qpPmSlotRec 5) ++ c.uf := by
  rw [qpPmEnc_unfold]; rfl

theorem qpPmB2_le (c : QpPmC) : (qpPmB2 c).length + EtcdPb.optLenSize (c.p.map qpPmPropSize) ≤ qpPmSize c := by
  have h := qpPmEnc_length c
  rw [qpPmEnc_unfold] at h
  simp only [List.length_append] at h
  unfold qpPmB2
  simp only [List.length_append]
  rcases c with ⟨a, b, _ | k, t, ks, u⟩
  · simp only [EtcdPb.optLenSize, Option.map] at h ⊢; omega
  · simp only [EtcdPb.optLenSize, Option.map, List.length_append, qpPmPropEnc_length,
      Wire.tag_length_small 3 2 (by decide)] at h ⊢
    have : (varintEnc (qpPmPropSize k)).length = varintSize (qpPmPropSize k) := rfl
    omega

theorem qpPm_psize_le2 (c : QpPmC) (h : QpPmPropC) (hp : c.p = some h) : qpPmPropSize h ≤ qpPmSize c := by
  unfold qpPmSize
  rw [hp]
  simp only [Option.map_some, EtcdPb.optLenSize]
  omega

/-- The `Proposal`'s bytes fit: the bound its `PbModelAppend` takes. -/
theorem qpPmPAppend_bound (c : QpPmC) (h : QpPmPropC) (hp : c.p = some h) (bs pre tg : List w8)
    (htg : tg.length = 1) (hpre : pre.length + EtcdPb.optLenSize (c.p.map qpPmPropSize) ≤ qpPmSize c) (x : w64)
    (hx : uint.nat x = qpPmPropSize h) (hb : bs.length + qpPmSize c < 2 ^ 48) :
    (bs ++ pre ++ tg ++ varintEnc (uint.nat x)).length + qpPmPropSize h < 2 ^ 48 := by
  rw [hp] at hpre
  simp only [Option.map_some, EtcdPb.optLenSize] at hpre
  simp only [List.length_append, htg, hx]
  have h5 : (varintEnc (qpPmPropSize h)).length = varintSize (qpPmPropSize h) := rfl
  omega

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem QpxProposerMessage.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_PropSize : QpxProposerMessage_Proposal.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_PropAppend : QpxProposerMessage_Proposal.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_SlotSize : QpxProposerMessage_DecidedSlot.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SlotAppend : QpxProposerMessage_DecidedSlot.PbModelAppend.spec (GF := GF) (hG := hG)) :
    QpxProposerMessage.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l dq ds du pk ss ps us c b bs cached Hl hm hbnd
  obtain ⟨hm1, hutf⟩ := hm
  wp_start as ⟨HF1, HF2, HP0, HF3, HP, HS, #Hh, #Hks, #Hsf, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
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
  rcases c with ⟨x, y, oh, z, ks, u⟩
  simp only at hm1 hutf Hll hbnd ⊢
  -- `Sender`, then `Index`, each joined at the bytes so far (`qpPmB2` after both): the cases do not
  -- multiply, and the rest of the function is proved once
  wp_join iprop(∃ bc : GoSlice, b_ptr ↦ bc ∗
      bc ↦* (bs ++ (if x = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat x))) ∗
      ownSliceCap w8 bc (DFrac.own 1) ∗ sliceKeep w8 b bc ∗ m_ptr ↦ l ∗
      l.[raxos.replica.src.ProposerMessage, go!"Sender"] ↦{dq} x) at next with [b Hb Hcap Hkp m HF1]
      as ⟨%bc1, b, Hb, Hcap, Hkp, m, HF1⟩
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
  wp_join iprop(∃ bc : GoSlice, b_ptr ↦ bc ∗ bc ↦* (bs ++ qpPmB2 rc) ∗
      ownSliceCap w8 bc (DFrac.own 1) ∗ sliceKeep w8 b bc ∗ m_ptr ↦ l ∗
      l.[raxos.replica.src.ProposerMessage, go!"Index"] ↦{dq} y) at next with [b Hb Hcap Hkp m HF2]
      as ⟨%bc2, b, Hb, Hcap, Hkp, m, HF2⟩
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
      simp only [qpPmB2, List.append_assoc]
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
  -- `P`, joined at the bytes so far
  wp_join iprop(∃ bc : GoSlice, b_ptr ↦ bc ∗
      bc ↦* (bs ++ qpPmB2 rc ++ (match oh with
        | none => [] | some k => Wire.tag 3 2 ++ (varintEnc (qpPmPropSize k) ++ qpPmPropEnc k))) ∗
      ownSliceCap w8 bc (DFrac.own 1) ∗ sliceKeep w8 b bc ∗ m_ptr ↦ l ∗
      l.[raxos.replica.src.ProposerMessage, go!"P"] ↦{dq} pk ∗ cached_ptr ↦ cached) at next
      with [b Hb Hcap Hkp m HP0 cached] as ⟨%bc3, b, Hb, Hcap, Hkp, m, HP0, cached⟩
  · rcases oh with _ | h
    all_goals simp only [optQpPmProp] at hm1 ⊢
    all_goals first
      | (icases Hh with %Hph
         subst Hph
         try wp_auto)
      | (ihave %Hphn : ⌜pk ≠ null⌝ $$ [Hh]
         · iunfold qpPmPropRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
         ihave #Hhf := qpPmSubFresh_p2 pk ps _ h rfl cached $$ Hsf
         try wp_auto
         try simp only [decide_eq_false Hphn, Bool.not_false]
         try wp_auto
         wp_apply (wp_PropSize pk h cached cached id) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, -⟩
         have hp : rc.p = some h := by subst hrc; rfl
         have hk1 : sint.Z k1 = qpPmPropSize h := Hk1 (by
           have := qpPm_psize_le2 rc h hp
           have := (show bs.length + qpPmSize rc < 2 ^ 48 by subst hrc; exact hbnd')
           omega)
         try wp_auto
         wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
         ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
         wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
         ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
         ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
         try wp_auto
         ihave #Hh2 := Hh
         iunfold qpPmPropRoC at Hh2
         icases Hh2 with ⟨-, #Hhc, #Hhpb, -⟩
         iunfold qpPmPropSubs at Hhc
         icases Hhc with ⟨%hs1, %hss, %hps, #HhF, #HhI, #HhCB, #HhSS, #HhEl⟩
         iunfold pbMsg at Hhpb
         icases Hhpb with ⟨-, ⟨%hus, #HhU, #HhUs⟩, -⟩
         ihave #HhSf := qpPm_propFresh_sub pk h hss hps cached $$ HhCB HhSS Hhf
         have hbk := qpPmPAppend_bound rc h hp bs (qpPmB2 rc) (Wire.tag 3 2) (Wire.tag_length_small _ _ (by decide))
           (qpPmB2_le rc) k1 (qpPm_uint_nat_of_sint _ _ hk1) (by subst hrc; exact hbnd')
         wp_apply (wp_PropAppend pk DFrac.discard DFrac.discard DFrac.discard DFrac.discard hs1 hss hps hus h b2 _
             cached Hphn (hm1 h rfl) hbk)
           $$ [$Hpkg $HhF $HhI $HhCB $HhSS $HhEl $HhSf $HhU $HhUs $Hb $Hcap] as %b3 ⟨-, -, -, -, -, -, Hb, Hcap, Hk1'⟩
         ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
         ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
         try wp_auto
         have hlen : (qpPmPropEnc h).length = qpPmPropSize h := qpPmPropEnc_length _
         simp only [List.length_append, hlen] at Hb2l Hb3l
         wp_if_destruct
         all_goals first
           | (exfalso; (clear_props_except [Hwf, Hsl, Hll, Hk1, hk1, hbk, hlen, Hb2l, Hb3l, Hif]; word))
           | (try wp_auto))
    all_goals
      wp_join_done
      iexists _
      try rw [qpPm_uint_nat_of_sint _ _ hk1]
      try simp only [List.append_nil, List.append_assoc]
      iframe
      try iexact Hkp
  -- `S`, joined at `qpPmPreB`
  wp_join iprop(∃ bc : GoSlice, b_ptr ↦ bc ∗ bc ↦* (bs ++ qpPmPreB rc) ∗
      ownSliceCap w8 bc (DFrac.own 1) ∗ sliceKeep w8 b bc ∗ m_ptr ↦ l ∗
      l.[raxos.replica.src.ProposerMessage, go!"S"] ↦{dq} z) at next with [b Hb Hcap Hkp m HF3]
      as ⟨%bc4, b, Hb, Hcap, Hkp, m, HF3⟩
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
      simp only [qpPmPreB, List.append_assoc]
      try simp only [show (W64 0 : w64) = 0 from rfl] at *
      try (have hz : ¬ z = 0 := by assumption
           rw [if_neg hz])
      try (have hz : z = 0 := by assumption
           rw [if_pos hz])
      try simp only [ite_true, ↓reduceIte]
      try simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil,
        show uint.nat (W64 4) = 4 from rfl, show uint.nat (W64 0) = 0 from rfl]
      iframe
      try iexact Hkp
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS" ∷ ss ↦*{ds} ps ∗ "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ qpPmPreB rc ++ (ks.take j).flatMap (qpPmSlotRec 5)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc : IProp GF)
        $$ [i b e HS Hb Hcap Hkp]
    · iexists 0, _, _
      subst hrc
      simp only [qpPmPreB, List.take_zero, List.flatMap_nil, List.append_nil, List.append_assoc]
      try rw [qpPm_uint_nat_of_sint _ _ hk1]
      try simp only [show (W64 0 : w64) = 0 from rfl] at *
      try (have hz : ¬ z = 0 := by assumption
           rw [if_neg hz])
      try (have hz : z = 0 := by assumption
           rw [if_pos hz])
      try simp only [ite_true, ↓reduceIte]
      try simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil,
        show uint.nat (W64 1) = 1 from rfl, show uint.nat (W64 2) = 2 from rfl,
        show uint.nat (W64 3) = 3 from rfl, show uint.nat (W64 4) = 4 from rfl, show uint.nat (W64 0) = 0 from rfl]
      iframe
      first
        | (ipureintro; omega)
        | (isplitr
           · ipureintro; omega
           iexact Hkp)
    wp_for HI
    by_cases hj : j < ks.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ss.len Hsl.2 (by omega)
      try simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, ks[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      have hen' : rc.slots[j]? = some en := by subst hrc; exact hen
      have hkb : qpPmSlotSize en < 2 ^ 48 := qpPmSlotRecSize_bound rc j en hen' bs.length (by subst hrc; exact hbnd')
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => qpPmSlotRoC (GF := GF) a b) hp hen $$ Hks
      ihave #Hxg := qpPmSubFresh_kv2 _ ps rc j p en hp hen' cached $$ [Hsf]
      · subst hrc; iexact Hsf
      ihave #Hxf := qpPmSlotGuard_elim p en cached (by omega) $$ Hxg
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps ds p h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_SlotSize p en cached cached) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, -⟩
      have hkw : sint.Z kw = qpPmSlotSize en := Hkw (by cases cached <;> simp) (by omega)
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
      ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      ihave #Hx2 := Hx
      iunfold qpPmSlotRoC at Hx2
      icases Hx2 with ⟨%Hpn, #Hkc, #Hkpb, -⟩
      iunfold qpPmSlotCells at Hkc
      icases Hkc with ⟨%ks1, #Hkf, #HkS⟩
      iunfold pbMsg at Hkpb
      icases Hkpb with ⟨-, ⟨%kus, #HkU, #HkUs⟩, -⟩
      have hutfk : ∀ s ∈ en.ids, models_lab.pbcodec.utf8Valid s = true :=
        hutf en (by subst hrc; exact List.mem_of_getElem? hen)
      wp_apply (wp_SlotAppend p DFrac.discard DFrac.discard DFrac.discard ks1 kus en b2 _ cached Hpn hutfk)
        $$ [$Hkf $HkS $HkU $HkUs $Hb $Hcap] as %b3 ⟨-, -, -, -, Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hk $Hk1]
      ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      have hlen : (qpPmSlotEnc en).length = qpPmSlotSize en := qpPmSlotEnc_length _
      simp only [List.length_append, hlen] at Hb2l Hb3l
      rw [qpPm_uint_nat_of_sint _ _ hkw]
      wp_if_destruct
      rotate_left
      · (exfalso; (clear_props_except? [Hwf, hc, h0, hkb, hkw, hlen, Hb2l, Hb3l, Hif, Hk1, hk1, hbk]; word))
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      have hlist : bs ++ qpPmPreB rc ++ (ks.take (j + 1)).flatMap (qpPmSlotRec 5) =
          bs ++ qpPmPreB rc ++ (ks.take j).flatMap (qpPmSlotRec 5) ++ Wire.tag 5 2 ++ varintEnc (qpPmSlotSize en) ++
            qpPmSlotEnc en := by
        rw [flatMap_qpPmSlotRec_take_succ 5 ks j en hen]
        simp only [qpPmSlotRec, List.append_assoc]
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
      rw [qpPmEnc_preB]
      simp only [List.append_assoc]
      iframe

set_option maxHeartbeats 400000000 in
/-- `specFail`: at any content, `nil` only if the content marshals (`wp_proof`'s code path; per sub-message, the
success spec when it marshals, its `specFail` when not, whose error is returned at once, from inside the loop
for a repeated field). -/
theorem QpxProposerMessage.PbModelAppend.wp_proofFail
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_PropSize : QpxProposerMessage_Proposal.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_PropAppend : QpxProposerMessage_Proposal.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_PropAppendFail : QpxProposerMessage_Proposal.PbModelAppend.specFail (GF := GF) (hG := hG))
    (wp_SlotSize : QpxProposerMessage_DecidedSlot.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SlotAppend : QpxProposerMessage_DecidedSlot.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_SlotAppendFail : QpxProposerMessage_DecidedSlot.PbModelAppend.specFail (GF := GF) (hG := hG)) :
    QpxProposerMessage.PbModelAppend.specFail (GF := GF) (hG := hG) := by
  intro l dq ds du pk ss ps us c b bs cached Hl hbnd
  wp_start as ⟨HF1, HF2, HP0, HF3, HP, HS, #Hh, #Hks, #Hsf, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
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
  rcases c with ⟨x, y, oh, z, ks, u⟩
  simp only at Hll hbnd ⊢
  -- `Sender`, then `Index`, each joined at the bytes so far (`qpPmB2` after both): the cases do not
  -- multiply, and the rest of the function is proved once
  wp_join iprop(∃ bc : GoSlice, b_ptr ↦ bc ∗
      bc ↦* (bs ++ (if x = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat x))) ∗
      ownSliceCap w8 bc (DFrac.own 1) ∗ sliceKeep w8 b bc ∗ m_ptr ↦ l ∗
      l.[raxos.replica.src.ProposerMessage, go!"Sender"] ↦{dq} x) at next with [b Hb Hcap Hkp m HF1]
      as ⟨%bc1, b, Hb, Hcap, Hkp, m, HF1⟩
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
  wp_join iprop(∃ bc : GoSlice, b_ptr ↦ bc ∗ bc ↦* (bs ++ qpPmB2 rc) ∗
      ownSliceCap w8 bc (DFrac.own 1) ∗ sliceKeep w8 b bc ∗ m_ptr ↦ l ∗
      l.[raxos.replica.src.ProposerMessage, go!"Index"] ↦{dq} y) at next with [b Hb Hcap Hkp m HF2]
      as ⟨%bc2, b, Hb, Hcap, Hkp, m, HF2⟩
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
      simp only [qpPmB2, List.append_assoc]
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
  -- `P`
  all_goals rcases oh with _ | h
  all_goals try simp only [optQpPmProp]
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜pk ≠ null⌝ $$ [Hh]
       · iunfold qpPmPropRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       ihave #Hhf := qpPmSubFresh_p2 pk ps _ h rfl cached $$ Hsf
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_PropSize pk h cached cached id) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, -⟩
       have hp : rc.p = some h := by subst hrc; rfl
       have hk1 : sint.Z k1 = qpPmPropSize h := Hk1 (by
         have := qpPm_psize_le2 rc h hp
         have := (show bs.length + qpPmSize rc < 2 ^ 48 by subst hrc; exact hbnd')
         omega)
       try wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       ihave #Hh2 := Hh
       iunfold qpPmPropRoC at Hh2
       icases Hh2 with ⟨-, #Hhc, #Hhpb, -⟩
       iunfold qpPmPropSubs at Hhc
       icases Hhc with ⟨%hs1, %hss, %hps, #HhF, #HhI, #HhCB, #HhSS, #HhEl⟩
       iunfold pbMsg at Hhpb
       icases Hhpb with ⟨-, ⟨%hus, #HhU, #HhUs⟩, -⟩
       ihave #HhSf := qpPm_propFresh_sub pk h hss hps cached $$ HhCB HhSS Hhf
       have hbk := qpPmPAppend_bound rc h hp bs (qpPmB2 rc) (Wire.tag 3 2) (Wire.tag_length_small _ _ (by decide))
         (qpPmB2_le rc) k1 (qpPm_uint_nat_of_sint _ _ hk1) (by subst hrc; exact hbnd')
       by_cases hpok : qpPmPropMarshals h
       rotate_left
       · wp_apply (wp_PropAppendFail pk DFrac.discard DFrac.discard DFrac.discard DFrac.discard hs1 hss hps hus h b2 _
             cached Hphn hbk)
           $$ [$Hpkg $HhF $HhI $HhCB $HhSS $HhEl $HhSf $HhU $HhUs $Hb $Hcap] as %b3 %err ⟨-, -, -, -, -, -, Hbuf, Hk1', %Herr⟩
         ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
         have hne : err ≠ GoInterface.nil := fun h' => hpok (Herr h')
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
       wp_apply (wp_PropAppend pk DFrac.discard DFrac.discard DFrac.discard DFrac.discard hs1 hss hps hus h b2 _
           cached Hphn hpok hbk)
         $$ [$Hpkg $HhF $HhI $HhCB $HhSS $HhEl $HhSf $HhU $HhUs $Hb $Hcap] as %b3 ⟨-, -, -, -, -, -, Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       have hlen : (qpPmPropEnc h).length = qpPmPropSize h := qpPmPropEnc_length _
       simp only [List.length_append, hlen] at Hb2l Hb3l
       wp_if_destruct
       all_goals first
         | (exfalso; (clear_props_except [Hwf, Hsl, Hll, Hk1, hk1, hbk, hlen, Hb2l, Hb3l, Hif]; word))
         | (try wp_auto))
  -- `S`, joined at `qpPmPreB` (in each `P` case): the elements are proved once per case
  all_goals
    wp_join iprop(∃ bc : GoSlice, b_ptr ↦ bc ∗ bc ↦* (bs ++ qpPmPreB rc) ∗
        ownSliceCap w8 bc (DFrac.own 1) ∗ sliceKeep w8 b bc ∗ m_ptr ↦ l ∗
        l.[raxos.replica.src.ProposerMessage, go!"S"] ↦{dq} z) at next with [b Hb Hcap Hkp m HF3]
        as ⟨%bc4, b, Hb, Hcap, Hkp, m, HF3⟩
  all_goals try
    (fail_if_success iclear HΦ
     wp_if_destruct
     all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                     ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                     wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                     ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                     try wp_auto))
     all_goals
      wp_join_done
      iexists _
      try rw [← hkv1]
      try rw [qpPm_uint_nat_of_sint _ _ hk1]
      subst hrc
      simp only [qpPmPreB, List.append_assoc]
      try simp only [show (W64 0 : w64) = 0 from rfl] at *
      try (have hz : ¬ z = 0 := by assumption
           rw [if_neg hz])
      try (have hz : z = 0 := by assumption
           rw [if_pos hz])
      try simp only [ite_true, ↓reduceIte]
      try simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil,
        show uint.nat (W64 3) = 3 from rfl, show uint.nat (W64 4) = 4 from rfl, show uint.nat (W64 0) = 0 from rfl]
      iframe
      try iexact Hkp
     done)
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS" ∷ ss ↦*{ds} ps ∗ "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "%Hok" ∷ ⌜∀ k ∈ ks.take j, ∀ s ∈ k.ids, models_lab.pbcodec.utf8Valid s = true⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ qpPmPreB rc ++ (ks.take j).flatMap (qpPmSlotRec 5)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc : IProp GF)
        $$ [i b e HS Hb Hcap Hkp]
    · iexists 0, _, _
      subst hrc
      simp only [qpPmPreB, List.take_zero, List.flatMap_nil, List.append_nil, List.append_assoc]
      try rw [qpPm_uint_nat_of_sint _ _ hk1]
      try simp only [show (W64 0 : w64) = 0 from rfl] at *
      try (have hz : ¬ z = 0 := by assumption
           rw [if_neg hz])
      try (have hz : z = 0 := by assumption
           rw [if_pos hz])
      try simp only [ite_true, ↓reduceIte]
      try simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil,
        show uint.nat (W64 1) = 1 from rfl, show uint.nat (W64 2) = 2 from rfl,
        show uint.nat (W64 3) = 3 from rfl, show uint.nat (W64 4) = 4 from rfl, show uint.nat (W64 0) = 0 from rfl]
      iframe
      try iframe Hkp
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
      have hen' : rc.slots[j]? = some en := by subst hrc; exact hen
      have hkb : qpPmSlotSize en < 2 ^ 48 := qpPmSlotRecSize_bound rc j en hen' bs.length (by subst hrc; exact hbnd')
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => qpPmSlotRoC (GF := GF) a b) hp hen $$ Hks
      ihave #Hxg := qpPmSubFresh_kv2 _ ps rc j p en hp hen' cached $$ [Hsf]
      · subst hrc; iexact Hsf
      ihave #Hxf := qpPmSlotGuard_elim p en cached (by omega) $$ Hxg
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps ds p h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_SlotSize p en cached cached) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, -⟩
      have hkw : sint.Z kw = qpPmSlotSize en := Hkw (by cases cached <;> simp) (by omega)
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
      ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      ihave #Hx2 := Hx
      iunfold qpPmSlotRoC at Hx2
      icases Hx2 with ⟨%Hpn, #Hkc, #Hkpb, -⟩
      iunfold qpPmSlotCells at Hkc
      icases Hkc with ⟨%ks1, #Hkf, #HkS⟩
      iunfold pbMsg at Hkpb
      icases Hkpb with ⟨-, ⟨%kus, #HkU, #HkUs⟩, -⟩
      by_cases hutfk : ∀ s ∈ en.ids, models_lab.pbcodec.utf8Valid s = true
      · wp_apply (wp_SlotAppend p DFrac.discard DFrac.discard DFrac.discard ks1 kus en b2 _ cached Hpn hutfk)
          $$ [$Hkf $HkS $HkU $HkUs $Hb $Hcap] as %b3 ⟨-, -, -, -, Hb, Hcap, Hk1⟩
        ihave Hk := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hk $Hk1]
        ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
        try wp_auto
        have hlen : (qpPmSlotEnc en).length = qpPmSlotSize en := qpPmSlotEnc_length _
        simp only [List.length_append, hlen] at Hb2l Hb3l
        rw [qpPm_uint_nat_of_sint _ _ hkw]
        wp_if_destruct
        rotate_left
        · (exfalso; (clear_props_except? [Hwf, hc, h0, hkb, hkw, hlen, Hb2l, Hb3l, Hif, Hk1, hk1, hbk]; word))
        try wp_auto
        wp_for_post
        iframe
        iexists (j + 1), _, p
        rw [hw]
        have hlist : bs ++ qpPmPreB rc ++ (ks.take (j + 1)).flatMap (qpPmSlotRec 5) =
            bs ++ qpPmPreB rc ++ (ks.take j).flatMap (qpPmSlotRec 5) ++ Wire.tag 5 2 ++ varintEnc (qpPmSlotSize en) ++
              qpPmSlotEnc en := by
          rw [flatMap_qpPmSlotRec_take_succ 5 ks j en hen]
          simp only [qpPmSlotRec, List.append_assoc]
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
        wp_apply (wp_SlotAppendFail p DFrac.discard DFrac.discard DFrac.discard ks1 kus en b2 _ cached Hpn)
          $$ [$Hkf $HkS $HkU $HkUs $Hb $Hcap] as %b3 %err ⟨-, -, -, -, Hbuf, Hk1, %Herr⟩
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
      iframe
      ipureintro
      intro _
      refine ⟨?_, Hok⟩
      intro k' hk'
      cases hk' <;> assumption

/-! ## At every size (`specExact`): the same path, a sub-message's size known only once compared with what was appended -/

set_option maxHeartbeats 400000000 in
theorem QpxProposerMessage.PbModelAppend.wp_proofExact
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_PropSize : QpxProposerMessage_Proposal.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_PropAppend : QpxProposerMessage_Proposal.PbModelAppend.specExact (GF := GF) (hG := hG))
    (wp_SlotSize : QpxProposerMessage_DecidedSlot.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SlotAppend : QpxProposerMessage_DecidedSlot.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_SlotAppendFail : QpxProposerMessage_DecidedSlot.PbModelAppend.specFail (GF := GF) (hG := hG)) :
    QpxProposerMessage.PbModelAppend.specExact (GF := GF) (hG := hG) := by
  intro l dq ds du pk ss ps us c b bs cached Hl
  wp_start as ⟨HF1, HF2, HP0, HF3, HP, HS, #Hh, #Hks, #Hsf, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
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
  rcases c with ⟨x, y, oh, z, ks, u⟩
  simp only at Hll ⊢
  -- `Sender`, then `Index`, each joined at the bytes so far (`qpPmB2` after both): the cases do not
  -- multiply, and the rest of the function is proved once
  wp_join iprop(∃ bc : GoSlice, b_ptr ↦ bc ∗
      bc ↦* (bs ++ (if x = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat x))) ∗
      ownSliceCap w8 bc (DFrac.own 1) ∗ sliceKeep w8 b bc ∗ m_ptr ↦ l ∗
      l.[raxos.replica.src.ProposerMessage, go!"Sender"] ↦{dq} x) at next with [b Hb Hcap Hkp m HF1]
      as ⟨%bc1, b, Hb, Hcap, Hkp, m, HF1⟩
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
  wp_join iprop(∃ bc : GoSlice, b_ptr ↦ bc ∗ bc ↦* (bs ++ qpPmB2 rc) ∗
      ownSliceCap w8 bc (DFrac.own 1) ∗ sliceKeep w8 b bc ∗ m_ptr ↦ l ∗
      l.[raxos.replica.src.ProposerMessage, go!"Index"] ↦{dq} y) at next with [b Hb Hcap Hkp m HF2]
      as ⟨%bc2, b, Hb, Hcap, Hkp, m, HF2⟩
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
      simp only [qpPmB2, List.append_assoc]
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
  -- `P`
  all_goals rcases oh with _ | h
  all_goals try simp only [optQpPmProp]
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜pk ≠ null⌝ $$ [Hh]
       · iunfold qpPmPropRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       ihave #Hhf := qpPmSubFresh_p2 pk ps _ h rfl cached $$ Hsf
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_PropSize pk h cached cached id) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨-, -⟩
       obtain ⟨kv1, hkv1⟩ : ∃ x, x = k1 := ⟨_, rfl⟩
       try wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       ihave #Hh2 := Hh
       iunfold qpPmPropRoC at Hh2
       icases Hh2 with ⟨-, #Hhc, #Hhpb, -⟩
       iunfold qpPmPropSubs at Hhc
       icases Hhc with ⟨%hs1, %hss, %hps, #HhF, #HhI, #HhCB, #HhSS, #HhEl⟩
       iunfold pbMsg at Hhpb
       icases Hhpb with ⟨-, ⟨%hus, #HhU, #HhUs⟩, -⟩
       ihave #HhSf := qpPm_propFresh_sub pk h hss hps cached $$ HhCB HhSS Hhf
       wp_apply (wp_PropAppend pk DFrac.discard DFrac.discard DFrac.discard DFrac.discard hs1 hss hps hus h b2 _
           cached Hphn) $$ [$Hpkg $HhF $HhI $HhCB $HhSS $HhEl $HhSf $HhU $HhUs $Hb $Hcap]
         as %b3 %err ⟨-, -, -, -, -, -, Hr⟩
       rcases err with ei | _
       · try simp only
         try wp_auto
         iapply HΦ
         iframe
         iintro %h
         cases h
       ihave ⟨Hb, Hcap, %hutfk⟩ := Hr $$ []
       · ipureintro; rfl
       ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       have hlen : (qpPmPropEnc h).length = qpPmPropSize h := qpPmPropEnc_length _
       simp only [List.length_append, hlen] at Hb2l Hb3l
       wp_if_destruct
       rotate_left
       · wp_alloc pe as Hpe
         try wp_auto
         iapply HΦ
         iframe
         iintro %He
         simp [interface.mkOk] at He
       have hk1 : sint.Z kv1 = qpPmPropSize h := by
         clear_props_except? [hkv1, Hwf, Hbl, hlen, Hb2l, Hb3l, Hif]; word
       all_goals (try wp_auto))
  -- `S`, joined at `qpPmPreB` (in each `P` case): the elements are proved once per case
  all_goals
    wp_join iprop(∃ bc : GoSlice, b_ptr ↦ bc ∗ bc ↦* (bs ++ qpPmPreB rc) ∗
        ownSliceCap w8 bc (DFrac.own 1) ∗ m_ptr ↦ l ∗
        l.[raxos.replica.src.ProposerMessage, go!"S"] ↦{dq} z) at next with [b Hb Hcap m HF3]
        as ⟨%bc4, b, Hb, Hcap, m, HF3⟩
  all_goals try
    (fail_if_success iclear HΦ
     wp_if_destruct
     all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                     wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                     try wp_auto))
     all_goals
      wp_join_done
      iexists _
      try rw [← hkv1]
      try rw [qpPm_uint_nat_of_sint _ _ hk1]
      subst hrc
      simp only [qpPmPreB, List.append_assoc]
      try simp only [show (W64 0 : w64) = 0 from rfl] at *
      try (have hz : ¬ z = 0 := by assumption
           rw [if_neg hz])
      try (have hz : z = 0 := by assumption
           rw [if_pos hz])
      try simp only [ite_true, ↓reduceIte]
      try simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil,
        show uint.nat (W64 3) = 3 from rfl, show uint.nat (W64 4) = 4 from rfl, show uint.nat (W64 0) = 0 from rfl]
      iframe
     done)
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS" ∷ ss ↦*{ds} ps ∗ "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "%Hok" ∷ ⌜∀ k ∈ ks.take j, ∀ s ∈ k.ids, models_lab.pbcodec.utf8Valid s = true⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ qpPmPreB rc ++ (ks.take j).flatMap (qpPmSlotRec 5)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) : IProp GF)
        $$ [i b e HS Hb Hcap]
    · iexists 0, _, _
      subst hrc
      simp only [qpPmPreB, List.take_zero, List.flatMap_nil, List.append_nil, List.append_assoc]
      try rw [← hkv1, qpPm_uint_nat_of_sint _ _ hk1]
      try simp only [show (W64 0 : w64) = 0 from rfl] at *
      try (have hz : ¬ z = 0 := by assumption
           rw [if_neg hz])
      try (have hz : z = 0 := by assumption
           rw [if_pos hz])
      try simp only [ite_true, ↓reduceIte]
      try simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil,
        show uint.nat (W64 1) = 1 from rfl, show uint.nat (W64 2) = 2 from rfl,
        show uint.nat (W64 3) = 3 from rfl, show uint.nat (W64 4) = 4 from rfl, show uint.nat (W64 0) = 0 from rfl]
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
      have hen' : rc.slots[j]? = some en := by subst hrc; exact hen
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => qpPmSlotRoC (GF := GF) a b) hp hen $$ Hks
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps ds p h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_SlotSize p en cached false) $$ [$Hpkg $Hx] as %kw ⟨-, -⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
      obtain ⟨kwv, hkwv⟩ : ∃ x, x = kw := ⟨_, rfl⟩
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      ihave #Hx2 := Hx
      iunfold qpPmSlotRoC at Hx2
      icases Hx2 with ⟨%Hpn, #Hkc, #Hkpb, -⟩
      iunfold qpPmSlotCells at Hkc
      icases Hkc with ⟨%ks1, #Hkf, #HkS⟩
      iunfold pbMsg at Hkpb
      icases Hkpb with ⟨-, ⟨%kus, #HkU, #HkUs⟩, -⟩
      by_cases hutfk : ∀ s ∈ en.ids, models_lab.pbcodec.utf8Valid s = true
      · wp_apply (wp_SlotAppend p DFrac.discard DFrac.discard DFrac.discard ks1 kus en b2 _ cached Hpn hutfk)
          $$ [$Hkf $HkS $HkU $HkUs $Hb $Hcap] as %b3 ⟨-, -, -, -, Hb, Hcap, Hk1⟩
        ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
        try wp_auto
        have hlen : (qpPmSlotEnc en).length = qpPmSlotSize en := qpPmSlotEnc_length _
        simp only [List.length_append, hlen] at Hb2l Hb3l
        wp_if_destruct
        rotate_left
        · wp_alloc pe as Hpe
          try wp_auto
          wp_for_post
          iapply HΦ
          iframe
          iintro %He
          simp [interface.mkOk] at He
        have hkw : sint.Z kwv = qpPmSlotSize en := by
          clear_props_except? [hkwv, Hwf, hlen, Hb2l, Hb3l, Hif]; word
        rw [← hkwv, qpPm_uint_nat_of_sint _ _ hkw]
        try wp_auto
        wp_for_post
        iframe
        iexists (j + 1), _, p
        rw [hw]
        have hlist : bs ++ qpPmPreB rc ++ (ks.take (j + 1)).flatMap (qpPmSlotRec 5) =
            bs ++ qpPmPreB rc ++ (ks.take j).flatMap (qpPmSlotRec 5) ++ Wire.tag 5 2 ++ varintEnc (qpPmSlotSize en) ++
              qpPmSlotEnc en := by
          rw [flatMap_qpPmSlotRec_take_succ 5 ks j en hen]
          simp only [qpPmSlotRec, List.append_assoc]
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
        wp_apply (wp_SlotAppendFail p DFrac.discard DFrac.discard DFrac.discard ks1 kus en b2 _ cached Hpn)
          $$ [$Hkf $HkS $HkU $HkUs $Hb $Hcap] as %b3 %err ⟨-, -, -, -, Hbuf, Hk1, %Herr⟩
        have hne : err ≠ GoInterface.nil := fun h => hutfk (Herr h)
        obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
          cases err
          · exact ⟨_, rfl⟩
          · exact absurd rfl hne
        try simp only
        try wp_auto
        wp_for_post
        iapply HΦ
        iframe
        iintro %h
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
      try wp_auto
      iapply HΦ
      iframe HF1 HF2 HP0 HF3 HP HS HU HUs
      iintro -
      subst hrc
      rw [qpPmEnc_preB]
      simp only [List.append_assoc]
      iframe
      ipureintro
      refine ⟨?_, Hok⟩
      intro k' hk'
      cases hk' <;> assumption

end proof

end EtcdGrove
end Perennial

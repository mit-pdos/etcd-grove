/-
The proof of `QuePaxa/Spec/raxos/replica/src/ProposerMessage_ClientBatch__PbModelAppend.lean` (`LeaseLeasesResponse`'s without its
`Header`): a range loop over `Messages`: each element's tag, its size (`ProposerMessage_ClientBatch_SingleMessage`'s
`PbModelSize(cached)`, under its witness when cached: so exact) and its encoding (`ProposerMessage_ClientBatch_SingleMessage`'s
`PbModelAppend`, its `ids` valid UTF-8 by the premise: no error), whose length is that size, so the size check
passes; then the unknown fields; `qpPmBatchEnc_unfold`.
-/
module

public import Proof.AbstractBullets
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_ClientBatch__PbModelAppend
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint
public import Net.Spec.models_lab.pbcodec.AppendString
public import Net.Spec.models_lab.pbcodec.ValidString
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base
public import Net.Proof.models_lab.pbcodec.WireDefs
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage__PbModelSize
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage__PbModelAppend
public import Proof.go_etcd_io.raft.v3.PbEncLoop
public import Proof.github_com.mit_pdos.etcd_grove.OmegaOnly
public import Proof.github_com.mit_pdos.etcd_grove.ClearPropsLenient

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -8% of this module's CPU (2026-12-23; notes/STATUS.md, "Build performance (2026-12-23)").
set_option abstractBullets 20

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

theorem qpPmBatchSubFresh_kv2 (ps : List Loc) (c : QpPmBatchC) (j : Nat) (p : Loc) (k : QpPmSingleC)
    (hp : ps[j]? = some p) (hk : c.msgs[j]? = some k) (fr : Bool) :
    (if fr then qpPmBatchSubFresh (GF := GF) ps c else True) ⊢ (if fr then qpPmSingleFresh p k else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold qpPmBatchSubFresh
    iintro #H
    iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => qpPmSingleFresh (GF := GF) a b) hp hk)
    iexact H

instance qpPmBatch_ite_persistent2 (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem qpPmBatch_uint_nat_of_sint (X : w64) (n : Nat) (h : sint.Z X = n) : uint.nat X = n := by word

theorem qpPmSingleRecSize_bound (c : QpPmBatchC) (j : Nat) (k : QpPmSingleC) (hk : c.msgs[j]? = some k) (n : Nat)
    (hb : n + qpPmBatchSize c < 2 ^ 48) : qpPmSingleSize k < 2 ^ 48 := by
  have := qpPmSingleRepSize_mem_le c.msgs k (List.mem_of_getElem? hk)
  unfold qpPmSingleRecSize at this
  unfold qpPmBatchSize at hb
  omega

/-- The bytes before the elements: `Sender`'s. -/
def qpPmBatchPreB (c : QpPmBatchC) : List w8 :=
  if c.sender = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat c.sender)

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem QpxProposerMessage_ClientBatch.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_SlotSize : QpxProposerMessage_ClientBatch_SingleMessage.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SlotAppend : QpxProposerMessage_ClientBatch_SingleMessage.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG)) :
    QpxProposerMessage_ClientBatch.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l dq ds du ss ps us c b bs cached Hl hutf hbnd
  wp_start as ⟨HSe, HId, HP, HS, #Hks, #Hsf, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hn2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have hn3 : uint.nat (W64 3) < 2 ^ 61 := by decide
  have ht0 : uint.nat (W64 0) < 8 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  have hbnd' := hbnd
  rcases c with ⟨x, ks, e, u⟩
  simp only at Hll hbnd hutf
  -- `Sender`
  wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                  ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                  wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                  ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                  try wp_auto))
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS" ∷ ss ↦*{ds} ps ∗ "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ qpPmBatchPreB rc ++ (ks.take j).flatMap (qpPmSingleRec 2)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc : IProp GF)
        $$ [i b e HS Hb Hcap Hkp]
    · iexists 0, _, _
      subst hrc
      simp only [qpPmBatchPreB, List.take_zero, List.flatMap_nil, List.append_nil, List.append_assoc]
      try (have hx : ¬ x = 0 := by assumption
           rw [if_neg hx])
      try (have hx : x = 0 := Hif
           rw [if_pos hx])
      try simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil,
        show uint.nat (W64 1) = 1 from rfl, show uint.nat (W64 0) = 0 from rfl]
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
      have hen' : rc.msgs[j]? = some en := by subst hrc; exact hen
      have hkb : qpPmSingleSize en < 2 ^ 48 := qpPmSingleRecSize_bound rc j en hen' bs.length (by subst hrc; exact hbnd')
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => qpPmSingleRoC (GF := GF) a b) hp hen $$ Hks
      ihave #Hxf := qpPmBatchSubFresh_kv2 ps rc j p en hp hen' cached $$ [Hsf]
      · subst hrc; iexact Hsf
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps ds p h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_SlotSize p en cached cached) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, -⟩
      have hkw : sint.Z kw = qpPmSingleSize en := Hkw (by cases cached <;> simp) (by omega)
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
      ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      ihave #Hx2 := Hx
      iunfold qpPmSingleRoC at Hx2
      icases Hx2 with ⟨%Hpn, #Hkc, #Hkpb, -⟩
      iunfold qpPmSingleCells at Hkc
      iunfold pbMsg at Hkpb
      icases Hkpb with ⟨-, ⟨%kus, #HkU, #HkUs⟩, -⟩
      have hutfk : models_lab.pbcodec.utf8Valid en.name = true :=
        hutf.2 en (List.mem_of_getElem? hen)
      wp_apply (wp_SlotAppend p DFrac.discard DFrac.discard kus en b2 _ cached Hpn hutfk)
        $$ [$Hkc $HkU $HkUs $Hb $Hcap] as %b3 ⟨-, -, -, Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hk $Hk1]
      ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      have hlen : (qpPmSingleEnc en).length = qpPmSingleSize en := qpPmSingleEnc_length _
      simp only [List.length_append, hlen] at Hb2l Hb3l
      rw [qpPmBatch_uint_nat_of_sint _ _ hkw]
      wp_if_destruct
      rotate_left
      · (exfalso; (clear_props_except [Hwf, hc, h0, hkb, hkw, hlen, Hb2l, Hb3l, Hif]; word))
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      have hlist : bs ++ qpPmBatchPreB rc ++ (ks.take (j + 1)).flatMap (qpPmSingleRec 2) =
          bs ++ qpPmBatchPreB rc ++ (ks.take j).flatMap (qpPmSingleRec 2) ++ Wire.tag 2 2 ++
            varintEnc (qpPmSingleSize en) ++ qpPmSingleEnc en := by
        rw [flatMap_qpPmSingleRec_take_succ 2 ks j en hen]
        simp only [qpPmSingleRec, List.append_assoc]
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
      -- `Id` (valid UTF-8: the check passes)
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
      wp_if_destruct
      all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                      ihave Hk := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hk $Hk4]
                      wp_apply wp_AppendString $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                      ihave Hk := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hk $Hk5]
                      wp_apply wp_ValidString
                      rw [hutf.1]
                      try wp_auto))
      -- the unknown fields, then the result
      all_goals
        wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
        ihave Hk := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hk $Hk1']
        try wp_auto
        iapply HΦ
        subst hrc
        rw [qpPmBatchEnc_unfold]
        simp only [qpPmBatchPreB]
        try (have he : ¬ e = [] := by
               have : e.length ≠ 0 := by (clear_props_except [Hsl0, Hif]; word)
               intro h; rw [h] at this; exact this rfl
             rw [if_neg he])
        try (have he : e = [] := by
               have : e.length = 0 := by (clear_props_except [Hsl0, Hif]; word)
               exact List.eq_nil_of_length_eq_zero this
             rw [if_pos he])
        try simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil,
          show uint.nat (W64 3) = 3 from rfl, show uint.nat (W64 2) = 2 from rfl]
        iframe

set_option maxHeartbeats 400000000 in
/-- `specFail`: at any content, `nil` only if `Id` and every message's `Message` are valid UTF-8 (`wp_proof`'s
code path; per message, the success spec when valid, its `specFail` when not, whose error is returned from the
loop at once; a failing check on `Id` returning the error). -/
theorem QpxProposerMessage_ClientBatch.PbModelAppend.wp_proofFail
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_SlotSize : QpxProposerMessage_ClientBatch_SingleMessage.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SlotAppend : QpxProposerMessage_ClientBatch_SingleMessage.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_SlotAppendFail : QpxProposerMessage_ClientBatch_SingleMessage.PbModelAppend.specFail (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG)) :
    QpxProposerMessage_ClientBatch.PbModelAppend.specFail (GF := GF) (hG := hG) := by
  intro l dq ds du ss ps us c b bs cached Hl hbnd
  wp_start as ⟨HSe, HId, HP, HS, #Hks, #Hsf, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hn2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have hn3 : uint.nat (W64 3) < 2 ^ 61 := by decide
  have ht0 : uint.nat (W64 0) < 8 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  have hbnd' := hbnd
  rcases c with ⟨x, ks, e, u⟩
  simp only at Hll hbnd
  -- `Sender`
  wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                  ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                  wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                  ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                  try wp_auto))
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS" ∷ ss ↦*{ds} ps ∗ "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "%Hok" ∷ ⌜∀ k ∈ ks.take j, models_lab.pbcodec.utf8Valid k.name = true⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ qpPmBatchPreB rc ++ (ks.take j).flatMap (qpPmSingleRec 2)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc : IProp GF)
        $$ [i b e HS Hb Hcap Hkp]
    · iexists 0, _, _
      subst hrc
      simp only [qpPmBatchPreB, List.take_zero, List.flatMap_nil, List.append_nil, List.append_assoc]
      try (have hx : ¬ x = 0 := by assumption
           rw [if_neg hx])
      try (have hx : x = 0 := Hif
           rw [if_pos hx])
      try simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil,
        show uint.nat (W64 1) = 1 from rfl, show uint.nat (W64 0) = 0 from rfl]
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
      have hen' : rc.msgs[j]? = some en := by subst hrc; exact hen
      have hkb : qpPmSingleSize en < 2 ^ 48 := qpPmSingleRecSize_bound rc j en hen' bs.length (by subst hrc; exact hbnd')
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => qpPmSingleRoC (GF := GF) a b) hp hen $$ Hks
      ihave #Hxf := qpPmBatchSubFresh_kv2 ps rc j p en hp hen' cached $$ [Hsf]
      · subst hrc; iexact Hsf
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps ds p h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_SlotSize p en cached cached) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, -⟩
      have hkw : sint.Z kw = qpPmSingleSize en := Hkw (by cases cached <;> simp) (by omega)
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
      ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      ihave #Hx2 := Hx
      iunfold qpPmSingleRoC at Hx2
      icases Hx2 with ⟨%Hpn, #Hkc, #Hkpb, -⟩
      iunfold qpPmSingleCells at Hkc
      iunfold pbMsg at Hkpb
      icases Hkpb with ⟨-, ⟨%kus, #HkU, #HkUs⟩, -⟩
      by_cases hutfk : models_lab.pbcodec.utf8Valid en.name = true
      · wp_apply (wp_SlotAppend p DFrac.discard DFrac.discard kus en b2 _ cached Hpn hutfk)
          $$ [$Hkc $HkU $HkUs $Hb $Hcap] as %b3 ⟨-, -, -, Hb, Hcap, Hk1⟩
        ihave Hk := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hk $Hk1]
        ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
        try wp_auto
        have hlen : (qpPmSingleEnc en).length = qpPmSingleSize en := qpPmSingleEnc_length _
        simp only [List.length_append, hlen] at Hb2l Hb3l
        rw [qpPmBatch_uint_nat_of_sint _ _ hkw]
        wp_if_destruct
        rotate_left
        · (exfalso; (clear_props_except [Hwf, hc, h0, hkb, hkw, hlen, Hb2l, Hb3l, Hif]; word))
        try wp_auto
        wp_for_post
        iframe
        iexists (j + 1), _, p
        rw [hw]
        have hlist : bs ++ qpPmBatchPreB rc ++ (ks.take (j + 1)).flatMap (qpPmSingleRec 2) =
            bs ++ qpPmBatchPreB rc ++ (ks.take j).flatMap (qpPmSingleRec 2) ++ Wire.tag 2 2 ++
              varintEnc (qpPmSingleSize en) ++ qpPmSingleEnc en := by
          rw [flatMap_qpPmSingleRec_take_succ 2 ks j en hen]
          simp only [qpPmSingleRec, List.append_assoc]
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
      · -- an invalid message: its append fails, and its error is returned from inside the loop
        wp_apply (wp_SlotAppendFail p DFrac.discard DFrac.discard kus en b2 _ cached Hpn)
          $$ [$Hkc $HkU $HkUs $Hb $Hcap] as %b3 %err ⟨-, -, -, Hbuf, Hk1, %Herr⟩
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
      rw [List.take_length]
      try wp_auto
      rw [List.take_length] at Hok
      -- `Id`: a failing check returns the error
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
      wp_if_destruct
      · wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
        ihave Hk := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hk $Hk4]
        wp_apply wp_AppendString $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
        ihave Hk := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hk $Hk5]
        wp_apply wp_ValidString
        cases hv : models_lab.pbcodec.utf8Valid e
        · try rw [hv]
          try wp_auto
          wp_alloc pe as Hpe
          try wp_auto
          iapply HΦ
          iframe
          ipureintro
          intro h
          simp [interface.mkOk] at h
        · try rw [hv]
          try wp_auto
          wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
          ihave Hk := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hk $Hk1']
          try wp_auto
          iapply HΦ
          iframe
          ipureintro
          intro _
          exact ⟨rfl, Hok⟩
      · wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
        ihave Hk := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hk $Hk1']
        try wp_auto
        iapply HΦ
        iframe
        ipureintro
        intro _
        have he : e = [] := by
          have : e.length = 0 := by have := ‹¬sint.Z (W64 0) < sint.Z (W64 ↑e.length)›; word
          exact List.eq_nil_of_length_eq_zero this
        subst he
        exact ⟨rfl, Hok⟩

/-! ## At every size (`specExact`): the same path, a sub-message's size known only once compared with what was appended -/

set_option maxHeartbeats 400000000 in
theorem QpxProposerMessage_ClientBatch.PbModelAppend.wp_proofExact
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_SlotSize : QpxProposerMessage_ClientBatch_SingleMessage.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SlotAppend : QpxProposerMessage_ClientBatch_SingleMessage.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_SlotAppendFail : QpxProposerMessage_ClientBatch_SingleMessage.PbModelAppend.specFail (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG)) :
    QpxProposerMessage_ClientBatch.PbModelAppend.specExact (GF := GF) (hG := hG) := by
  intro l dq ds du ss ps us c b bs cached Hl
  wp_start as ⟨HSe, HId, HP, HS, #Hks, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hn2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have hn3 : uint.nat (W64 3) < 2 ^ 61 := by decide
  have ht0 : uint.nat (W64 0) < 8 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨x, ks, e, u⟩
  simp only at Hll
  -- `Sender`
  wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                  ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                  wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                  ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                  try wp_auto))
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS" ∷ ss ↦*{ds} ps ∗ "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "%Hok" ∷ ⌜∀ k ∈ ks.take j, models_lab.pbcodec.utf8Valid k.name = true⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ qpPmBatchPreB rc ++ (ks.take j).flatMap (qpPmSingleRec 2)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc : IProp GF)
        $$ [i b e HS Hb Hcap Hkp]
    · iexists 0, _, _
      subst hrc
      simp only [qpPmBatchPreB, List.take_zero, List.flatMap_nil, List.append_nil, List.append_assoc]
      try (have hx : ¬ x = 0 := by assumption
           rw [if_neg hx])
      try (have hx : x = 0 := Hif
           rw [if_pos hx])
      try simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil,
        show uint.nat (W64 1) = 1 from rfl, show uint.nat (W64 0) = 0 from rfl]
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
      have hen' : rc.msgs[j]? = some en := by subst hrc; exact hen
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => qpPmSingleRoC (GF := GF) a b) hp hen $$ Hks
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps ds p h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_SlotSize p en cached false) $$ [$Hpkg $Hx] as %kw ⟨-, -⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
      obtain ⟨kwv, hkwv⟩ : ∃ x, x = kw := ⟨_, rfl⟩
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
      ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      ihave #Hx2 := Hx
      iunfold qpPmSingleRoC at Hx2
      icases Hx2 with ⟨%Hpn, #Hkc, #Hkpb, -⟩
      iunfold qpPmSingleCells at Hkc
      iunfold pbMsg at Hkpb
      icases Hkpb with ⟨-, ⟨%kus, #HkU, #HkUs⟩, -⟩
      by_cases hutfk : models_lab.pbcodec.utf8Valid en.name = true
      · wp_apply (wp_SlotAppend p DFrac.discard DFrac.discard kus en b2 _ cached Hpn hutfk)
          $$ [$Hkc $HkU $HkUs $Hb $Hcap] as %b3 ⟨-, -, -, Hb, Hcap, Hk1⟩
        ihave Hk := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hk $Hk1]
        ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
        try wp_auto
        have hlen : (qpPmSingleEnc en).length = qpPmSingleSize en := qpPmSingleEnc_length _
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
        have hkw : sint.Z kwv = qpPmSingleSize en := by
          clear_props_except? [hkwv, Hwf, hlen, Hb2l, Hb3l, Hif]; word
        rw [← hkwv, qpPmBatch_uint_nat_of_sint _ _ hkw]
        try wp_auto
        wp_for_post
        iframe
        iexists (j + 1), _, p
        rw [hw]
        have hlist : bs ++ qpPmBatchPreB rc ++ (ks.take (j + 1)).flatMap (qpPmSingleRec 2) =
            bs ++ qpPmBatchPreB rc ++ (ks.take j).flatMap (qpPmSingleRec 2) ++ Wire.tag 2 2 ++
              varintEnc (qpPmSingleSize en) ++ qpPmSingleEnc en := by
          rw [flatMap_qpPmSingleRec_take_succ 2 ks j en hen]
          simp only [qpPmSingleRec, List.append_assoc]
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
      · -- an invalid message: its append fails, and its error is returned from inside the loop
        wp_apply (wp_SlotAppendFail p DFrac.discard DFrac.discard kus en b2 _ cached Hpn)
          $$ [$Hkc $HkU $HkUs $Hb $Hcap] as %b3 %err ⟨-, -, -, Hbuf, Hk1, %Herr⟩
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
        iintro %h
        exact absurd h hne
    · have hc := rangeIdx_end j ss.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = ks.length := by omega
      subst hjl
      rw [List.take_length]
      try wp_auto
      rw [List.take_length] at Hok
      -- `Id`: a failing check returns the error
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
      wp_if_destruct
      · wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
        ihave Hk := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hk $Hk4]
        wp_apply wp_AppendString $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
        ihave Hk := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hk $Hk5]
        wp_apply wp_ValidString
        cases hv : models_lab.pbcodec.utf8Valid e
        · try rw [hv]
          try wp_auto
          wp_alloc pe as Hpe
          try wp_auto
          iapply HΦ
          iframe
          iintro %h
          simp [interface.mkOk] at h
        · try rw [hv]
          try wp_auto
          wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
          ihave Hk := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hk $Hk1']
          try wp_auto
          have he : ¬ e = [] := by
            have : e.length ≠ 0 := by (clear_props_except [Hsl0, Hif]; word)
            intro h; rw [h] at this; exact this rfl
          iapply HΦ
          iframe HSe HId HP HS HU HUs
          iintro -
          have hb : bs ++ qpPmBatchPreB rc ++ ks.flatMap (qpPmSingleRec 2) ++ Wire.tag (uint.nat (W64 3)) (uint.nat (W64 2)) ++ Wire.FVal.payload (.len e) ++ u = bs ++ qpPmBatchEnc ⟨x, ks, e, u⟩ := by
            subst hrc
            rw [qpPmBatchEnc_unfold]
            simp only [qpPmBatchPreB]
            rw [if_neg he]
            simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil,
              show uint.nat (W64 3) = 3 from rfl, show uint.nat (W64 2) = 2 from rfl]
          rw [← hb]
          iframe
          ipureintro
          exact ⟨rfl, Hok⟩
      · wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
        ihave Hk := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hk $Hk1']
        try wp_auto
        have he : e = [] := by
          have : e.length = 0 := by (clear_props_except [Hsl0, Hif]; word)
          exact List.eq_nil_of_length_eq_zero this
        iapply HΦ
        iframe HSe HId HP HS HU HUs
        iintro -
        have hb : bs ++ qpPmBatchPreB rc ++ ks.flatMap (qpPmSingleRec 2) ++ u = bs ++ qpPmBatchEnc ⟨x, ks, e, u⟩ := by
          subst hrc
          rw [qpPmBatchEnc_unfold]
          simp only [qpPmBatchPreB]
          rw [if_pos he]
          simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil,
            show uint.nat (W64 3) = 3 from rfl, show uint.nat (W64 2) = 2 from rfl]
        rw [← hb]
        iframe
        ipureintro
        subst he
        exact ⟨rfl, Hok⟩

end proof

end EtcdGrove
end Perennial

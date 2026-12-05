/-
The proof of `QuePaxa/Spec/raxos/replica/src/RecorderResponse_Proposal__PbModelAppend.lean`: `Priority`, `ProposerId` and `ThreadId` (each tag and varint, if non-zero:
`AppendTag`, `AppendVarint`), a range loop over `Ids` (as
`LeaseTimeToLiveResponse`'s over `Keys`): each element's tag (`pbcodec.AppendTag`), length and bytes
(`AppendString`), its UTF-8 check passing (the premise: `ValidString`); then the unknown fields;
`qpRrPropEnc_unfold`.
-/
module

public import QuePaxa.Spec.raxos.replica.src.RecorderResponse_Proposal__PbModelAppend
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendString
public import Net.Spec.models_lab.pbcodec.AppendVarint
public import Net.Spec.models_lab.pbcodec.ValidString
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Proof.go_etcd_io.raft.v3.PbEncLoop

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

set_option goose.wp.extras true

/-- The bytes before the elements: the scalars'. -/
def qpRrPropPreB (c : QpRrPropC) : List w8 :=
  (if c.priority = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat c.priority)) ++
  (if c.proposerId = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat c.proposerId)) ++
  (if c.threadId = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.threadId))

set_option maxHeartbeats 400000000 in
theorem QpxRecorderResponse_Proposal.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG)) :
    QpxRecorderResponse_Proposal.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l dq d1 du s1 us c b bs cached Hl hutf
  wp_start as ⟨Hf, HS, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  iunfold qpRrPropFields at Hf
  icases Hf with ⟨HF1, HF2, HF3, HF4⟩
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hn2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have hn3 : uint.nat (W64 3) < 2 ^ 61 := by decide
  have hn4 : uint.nat (W64 4) < 2 ^ 61 := by decide
  have ht0 : uint.nat (W64 0) < 8 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨x, y, z, kl, u⟩
  simp only at hutf Hsl ⊢
  -- `Priority`
  wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                  ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                  wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                  ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                  try wp_auto))
  -- `ProposerId`
  all_goals wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                  ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                  wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                  ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                  try wp_auto))
  -- `ThreadId`
  all_goals wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                  ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                  wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                  ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                  try wp_auto))
  -- `Ids`
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : GoString), "i" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS" ∷ s1 ↦*{d1} kl ∗ "%Hj" ∷ ⌜j ≤ kl.length⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ qpRrPropPreB rc ++ (kl.take j).flatMap (bytesRec 4)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc : IProp GF)
        $$ [i b e HS Hb Hcap Hkp]
    · iexists 0, _, _
      subst hrc
      simp only [qpRrPropPreB, List.take_zero, List.flatMap_nil, List.append_nil, List.append_assoc]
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
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j s1.len Hsl.2 (by omega)
      try simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨en, hen⟩ : ∃ en, kl[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      wp_apply (wp_load_slice_index (V := GoString) s1 (sint.Z (W64 (j : Int))) kl d1 en h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hen
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_AppendString $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_ValidString
      have hv : models_lab.pbcodec.utf8Valid en = true := hutf en (List.mem_of_getElem? hen)
      rw [hv]
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, en
      rw [hw]
      have hlist : bs ++ qpRrPropPreB rc ++ (kl.take (j + 1)).flatMap (bytesRec 4) =
          bs ++ qpRrPropPreB rc ++ (kl.take j).flatMap (bytesRec 4) ++ Wire.tag 4 2 ++ Wire.FVal.payload (.len en) := by
        rw [flatMap_bytesRec_take_succ 4 kl j en hen]
        simp only [bytesRec, Wire.FVal.payload, List.append_assoc]
      rw [hlist]
      try simp only [show uint.nat (W64 4) = 4 from rfl, show uint.nat (W64 2) = 2 from rfl]
      iframe
      ipureintro; exact hj
    · have hc := rangeIdx_end j s1.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = kl.length := by omega
      subst hjl
      rw [List.take_length]
      try wp_auto
      -- the unknown fields, then the result
      all_goals
        wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
        ihave Hk := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hk $Hk1']
        try wp_auto
        iapply HΦ
        subst hrc
        iunfold qpRrPropFields
        rw [qpRrPropEnc_unfold]
        simp only [qpRrPropPreB]
        try simp only [List.append_assoc]
        iframe

set_option maxHeartbeats 400000000 in
/-- `specFail`: at any content, `nil` only if every `Ids` element is valid UTF-8 (`wp_proof`'s code
path, the loop invariant also saying the elements done are valid, a failing check returning from the loop at
once). -/
theorem QpxRecorderResponse_Proposal.PbModelAppend.wp_proofFail
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG)) :
    QpxRecorderResponse_Proposal.PbModelAppend.specFail (GF := GF) (hG := hG) := by
  intro l dq d1 du s1 us c b bs cached Hl
  wp_start as ⟨Hf, HS, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  iunfold qpRrPropFields at Hf
  icases Hf with ⟨HF1, HF2, HF3, HF4⟩
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hn2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have hn3 : uint.nat (W64 3) < 2 ^ 61 := by decide
  have hn4 : uint.nat (W64 4) < 2 ^ 61 := by decide
  have ht0 : uint.nat (W64 0) < 8 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨x, y, z, kl, u⟩
  simp only at Hsl ⊢
  -- `Priority`
  wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                  ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                  wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                  ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                  try wp_auto))
  -- `ProposerId`
  all_goals wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                  ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                  wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                  ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                  try wp_auto))
  -- `ThreadId`
  all_goals wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                  ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                  wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                  ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                  try wp_auto))
  -- `Ids`
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : GoString), "i" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS" ∷ s1 ↦*{d1} kl ∗ "%Hj" ∷ ⌜j ≤ kl.length⌝ ∗
        "%Hok" ∷ ⌜∀ s ∈ kl.take j, models_lab.pbcodec.utf8Valid s = true⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ qpRrPropPreB rc ++ (kl.take j).flatMap (bytesRec 4)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc : IProp GF)
        $$ [i b e HS Hb Hcap Hkp]
    · iexists 0, _, _
      subst hrc
      simp only [qpRrPropPreB, List.take_zero, List.flatMap_nil, List.append_nil, List.append_assoc]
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
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j s1.len Hsl.2 (by omega)
      try simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨en, hen⟩ : ∃ en, kl[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      wp_apply (wp_load_slice_index (V := GoString) s1 (sint.Z (W64 (j : Int))) kl d1 en h0) $$ [HS] as HS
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
        iunfold qpRrPropFields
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
      have hlist : bs ++ qpRrPropPreB rc ++ (kl.take (j + 1)).flatMap (bytesRec 4) =
          bs ++ qpRrPropPreB rc ++ (kl.take j).flatMap (bytesRec 4) ++ Wire.tag 4 2 ++ Wire.FVal.payload (.len en) := by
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
      · exact Hok s hs
      · exact hv
    · have hc := rangeIdx_end j s1.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = kl.length := by omega
      subst hjl
      rw [List.take_length] at Hok ⊢
      try wp_auto
      -- the unknown fields, then the result
      all_goals
        wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
        ihave Hk := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hk $Hk1']
        try wp_auto
        iapply HΦ
        iunfold qpRrPropFields
        iframe
        try (ipureintro
             intro _
             exact Hok)

end proof

end EtcdGrove
end Perennial

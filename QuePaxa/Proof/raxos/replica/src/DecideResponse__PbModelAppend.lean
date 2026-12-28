/-
The proof of `QuePaxa/Spec/raxos/replica/src/DecideResponse__PbModelAppend.lean` (`Decisions`', the elements
`ClientBatch`es): a range loop over `ClientBatches`: each element's tag, its size (`DecideResponse_ClientBatch`'s
`PbModelSize(cached)`, under its witness when cached: so exact) and its encoding (`DecideResponse_ClientBatch`'s
`PbModelAppend`, its `Id` and messages valid UTF-8 by the premise: no error), whose length is that size, so the size check
passes; then the unknown fields; `qpDecRespEnc_unfold`.
-/
module

public import Proof.AbstractBullets
public import QuePaxa.Spec.raxos.replica.src.DecideResponse__PbModelAppend
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint
public import Net.Proof.models_lab.pbcodec.WireDefs
public import QuePaxa.Spec.raxos.replica.src.DecideResponse_ClientBatch__PbModelSize
public import QuePaxa.Spec.raxos.replica.src.DecideResponse_ClientBatch__PbModelAppend
public import Proof.go_etcd_io.raft.v3.PbEncLoop
public import Proof.github_com.mit_pdos.etcd_grove.ClearPropsLenient

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -12.8% of this module's CPU (2026-12-24; notes/STATUS.md, "Build performance (2026-12-24)").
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

theorem qpDecRespSubFresh_kv2 (ps : List Loc) (c : QpDecRespC) (j : Nat) (p : Loc) (k : QpDrBatchC)
    (hp : ps[j]? = some p) (hk : c.batches[j]? = some k) (fr : Bool) :
    (if fr then qpDecRespSubFresh (GF := GF) ps c else True) ⊢ (if fr then guardF (qpDrBatchSize k) (qpDrBatchFresh p k) else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold qpDecRespSubFresh
    iintro #H
    iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => guardF (qpDrBatchSize b) (qpDrBatchFresh (GF := GF) a b)) hp hk)
    iexact H

instance qpDecResp_ite_persistent2 (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem qpDrBatchGuard_elim (p : Loc) (k : QpDrBatchC) (fr : Bool) (h : qpDrBatchSize k < 2 ^ 63) :
    (if fr then guardF (qpDrBatchSize k) (qpDrBatchFresh (GF := GF) p k) else True) ⊢
      (if fr then qpDrBatchFresh p k else True) := by
  cases fr
  · exact .rfl
  · simp only [↓reduceIte]; exact guardF_elim _ _ h

theorem qpDecResp_uint_nat_of_sint (X : w64) (n : Nat) (h : sint.Z X = n) : uint.nat X = n := by word

theorem qpDrBatchRecSize_bound (c : QpDecRespC) (j : Nat) (k : QpDrBatchC) (hk : c.batches[j]? = some k) (n : Nat)
    (hb : n + qpDecRespSize c < 2 ^ 48) : qpDrBatchSize k < 2 ^ 48 := by
  have := qpDrBatchRepSize_mem_le c.batches k (List.mem_of_getElem? hk)
  unfold qpDrBatchRecSize at this
  unfold qpDecRespSize at hb
  omega

theorem qpDrBatchAppend_bound (ks : List QpDrBatchC) (u : List w8) (j : Nat) (k : QpDrBatchC)
    (hk : ks[j]? = some k) (bs tg : List w8) (htg : tg.length = 1) (x : w64) (hx : uint.nat x = qpDrBatchSize k)
    (hb : bs.length + qpDecRespSize ⟨ks, u⟩ < 2 ^ 48) :
    (bs ++ (ks.take j).flatMap (qpDrBatchRec 1) ++ tg ++ varintEnc (uint.nat x)).length + qpDrBatchSize k <
      2 ^ 48 := by
  have h1 := flatMap_qpDrBatchRec_length 1 (by decide) (ks.take j)
  have h2 := qpDrBatchRepSize_take_succ ks j k hk
  have h3 : qpDrBatchRepSize (ks.take (j + 1)) ≤ qpDrBatchRepSize ks := by
    unfold qpDrBatchRepSize
    conv => rhs; rw [← List.take_append_drop (j + 1) ks]
    rw [List.map_append, List.sum_append]; omega
  have h4 := qpDrBatchRec_length 1 (by decide) k
  unfold qpDrBatchRec at h4
  simp only [List.length_append, qpDrBatchEnc_length, Wire.tag_length_small 1 2 (by decide)] at h4
  simp only [List.length_append, h1, htg, hx]
  unfold qpDecRespSize at hb
  simp only at hb
  unfold qpDrBatchRecSize at h2
  have h5 : (varintEnc (qpDrBatchSize k)).length = varintSize (qpDrBatchSize k) := rfl
  omega

/-- An element's witness gives its elements' witnesses (as `qpDrBatchFresh_split`). -/
theorem qpDrBatchFresh_subIf (p : Loc) (k : QpDrBatchC) (ss : GoSlice) (ps : List Loc) (fr : Bool) :
    (p.[raxos.replica.src.DecideResponse_ClientBatch, go!"Messages"] ↦□ ss : IProp GF) -∗ ss ↦*□ ps -∗
      (if fr then qpDrBatchFresh p k else True) -∗ (if fr then qpDrBatchSubFresh ps k else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro - - -
    itrivial
  · simp only [↓reduceIte]
    unfold qpDrBatchFresh
    iintro #HP #HS ⟨-, %ss', %ps', #HP', #HS', #Hsf⟩
    ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
    subst e2
    ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HS HS'
    subst e3
    iexact Hsf

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem QpxDecideResponse.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_SlotSize : QpxDecideResponse_ClientBatch.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SlotAppend : QpxDecideResponse_ClientBatch.PbModelAppend.spec (GF := GF) (hG := hG)) :
    QpxDecideResponse.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l dq ds du ss ps us c b bs cached Hl hutf hbnd
  wp_start as ⟨HP, HS, #Hks, #Hsf, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hn2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have hn5 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have ht0 : uint.nat (W64 0) < 8 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  have hbnd' := hbnd
  rcases c with ⟨ks, u⟩
  simp only at Hll hbnd
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS" ∷ ss ↦*{ds} ps ∗ "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ (ks.take j).flatMap (qpDrBatchRec 1)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc : IProp GF)
        $$ [i b e HS Hb Hcap Hkp]
    · iexists 0, _, _
      subst hrc
      simp only [List.take_zero, List.flatMap_nil, List.append_nil]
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
      have hen' : rc.batches[j]? = some en := by subst hrc; exact hen
      have hkb : qpDrBatchSize en < 2 ^ 48 := qpDrBatchRecSize_bound rc j en hen' bs.length (by subst hrc; exact hbnd')
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => qpDrBatchRoC (GF := GF) a b) hp hen $$ Hks
      ihave #Hxg := qpDecRespSubFresh_kv2 ps rc j p en hp hen' cached $$ [Hsf]
      · subst hrc; iexact Hsf
      ihave #Hxf := qpDrBatchGuard_elim p en cached (by omega) $$ Hxg
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps ds p h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_SlotSize p en cached cached (fun h _ => h)) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, -⟩
      have hkw : sint.Z kw = qpDrBatchSize en := Hkw (by omega)
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
      ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      ihave #Hx2 := Hx
      iunfold qpDrBatchRoC at Hx2
      icases Hx2 with ⟨%Hpn, #Hkc, #Hkpb, -⟩
      iunfold qpDrBatchSubs at Hkc
      icases Hkc with ⟨%kss, %kps, #HkSn, #HkId, #HkMs, #HkSs, #HkEl⟩
      iunfold pbMsg at Hkpb
      icases Hkpb with ⟨-, ⟨%kus, #HkU, #HkUs⟩, -⟩
      ihave #Hksf := qpDrBatchFresh_subIf p en kss kps cached $$ HkMs HkSs Hxf
      have hutfk := hutf en (by subst hrc; exact List.mem_of_getElem? hen)
      have hbk := qpDrBatchAppend_bound ks u j en hen bs (Wire.tag 1 2)
        (Wire.tag_length_small _ _ (by decide)) kw (qpDecResp_uint_nat_of_sint _ _ hkw) hbnd
      wp_apply (wp_SlotAppend p DFrac.discard DFrac.discard DFrac.discard kss kps kus en b2 _ cached Hpn hutfk hbk)
        $$ [$Hpkg $HkSn $HkId $HkMs $HkSs $HkEl $Hksf $HkU $HkUs $Hb $Hcap] as %b3 ⟨-, -, -, -, -, -, Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hk $Hk1]
      ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      have hlen : (qpDrBatchEnc en).length = qpDrBatchSize en := qpDrBatchEnc_length _
      simp only [List.length_append, hlen] at Hb2l Hb3l
      rw [qpDecResp_uint_nat_of_sint _ _ hkw]
      wp_if_destruct
      rotate_left
      · (exfalso; (clear_props_except? [Hwf, hc, h0, hkb, Hkw, hkw, hlen, Hb2l, Hb3l, Hif]; word))
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      have hlist : bs ++ (ks.take (j + 1)).flatMap (qpDrBatchRec 1) =
          bs ++ (ks.take j).flatMap (qpDrBatchRec 1) ++ Wire.tag 1 2 ++ varintEnc (qpDrBatchSize en) ++
            qpDrBatchEnc en := by
        rw [flatMap_qpDrBatchRec_take_succ 1 ks j en hen]
        simp only [qpDrBatchRec, List.append_assoc]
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
      rw [qpDecRespEnc_unfold]
      simp only [List.append_assoc]
      iframe

set_option maxHeartbeats 400000000 in
/-- `specFail`: at any content, `nil` only if the content marshals (`wp_proof`'s code path; per sub-message, the
success spec when it marshals, its `specFail` when not, whose error is returned at once, from inside the loop
for a repeated field). -/
theorem QpxDecideResponse.PbModelAppend.wp_proofFail
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_SlotSize : QpxDecideResponse_ClientBatch.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SlotAppend : QpxDecideResponse_ClientBatch.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_SlotAppendFail : QpxDecideResponse_ClientBatch.PbModelAppend.specFail (GF := GF) (hG := hG)) :
    QpxDecideResponse.PbModelAppend.specFail (GF := GF) (hG := hG) := by
  intro l dq ds du ss ps us c b bs cached Hl hbnd
  wp_start as ⟨HP, HS, #Hks, #Hsf, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hn2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have hn5 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have ht0 : uint.nat (W64 0) < 8 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  have hbnd' := hbnd
  rcases c with ⟨ks, u⟩
  simp only at Hll hbnd
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS" ∷ ss ↦*{ds} ps ∗ "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "%Hok" ∷ ⌜∀ k ∈ ks.take j, (models_lab.pbcodec.utf8Valid k.id = true ∧ ∀ s ∈ k.msgs, models_lab.pbcodec.utf8Valid s.name = true)⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ (ks.take j).flatMap (qpDrBatchRec 1)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc : IProp GF)
        $$ [i b e HS Hb Hcap Hkp]
    · iexists 0, _, _
      subst hrc
      simp only [List.take_zero, List.flatMap_nil, List.append_nil]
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
      have hen' : rc.batches[j]? = some en := by subst hrc; exact hen
      have hkb : qpDrBatchSize en < 2 ^ 48 := qpDrBatchRecSize_bound rc j en hen' bs.length (by subst hrc; exact hbnd')
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => qpDrBatchRoC (GF := GF) a b) hp hen $$ Hks
      ihave #Hxg := qpDecRespSubFresh_kv2 ps rc j p en hp hen' cached $$ [Hsf]
      · subst hrc; iexact Hsf
      ihave #Hxf := qpDrBatchGuard_elim p en cached (by omega) $$ Hxg
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps ds p h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_SlotSize p en cached cached (fun h _ => h)) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, -⟩
      have hkw : sint.Z kw = qpDrBatchSize en := Hkw (by omega)
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
      ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      ihave #Hx2 := Hx
      iunfold qpDrBatchRoC at Hx2
      icases Hx2 with ⟨%Hpn, #Hkc, #Hkpb, -⟩
      iunfold qpDrBatchSubs at Hkc
      icases Hkc with ⟨%kss, %kps, #HkSn, #HkId, #HkMs, #HkSs, #HkEl⟩
      iunfold pbMsg at Hkpb
      icases Hkpb with ⟨-, ⟨%kus, #HkU, #HkUs⟩, -⟩
      ihave #Hksf := qpDrBatchFresh_subIf p en kss kps cached $$ HkMs HkSs Hxf
      have hbk := qpDrBatchAppend_bound ks u j en hen bs (Wire.tag 1 2)
        (Wire.tag_length_small _ _ (by decide)) kw (qpDecResp_uint_nat_of_sint _ _ hkw) hbnd
      by_cases hutfk : (models_lab.pbcodec.utf8Valid en.id = true ∧ ∀ s ∈ en.msgs, models_lab.pbcodec.utf8Valid s.name = true)
      · wp_apply (wp_SlotAppend p DFrac.discard DFrac.discard DFrac.discard kss kps kus en b2 _ cached Hpn hutfk hbk)
          $$ [$Hpkg $HkSn $HkId $HkMs $HkSs $HkEl $Hksf $HkU $HkUs $Hb $Hcap] as %b3 ⟨-, -, -, -, -, -, Hb, Hcap, Hk1⟩
        ihave Hk := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hk $Hk1]
        ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
        try wp_auto
        have hlen : (qpDrBatchEnc en).length = qpDrBatchSize en := qpDrBatchEnc_length _
        simp only [List.length_append, hlen] at Hb2l Hb3l
        rw [qpDecResp_uint_nat_of_sint _ _ hkw]
        wp_if_destruct
        rotate_left
        · (exfalso; (clear_props_except? [Hwf, hc, h0, hkb, Hkw, hkw, hlen, Hb2l, Hb3l, Hif]; word))
        try wp_auto
        wp_for_post
        iframe
        iexists (j + 1), _, p
        rw [hw]
        have hlist : bs ++ (ks.take (j + 1)).flatMap (qpDrBatchRec 1) =
            bs ++ (ks.take j).flatMap (qpDrBatchRec 1) ++ Wire.tag 1 2 ++ varintEnc (qpDrBatchSize en) ++
              qpDrBatchEnc en := by
          rw [flatMap_qpDrBatchRec_take_succ 1 ks j en hen]
          simp only [qpDrBatchRec, List.append_assoc]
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
      exact Hok

/-! ## At every size (`specExact`): the same path, a sub-message's size known only once compared with what was appended -/

set_option maxHeartbeats 400000000 in
theorem QpxDecideResponse.PbModelAppend.wp_proofExact
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_SlotSize : QpxDecideResponse_ClientBatch.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SlotAppend : QpxDecideResponse_ClientBatch.PbModelAppend.specExact (GF := GF) (hG := hG)) :
    QpxDecideResponse.PbModelAppend.specExact (GF := GF) (hG := hG) := by
  intro l dq ds du ss ps us c b bs cached Hl
  wp_start as ⟨HP, HS, #Hks, #Hsf, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hn2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have hn5 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have ht0 : uint.nat (W64 0) < 8 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨ks, u⟩
  simp only at Hll
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS" ∷ ss ↦*{ds} ps ∗ "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "%Hok" ∷ ⌜∀ k ∈ ks.take j, (models_lab.pbcodec.utf8Valid k.id = true ∧ ∀ s ∈ k.msgs, models_lab.pbcodec.utf8Valid s.name = true)⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ (ks.take j).flatMap (qpDrBatchRec 1)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) : IProp GF)
        $$ [i b e HS Hb Hcap]
    · iexists 0, _, _
      subst hrc
      simp only [List.take_zero, List.flatMap_nil, List.append_nil]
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
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => qpDrBatchRoC (GF := GF) a b) hp hen $$ Hks
      ihave #Hxg := qpDecRespSubFresh_kv2 ps rc j p en hp hen' cached $$ [Hsf]
      · subst hrc; iexact Hsf
      ihave #Hxf := guardF_ite cached (qpDrBatchSize en) (qpDrBatchFresh p en) $$ Hxg
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps ds p h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_SlotSize p en cached (cached && decide (qpDrBatchSize en < 2 ^ 63)) (fun h h' => guardFr h h'))
        $$ [$Hpkg $Hx $Hxf] as %kw ⟨-, -⟩
      obtain ⟨kwv, hkwv⟩ : ∃ x, x = kw := ⟨_, rfl⟩
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      ihave #Hx2 := Hx
      iunfold qpDrBatchRoC at Hx2
      icases Hx2 with ⟨%Hpn, #Hkc, #Hkpb, -⟩
      iunfold qpDrBatchSubs at Hkc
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
        iframe
        iintro %h
        cases h
      ihave ⟨Hb, Hcap, %hutfk⟩ := Hr $$ []
      · ipureintro; rfl
      ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      have hlen : (qpDrBatchEnc en).length = qpDrBatchSize en := qpDrBatchEnc_length _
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
      have hkw : sint.Z kwv = qpDrBatchSize en := by
        clear_props_except? [hkwv, Hwf, hlen, Hb2l, Hb3l, Hif]; word
      rw [← hkwv, qpDecResp_uint_nat_of_sint _ _ hkw]
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      have hlist : bs ++ (ks.take (j + 1)).flatMap (qpDrBatchRec 1) =
          bs ++ (ks.take j).flatMap (qpDrBatchRec 1) ++ Wire.tag 1 2 ++ varintEnc (qpDrBatchSize en) ++
            qpDrBatchEnc en := by
        rw [flatMap_qpDrBatchRec_take_succ 1 ks j en hen]
        simp only [qpDrBatchRec, List.append_assoc]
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
      iframe HP HS HU HUs
      iintro -
      subst hrc
      rw [qpDecRespEnc_unfold]
      simp only [List.append_assoc]
      iframe
      ipureintro
      exact Hok

end proof

end EtcdGrove
end Perennial

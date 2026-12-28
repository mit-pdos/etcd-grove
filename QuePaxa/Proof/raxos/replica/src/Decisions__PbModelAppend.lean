/-
The proof of `QuePaxa/Spec/raxos/replica/src/Decisions__PbModelAppend.lean` (`LeaseLeasesResponse`'s without its
`Header`): a range loop over `DecidedSlots`: each element's tag, its size (`Decisions_DecidedSlot`'s
`PbModelSize(cached)`, under its witness when cached: so exact) and its encoding (`Decisions_DecidedSlot`'s
`PbModelAppend`, its `ids` valid UTF-8 by the premise: no error), whose length is that size, so the size check
passes; then the unknown fields; `qpDecsEnc_unfold`.
-/
module

public import QuePaxa.Spec.raxos.replica.src.Decisions__PbModelAppend
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint
public import Net.Proof.models_lab.pbcodec.WireDefs
public import QuePaxa.Spec.raxos.replica.src.Decisions_DecidedSlot__PbModelSize
public import QuePaxa.Spec.raxos.replica.src.Decisions_DecidedSlot__PbModelAppend
public import Proof.go_etcd_io.raft.v3.PbEncLoop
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

theorem qpDecsSubFresh_kv2 (ps : List Loc) (c : QpDecsC) (j : Nat) (p : Loc) (k : QpDecSlotC)
    (hp : ps[j]? = some p) (hk : c.slots[j]? = some k) (fr : Bool) :
    (if fr then qpDecsSubFresh (GF := GF) ps c else True) ⊢ (if fr then qpDecSlotFresh p k else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold qpDecsSubFresh
    iintro #H
    iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => qpDecSlotFresh (GF := GF) a b) hp hk)
    iexact H

instance qpDecs_ite_persistent2 (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem qpDecs_uint_nat_of_sint (X : w64) (n : Nat) (h : sint.Z X = n) : uint.nat X = n := by word

theorem qpDecSlotRecSize_bound (c : QpDecsC) (j : Nat) (k : QpDecSlotC) (hk : c.slots[j]? = some k) (n : Nat)
    (hb : n + qpDecsSize c < 2 ^ 48) : qpDecSlotSize k < 2 ^ 48 := by
  have := qpDecSlotRepSize_mem_le c.slots k (List.mem_of_getElem? hk)
  unfold qpDecSlotRecSize at this
  unfold qpDecsSize at hb
  omega

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem QpxDecisions.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_SlotSize : QpxDecisions_DecidedSlot.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SlotAppend : QpxDecisions_DecidedSlot.PbModelAppend.spec (GF := GF) (hG := hG)) :
    QpxDecisions.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l dq ds du ss ps us c b bs cached Hl hutf hbnd
  wp_start as ⟨HP, HS, #Hks, #Hsf, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hn2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have hn5 : uint.nat (W64 5) < 2 ^ 61 := by decide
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
        "Hb" ∷ bc ↦* (bs ++ (ks.take j).flatMap (qpDecSlotRec 5)) ∗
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
      have hen' : rc.slots[j]? = some en := by subst hrc; exact hen
      have hkb : qpDecSlotSize en < 2 ^ 48 := qpDecSlotRecSize_bound rc j en hen' bs.length (by subst hrc; exact hbnd')
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => qpDecSlotRoC (GF := GF) a b) hp hen $$ Hks
      ihave #Hxf := qpDecsSubFresh_kv2 ps rc j p en hp hen' cached $$ [Hsf]
      · subst hrc; iexact Hsf
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps ds p h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_SlotSize p en cached cached) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, -⟩
      have hkw : sint.Z kw = qpDecSlotSize en := Hkw (by cases cached <;> simp) (by omega)
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
      ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      ihave #Hx2 := Hx
      iunfold qpDecSlotRoC at Hx2
      icases Hx2 with ⟨%Hpn, #Hkc, #Hkpb, -⟩
      iunfold qpDecSlotCells at Hkc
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
      have hlen : (qpDecSlotEnc en).length = qpDecSlotSize en := qpDecSlotEnc_length _
      simp only [List.length_append, hlen] at Hb2l Hb3l
      rw [qpDecs_uint_nat_of_sint _ _ hkw]
      wp_if_destruct
      rotate_left
      · (exfalso; (clear_props_except? [Hwf, hc, h0, hkb, hkw, hlen, Hb2l, Hb3l, Hif]; word))
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      have hlist : bs ++ (ks.take (j + 1)).flatMap (qpDecSlotRec 5) =
          bs ++ (ks.take j).flatMap (qpDecSlotRec 5) ++ Wire.tag 5 2 ++ varintEnc (qpDecSlotSize en) ++
            qpDecSlotEnc en := by
        rw [flatMap_qpDecSlotRec_take_succ 5 ks j en hen]
        simp only [qpDecSlotRec, List.append_assoc]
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
      rw [qpDecsEnc_unfold]
      simp only [List.append_assoc]
      iframe

set_option maxHeartbeats 400000000 in
/-- `specFail`: at any content, `nil` only if the content marshals (`wp_proof`'s code path; per sub-message, the
success spec when it marshals, its `specFail` when not, whose error is returned at once, from inside the loop
for a repeated field). -/
theorem QpxDecisions.PbModelAppend.wp_proofFail
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_SlotSize : QpxDecisions_DecidedSlot.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SlotAppend : QpxDecisions_DecidedSlot.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_SlotAppendFail : QpxDecisions_DecidedSlot.PbModelAppend.specFail (GF := GF) (hG := hG)) :
    QpxDecisions.PbModelAppend.specFail (GF := GF) (hG := hG) := by
  intro l dq ds du ss ps us c b bs cached Hl hbnd
  wp_start as ⟨HP, HS, #Hks, #Hsf, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hn2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have hn5 : uint.nat (W64 5) < 2 ^ 61 := by decide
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
        "%Hok" ∷ ⌜∀ k ∈ ks.take j, ∀ s ∈ k.ids, models_lab.pbcodec.utf8Valid s = true⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ (ks.take j).flatMap (qpDecSlotRec 5)) ∗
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
      have hen' : rc.slots[j]? = some en := by subst hrc; exact hen
      have hkb : qpDecSlotSize en < 2 ^ 48 := qpDecSlotRecSize_bound rc j en hen' bs.length (by subst hrc; exact hbnd')
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => qpDecSlotRoC (GF := GF) a b) hp hen $$ Hks
      ihave #Hxf := qpDecsSubFresh_kv2 ps rc j p en hp hen' cached $$ [Hsf]
      · subst hrc; iexact Hsf
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps ds p h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_SlotSize p en cached cached) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, -⟩
      have hkw : sint.Z kw = qpDecSlotSize en := Hkw (by cases cached <;> simp) (by omega)
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
      ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      ihave #Hx2 := Hx
      iunfold qpDecSlotRoC at Hx2
      icases Hx2 with ⟨%Hpn, #Hkc, #Hkpb, -⟩
      iunfold qpDecSlotCells at Hkc
      icases Hkc with ⟨%ks1, #Hkf, #HkS⟩
      iunfold pbMsg at Hkpb
      icases Hkpb with ⟨-, ⟨%kus, #HkU, #HkUs⟩, -⟩
      by_cases hutfk : ∀ s ∈ en.ids, models_lab.pbcodec.utf8Valid s = true
      · wp_apply (wp_SlotAppend p DFrac.discard DFrac.discard DFrac.discard ks1 kus en b2 _ cached Hpn hutfk)
          $$ [$Hkf $HkS $HkU $HkUs $Hb $Hcap] as %b3 ⟨-, -, -, -, Hb, Hcap, Hk1⟩
        ihave Hk := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hk $Hk1]
        ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
        try wp_auto
        have hlen : (qpDecSlotEnc en).length = qpDecSlotSize en := qpDecSlotEnc_length _
        simp only [List.length_append, hlen] at Hb2l Hb3l
        rw [qpDecs_uint_nat_of_sint _ _ hkw]
        wp_if_destruct
        rotate_left
        · (exfalso; (clear_props_except? [Hwf, hc, h0, hkb, hkw, hlen, Hb2l, Hb3l, Hif]; word))
        try wp_auto
        wp_for_post
        iframe
        iexists (j + 1), _, p
        rw [hw]
        have hlist : bs ++ (ks.take (j + 1)).flatMap (qpDecSlotRec 5) =
            bs ++ (ks.take j).flatMap (qpDecSlotRec 5) ++ Wire.tag 5 2 ++ varintEnc (qpDecSlotSize en) ++
              qpDecSlotEnc en := by
          rw [flatMap_qpDecSlotRec_take_succ 5 ks j en hen]
          simp only [qpDecSlotRec, List.append_assoc]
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
      exact Hok

/-! ## At every size (`specExact`): the same path, a sub-message's size known only once compared with what was appended -/

set_option maxHeartbeats 400000000 in
theorem QpxDecisions.PbModelAppend.wp_proofExact
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_SlotSize : QpxDecisions_DecidedSlot.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SlotAppend : QpxDecisions_DecidedSlot.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_SlotAppendFail : QpxDecisions_DecidedSlot.PbModelAppend.specFail (GF := GF) (hG := hG)) :
    QpxDecisions.PbModelAppend.specExact (GF := GF) (hG := hG) := by
  intro l dq ds du ss ps us c b bs cached Hl
  wp_start as ⟨HP, HS, #Hks, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hn2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have hn5 : uint.nat (W64 5) < 2 ^ 61 := by decide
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
        "%Hok" ∷ ⌜∀ k ∈ ks.take j, ∀ s ∈ k.ids, models_lab.pbcodec.utf8Valid s = true⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ (ks.take j).flatMap (qpDecSlotRec 5)) ∗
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
      have hen' : rc.slots[j]? = some en := by subst hrc; exact hen
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => qpDecSlotRoC (GF := GF) a b) hp hen $$ Hks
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
      iunfold qpDecSlotRoC at Hx2
      icases Hx2 with ⟨%Hpn, #Hkc, #Hkpb, -⟩
      iunfold qpDecSlotCells at Hkc
      icases Hkc with ⟨%ks1, #Hkf, #HkS⟩
      iunfold pbMsg at Hkpb
      icases Hkpb with ⟨-, ⟨%kus, #HkU, #HkUs⟩, -⟩
      by_cases hutfk : ∀ s ∈ en.ids, models_lab.pbcodec.utf8Valid s = true
      · wp_apply (wp_SlotAppend p DFrac.discard DFrac.discard DFrac.discard ks1 kus en b2 _ cached Hpn hutfk)
          $$ [$Hkf $HkS $HkU $HkUs $Hb $Hcap] as %b3 ⟨-, -, -, -, Hb, Hcap, Hk1⟩
        ihave Hk := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hk $Hk1]
        ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
        try wp_auto
        have hlen : (qpDecSlotEnc en).length = qpDecSlotSize en := qpDecSlotEnc_length _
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
        have hkw : sint.Z kwv = qpDecSlotSize en := by
          clear_props_except? [hkwv, Hwf, hlen, Hb2l, Hb3l, Hif]; word
        rw [← hkwv, qpDecs_uint_nat_of_sint _ _ hkw]
        try wp_auto
        wp_for_post
        iframe
        iexists (j + 1), _, p
        rw [hw]
        have hlist : bs ++ (ks.take (j + 1)).flatMap (qpDecSlotRec 5) =
            bs ++ (ks.take j).flatMap (qpDecSlotRec 5) ++ Wire.tag 5 2 ++ varintEnc (qpDecSlotSize en) ++
              qpDecSlotEnc en := by
          rw [flatMap_qpDecSlotRec_take_succ 5 ks j en hen]
          simp only [qpDecSlotRec, List.append_assoc]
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
      ihave Hk := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hk $Hk1']
      try wp_auto
      iapply HΦ
      iframe HP HS HU HUs
      iintro -
      subst hrc
      rw [qpDecsEnc_unfold]
      simp only [List.append_assoc]
      iframe
      ipureintro
      exact Hok

end proof

end EtcdGrove
end Perennial

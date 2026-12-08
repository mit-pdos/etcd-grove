/-
Lean-first (no Rocq counterpart).

The proof of `etcdIntervals`: by induction on the branch's measure (`brMeasure`): its deletes, its loop over the nested
transactions as `eiStepL`'s fold (`etcdIntervalsL_unfold`), then its puts (`addKeys`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.etcdIntervals
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.nodeTx
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.union
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.wset__covers
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.hasKey
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.BranchLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open Classical

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]
set_option hygiene false in
/-- A refusal: `etcdIntervals` returns `nil`, the deletes so far and `false`. -/
local macro "ei_fail" : tactic => `(tactic| (
    iapply HΦ
    rw [hSinl _ _ hF]
    simp only [eiFin]
    isplit
    · iapply ownSlice_nil
    isplit
    · iexact Hd
    · ipureintro; trivial))

set_option hygiene false in
/-- The else-branch puts' loop after its `hasKey` tests passed: the deletes' test, then the append. -/
local macro "pe_tail" : tactic => `(tactic| (
    wp_method_call
    wp_auto
    wp_apply wp_covers dw d kk $$ []
    · isplit
      · iexact Hd
      · ipureintro; exact hdok
    cases Hc : coversL d kk
    · have hbad : eiBadE ra.1 d cur2 kk = false := by
        simp only [eiBadE, Hc, Bool.or_false]; exact decide_eq_false hbe
      wp_auto
      wp_apply wp_slice_literal (V := GoString) [kk]
      isplitr
      · ipureintro; rfl
      iintro %l1 ⟨Hl1, -⟩
      wp_apply wp_slice_append_persistent $$ [Hpc Hl1] as %psl3 ⟨#Hcur3, Hpc', -⟩
      · isplit
        · iexact Hcur2
        isplitl [Hpc]
        · iexact Hpc
        · iexact Hl1
      wp_for_post
      iframe
      iexists q + W64 1, kk, psl3, cur2 ++ [kk]
      iframe
      isplit
      · iexact Hcur3
      ipureintro; refine ⟨by word, by word, ?_⟩
      rw [hq1, hak]; simp [akStep, hbad]
    · have hbad : eiBadE ra.1 d cur2 kk = true := by simp only [eiBadE, Hc, Bool.or_true]
      have hnone : addKeys (eiBadE ra.1 d) rb.1 cur = none :=
        addKeys_take_none _ _ (sint.nat q + 1) _ (by rw [hak]; simp [akStep, hbad])
      have hF : S (sint.nat j + 1) = .inl d := by rw [hst, hFj, hb1, hb2]; simp only [hA1, hnone]; rfl
      wp_auto
      wp_for_post
      wp_for_post
      ei_fail))

theorem etcdIntervals.wp_proof (wp_nodeTx : nodeTx.spec (GF := GF) (hG := hG))
    (wp_union : union.spec (GF := GF) (hG := hG)) (wp_covers : wset.covers.spec (GF := GF) (hG := hG))
    (wp_hasKey : hasKey.spec (GF := GF) (hG := hG)) :
    etcdIntervals.spec (GF := GF) (hG := hG) := by
  intro x m fr osl ops
  induction hn : brMeasure m (sint.Z fr) ops using Nat.strongRecOn generalizing fr osl ops with
  | _ n IH =>
  wp_start as ⟨#Hin, %Hw, #Hops⟩
  ihave %Hll := ownSlice_len $$ Hops
  wp_auto
  irename : (from_ptr ↦ fr : IProp GF) => Hfr
  irename : (in_ptr ↦ x : IProp GF) => Hx
  obtain ⟨DF, hDF⟩ : ∃ DF : Nat → List TOp,
      DF = fun j => (ops.take j).filter (fun op => decide (op.Kind' = W64 2)) := ⟨_, rfl⟩
  rw [show (zero_val wset) = ({ puts' := slice.nil, delKeys' := slice.nil, delEnds' := slice.nil } : wset) from rfl]
  ihave HA : (∃ (j : w64) (op0 : TOp) (ks es : GoSlice),
      "i" ∷ i_ptr ↦ j ∗ "op" ∷ op_ptr ↦ op0 ∗
      "dels" ∷ dels_ptr ↦ ({ puts' := slice.nil, delKeys' := ks, delEnds' := es } : wset) ∗
      "#Hks" ∷ ks ↦*□ (DF (sint.nat j)).map TOp.Key' ∗ "Hkc" ∷ ownSliceCap GoString ks (DFrac.own 1) ∗
      "#Hes" ∷ es ↦*□ (DF (sint.nat j)).map TOp.End' ∗ "Hec" ∷ ownSliceCap GoString es (DFrac.own 1) ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z osl.len⌝ : IProp GF) $$ [i op dels]
  · ihave #Hn := ownSlice_nil (GF := GF) (V := GoString) DFrac.discard
    ihave Hc1 := ownSliceCap_nil (GF := GF) (V := GoString)
    ihave Hc2 := ownSliceCap_nil (GF := GF) (V := GoString)
    iexists W64 0, _, slice.nil, slice.nil
    rw [hDF]
    simp only [show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.filter_nil, List.map_nil]
    iframe
    isplit
    · iexact Hn
    isplitl [Hc1]
    · iexact Hc1
    isplit
    · iexact Hn
    isplitl [Hc2]
    · iexact Hc2
    ipureintro; constructor <;> word
  wp_for HA
  wp_if_destruct
  · have Hbj : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z osl.len := ⟨Hj.1, Hif⟩
    clear Hif
    simp only [Hbj, _root_.and_self, ↓reduceIte]
    list_elem ops (sint.nat j) as op
    wp_apply wp_load_slice_index osl (sint.Z j) ops DFrac.discard op Hj.1 $$ [Hops] as -
    · isplit
      · iexact Hops
      · ipureintro; exact Hop_lookup
    have h1 : sint.nat (j + W64 1) = sint.nat j + 1 := by word
    have h2 : 0 ≤ sint.Z (j + W64 1) ∧ sint.Z (j + W64 1) ≤ sint.Z osl.len := by constructor <;> word
    have hDFs : DF (sint.nat j + 1) = DF (sint.nat j) ++ (if decide (op.Kind' = W64 2) then [op] else []) := by
      rw [hDF]; exact filter_take_succ _ ops _ op Hop_lookup
    wp_if_destruct
    · wp_apply wp_slice_literal (V := GoString) [op.Key']
      isplitr
      · ipureintro; rfl
      iintro %kl ⟨Hkl, -⟩
      wp_apply wp_slice_append_persistent $$ [$Hkc $Hkl] as %ks' ⟨#Hks', Hkc', -⟩
      · iexact Hks
      wp_apply wp_slice_literal (V := GoString) [op.End']
      isplitr
      · ipureintro; rfl
      iintro %el ⟨Hel, -⟩
      wp_apply wp_slice_append_persistent $$ [$Hec $Hel] as %es' ⟨#Hes', Hec', -⟩
      · iexact Hes
      wp_for_post
      iframe
      iexists j + W64 1, op, ks', es'
      rw [h1, hDFs]
      simp only [Hif, _root_.decide_true, ↓reduceIte, List.map_append, List.map_cons, List.map_nil]
      iframe
      isplit
      · iexact Hks'
      isplit
      · iexact Hes'
      ipureintro; exact h2
    · wp_for_post
      iframe
      iexists j + W64 1, op, ks, es
      rw [h1, hDFs]
      simp only [Hif, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      iframe
      isplit
      · iexact Hks
      isplit
      · iexact Hes
      ipureintro; exact h2
  have hle : ops.length ≤ sint.nat j := by word
  have hDl : DF (sint.nat j) = ops.filter (fun op => decide (op.Kind' = W64 2)) := by
    simp only [hDF, List.take_of_length_le hle]
  rw [hDl]
  clear Hif
  ihave #Hd0 : wsetOwn ({ puts' := slice.nil, delKeys' := ks, delEnds' := es } : wset) (eiDels0 ops) $$ []
  · iunfold wsetOwn
    simp only [eiDels0]
    isplit
    · iapply ownSlice_nil
    isplit
    · iexact Hks
    · iexact Hes
  wp_apply wp_slice_literal (V := GoString) []
  isplitr
  · ipureintro; rfl
  iintro %ps0 ⟨Hps0, Hpc0⟩
  have h00 : (max (max (0 : Int) 0) 0) = 0 := by decide
  simp only [go.arrayLiteralSize, List.foldl, h00]
  wp_auto
  ipersist Hps0
  irename : (i_ptr ↦ (W64 0) : IProp GF) => Hic
  irename : (op_ptr ↦ (zero_val TOp) : IProp GF) => Hop
  obtain ⟨S, hS⟩ : ∃ S : Nat → EiSt,
      S = fun j => (ops.take j).foldl (eiStepL m (sint.Z fr)) (.inr ([], eiDels0 ops)) := ⟨_, rfl⟩
  have hSfin : etcdIntervalsL m (sint.Z fr) ops = eiFin ops (S ops.length) := by
    rw [etcdIntervalsL_unfold, hS]; simp only [List.take_length]
  have hSstep : ∀ j op, ops[j]? = some op → S (j + 1) = eiStepL m (sint.Z fr) (S j) op := by
    intro j op h; rw [hS]; exact foldl_take_succ _ ops _ j op h
  have hSinl : ∀ k d, S k = .inl d → S ops.length = .inl d := by
    intro k d hk
    have : S ops.length = (ops.drop k).foldl (eiStepL m (sint.Z fr)) (S k) := by
      rw [hS]; simp only; rw [List.take_length, ← List.foldl_append, List.take_append_drop]
    rw [this, hk]; exact foldl_eiStepL_inl _ _ _ _
  rw [hSfin]
  ihave HB : (∃ (j : w64) (op0 : TOp) (psl : GoSlice) (dw : wset) (ps : List GoString) (d : WSetM),
      "Hic" ∷ i_ptr ↦ j ∗ "Hop" ∷ op_ptr ↦ op0 ∗ "puts" ∷ puts_ptr ↦ psl ∗ "#Hps" ∷ psl ↦*□ ps ∗
      "Hpc" ∷ ownSliceCap GoString psl (DFrac.own 1) ∗ "dels" ∷ dels_ptr ↦ dw ∗ "#Hd" ∷ wsetOwn dw d ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z osl.len ∧ S (sint.nat j) = .inr (ps, d) ∧ WsOk d⌝ : IProp GF)
      $$ [Hic Hop puts Hpc0 dels]
  · iexists W64 0, _, _, _, [], eiDels0 ops
    iframe
    isplit
    · iexact Hps0
    isplit
    · iexact Hd0
    ipureintro; refine ⟨by word, by word, by rw [hS]; rfl, by simp [WsOk, eiDels0]⟩
  wp_for HB
  wp_if_destruct
  · have Hbj : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z osl.len := ⟨Hj.1, Hif⟩
    clear Hif
    simp only [Hbj, _root_.and_self, ↓reduceIte]
    list_elem ops (sint.nat j) as op
    wp_apply wp_load_slice_index osl (sint.Z j) ops DFrac.discard op Hj.1 $$ [Hops] as -
    · isplit
      · iexact Hops
      · ipureintro; exact Hop_lookup
    have hmem : op ∈ ops := List.mem_of_getElem? Hop_lookup
    have h1 : sint.nat (j + W64 1) = sint.nat j + 1 := by word
    have h2 : 0 ≤ sint.Z (j + W64 1) ∧ sint.Z (j + W64 1) ≤ sint.Z osl.len := by constructor <;> word
    have hst := hSstep _ _ Hop_lookup
    obtain ⟨_, _, hSj, hdok⟩ := Hj
    wp_if_destruct
    rotate_left
    · have Hn3 : ¬ op.Kind' = W64 3 := by simpa using Hif
      have hFj : eiStepL m (sint.Z fr) (S (sint.nat j)) op = .inr (ps, d) := by
        rw [hSj]; simp only [eiStepL, ne_eq, Hn3, not_false_eq_true, ↓reduceIte]
      wp_for_post
      iframe
      iexists j + W64 1, op, psl, dw, ps, d
      iframe
      isplit
      · iexact Hps
      isplit
      · iexact Hd
      ipureintro; exact ⟨h2.1, h2.2, by rw [h1, hst, hFj], hdok⟩
    have Hk3 : op.Kind' = W64 3 := by simpa using Hif
    clear Hif
    obtain ⟨tm, htm⟩ : ∃ tm, tm = nodeTxL m (sint.Z fr) (sint.Z op.Sub') := ⟨_, rfl⟩
    wp_apply wp_nodeTx x m fr op.Sub' as %t' #Ht'
    · isplit
      · iexact Hin
      · ipureintro; exact Hw.2
    rw [← htm]
    iunfold txOwn at Ht'
    icases Ht' with ⟨#Htc, #Htt, #Hte, %Htidx⟩
    have hne : ops ≠ [] := List.ne_nil_of_mem hmem
    have hlt1 : brMeasure m (sint.Z t'.idx') tm.thn < n := by
      rw [Htidx.1, ← hn, htm]; exact brMeasure_lt m (sint.Z fr) _ ops hne _ (Or.inl rfl)
    have hlt2 : brMeasure m (sint.Z t'.idx') tm.els < n := by
      rw [Htidx.1, ← hn, htm]; exact brMeasure_lt m (sint.Z fr) _ ops hne _ (Or.inr rfl)
    obtain ⟨ra, hra⟩ : ∃ r, r = etcdIntervalsL m tm.idx tm.thn := ⟨_, rfl⟩
    obtain ⟨rb, hrb⟩ : ∃ r, r = etcdIntervalsL m tm.idx tm.els := ⟨_, rfl⟩
    have hoka : WsOk ra.2.1 := by rw [hra]; exact etcdIntervalsL_ok _ _ _
    have hokb : WsOk rb.2.1 := by rw [hrb]; exact etcdIntervalsL_ok _ _ _
    have hFj : eiStepL m (sint.Z fr) (S (sint.nat j)) op =
        if !ra.2.2 then .inl d else if !rb.2.2 then .inl d else
        match addKeys (eiBadT d) ra.1 ps with
        | none => .inl d
        | some ps1 => match addKeys (eiBadE ra.1 d) rb.1 ps1 with
          | none => .inl d
          | some ps2 => .inr (ps2, unionL (unionL d ⟨[], ra.2.1.delKeys, ra.2.1.delEnds⟩)
              ⟨[], rb.2.1.delKeys, rb.2.1.delEnds⟩) := by
      rw [hSj, hra, hrb, htm]; simp only [eiStepL, ne_eq, Hk3, not_true_eq_false, ↓reduceIte]; rfl
    wp_apply IH _ hlt1 t'.idx' t'.then' tm.thn rfl as %ptsl %dtw %ok1 ⟨#Hpt, #Hdt, %Hok1⟩
    · isplit
      · iexact Hin
      isplit
      · ipureintro; exact ⟨Hw.1, by rw [Htidx.1]; exact Htidx.2⟩
      · iexact Htt
    rw [Htidx.1, ← hra] at Hok1
    rw [Htidx.1, ← hra]
    cases hb1 : ra.2.2
    · rw [hb1] at Hok1; subst Hok1
      have hF : S (sint.nat j + 1) = .inl d := by rw [hst, hFj, hb1]; rfl
      wp_auto
      wp_for_post
      ei_fail
    rw [hb1] at Hok1; subst Hok1
    wp_auto
    wp_apply IH _ hlt2 t'.idx' t'.els' tm.els rfl as %pesl %detw %ok2 ⟨#Hpe, #Hde, %Hok2⟩
    · isplit
      · iexact Hin
      isplit
      · ipureintro; exact ⟨Hw.1, by rw [Htidx.1]; exact Htidx.2⟩
      · iexact Hte
    rw [Htidx.1, ← hrb] at Hok2
    rw [Htidx.1, ← hrb]
    cases hb2 : rb.2.2
    · rw [hb2] at Hok2; subst Hok2
      have hF : S (sint.nat j + 1) = .inl d := by rw [hst, hFj, hb1, hb2]; rfl
      wp_auto
      wp_for_post
      ei_fail
    rw [hb2] at Hok2; subst Hok2
    wp_auto
    ihave %Hptl := ownSlice_len $$ Hpt
    ihave %Hpel := ownSlice_len $$ Hpe
    irename : (i_ptr ↦ (W64 0) : IProp GF) => Hqc
    irename : (k_ptr ↦ (zero_val GoString) : IProp GF) => Hk
    ihave HT : (∃ (q : w64) (kv : GoString) (psl' : GoSlice) (cur : List GoString),
        "Hqc" ∷ i_ptr ↦ q ∗ "Hk" ∷ k_ptr ↦ kv ∗ "puts" ∷ puts_ptr ↦ psl' ∗ "#Hcur" ∷ psl' ↦*□ cur ∗
        "Hpc" ∷ ownSliceCap GoString psl' (DFrac.own 1) ∗
        "%Hq" ∷ ⌜0 ≤ sint.Z q ∧ sint.Z q ≤ sint.Z ptsl.len ∧
          addKeys (eiBadT d) (ra.1.take (sint.nat q)) ps = some cur⌝ : IProp GF) $$ [Hqc Hk puts Hpc]
    · iexists W64 0, _, psl, ps
      iframe
      isplit
      · iexact Hps
      ipureintro; refine ⟨by word, by word, rfl⟩
    wp_for HT
    wp_if_destruct
    · have Hbq : 0 ≤ sint.Z q ∧ sint.Z q < sint.Z ptsl.len := ⟨Hq.1, Hif⟩
      clear Hif
      simp only [Hbq, _root_.and_self, ↓reduceIte]
      list_elem ra.1 (sint.nat q) as kk
      wp_apply wp_load_slice_index ptsl (sint.Z q) ra.1 DFrac.discard kk Hq.1 $$ [Hpt] as -
      · isplit
        · iexact Hpt
        · ipureintro; exact Hkk_lookup
      have hq1 : sint.nat (q + W64 1) = sint.nat q + 1 := by word
      have hak := addKeys_take_succ (eiBadT d) ra.1 (sint.nat q) kk ps Hkk_lookup
      rw [Hq.2.2] at hak
      wp_apply wp_hasKey psl' cur DFrac.discard kk $$ [Hcur] as -
      · iexact Hcur
      cases Hh : decide (kk ∈ cur)
      · wp_auto
        wp_method_call
        wp_auto
        wp_apply wp_covers dw d kk $$ []
        · isplit
          · iexact Hd
          · ipureintro; exact hdok
        cases Hc : coversL d kk
        · wp_auto
          wp_apply wp_slice_literal (V := GoString) [kk]
          isplitr
          · ipureintro; rfl
          iintro %l1 ⟨Hl1, -⟩
          wp_apply wp_slice_append_persistent $$ [$Hpc $Hl1] as %psl'' ⟨#Hcur', Hpc', -⟩
          · iexact Hcur
          wp_for_post
          iframe
          iexists q + W64 1, kk, psl'', cur ++ [kk]
          iframe
          isplit
          · iexact Hcur'
          ipureintro; refine ⟨by word, by word, ?_⟩
          rw [hq1, hak]; simp [akStep, eiBadT, of_decide_eq_false Hh, Hc]
        · have hnone : addKeys (eiBadT d) ra.1 ps = none :=
            addKeys_take_none _ _ (sint.nat q + 1) _ (by rw [hak]; simp [akStep, eiBadT, of_decide_eq_false Hh, Hc])
          have hF : S (sint.nat j + 1) = .inl d := by rw [hst, hFj, hb1, hb2]; simp only [hnone]; rfl
          wp_auto
          wp_for_post
          wp_for_post
          ei_fail
      · have hnone : addKeys (eiBadT d) ra.1 ps = none :=
          addKeys_take_none _ _ (sint.nat q + 1) _ (by rw [hak]; simp [akStep, eiBadT, of_decide_eq_true Hh])
        have hF : S (sint.nat j + 1) = .inl d := by rw [hst, hFj, hb1, hb2]; simp only [hnone]; rfl
        wp_auto
        wp_for_post
        wp_for_post
        ei_fail
    have hqe : ra.1.length ≤ sint.nat q := by word
    have hA1 : addKeys (eiBadT d) ra.1 ps = some cur := by
      have h := Hq.2.2; rw [List.take_of_length_le hqe] at h; exact h
    clear Hif
    irename : (i_ptr ↦ (W64 0) : IProp GF) => Hqc2
    irename : (k_ptr ↦ (zero_val GoString) : IProp GF) => Hk2
    ihave HE : (∃ (q : w64) (kv : GoString) (psl2 : GoSlice) (cur2 : List GoString),
        "Hqc2" ∷ i_ptr ↦ q ∗ "Hk2" ∷ k_ptr ↦ kv ∗ "puts" ∷ puts_ptr ↦ psl2 ∗ "#Hcur2" ∷ psl2 ↦*□ cur2 ∗
        "Hpc" ∷ ownSliceCap GoString psl2 (DFrac.own 1) ∗
        "%Hq2" ∷ ⌜0 ≤ sint.Z q ∧ sint.Z q ≤ sint.Z pesl.len ∧
          addKeys (eiBadE ra.1 d) (rb.1.take (sint.nat q)) cur = some cur2⌝ : IProp GF) $$ [Hqc2 Hk2 puts Hpc]
    · iexists W64 0, _, psl', cur
      iframe
      isplit
      · iexact Hcur
      ipureintro; refine ⟨by word, by word, rfl⟩
    wp_for HE
    wp_if_destruct
    · have Hbq : 0 ≤ sint.Z q ∧ sint.Z q < sint.Z pesl.len := ⟨Hq2.1, Hif⟩
      clear Hif
      simp only [Hbq, _root_.and_self, ↓reduceIte]
      list_elem rb.1 (sint.nat q) as kk
      wp_apply wp_load_slice_index pesl (sint.Z q) rb.1 DFrac.discard kk Hq2.1 $$ [Hpe] as -
      · isplit
        · iexact Hpe
        · ipureintro; exact Hkk_lookup
      have hq1 : sint.nat (q + W64 1) = sint.nat q + 1 := by word
      have hak := addKeys_take_succ (eiBadE ra.1 d) rb.1 (sint.nat q) kk cur Hkk_lookup
      rw [Hq2.2.2] at hak
      wp_apply wp_hasKey psl2 cur2 DFrac.discard kk $$ [Hcur2] as -
      · iexact Hcur2
      cases Hh : decide (kk ∈ cur2)
      · have hbe : ¬ (kk ∈ cur2 ∧ kk ∉ ra.1) := fun h => (of_decide_eq_false Hh) h.1
        wp_auto
        pe_tail
      · wp_auto
        wp_apply wp_hasKey ptsl ra.1 DFrac.discard kk $$ [Hpt] as -
        · iexact Hpt
        cases Hh2 : decide (kk ∈ ra.1)
        · have hbad : eiBadE ra.1 d cur2 kk = true := by
            simp only [eiBadE, Bool.or_eq_true, decide_eq_true_eq]
            exact Or.inl ⟨of_decide_eq_true Hh, of_decide_eq_false Hh2⟩
          have hnone : addKeys (eiBadE ra.1 d) rb.1 cur = none :=
            addKeys_take_none _ _ (sint.nat q + 1) _ (by rw [hak]; simp [akStep, hbad])
          have hF : S (sint.nat j + 1) = .inl d := by rw [hst, hFj, hb1, hb2]; simp only [hA1, hnone]; rfl
          wp_auto
          wp_for_post
          wp_for_post
          ei_fail
        · have hbe : ¬ (kk ∈ cur2 ∧ kk ∉ ra.1) := fun h => h.2 (of_decide_eq_true Hh2)
          wp_auto
          pe_tail
    have hqe2 : rb.1.length ≤ sint.nat q := by word
    have hA2 : addKeys (eiBadE ra.1 d) rb.1 cur = some cur2 := by
      have h := Hq2.2.2; rw [List.take_of_length_le hqe2] at h; exact h
    clear Hif
    wp_apply wp_union dw _ d ⟨[], ra.2.1.delKeys, ra.2.1.delEnds⟩ $$ [] as %dw1 #Hd1
    · isplit
      · iexact Hd
      · iapply wsetOwn_dels $$ Hdt
    wp_apply wp_union dw1 _ _ ⟨[], rb.2.1.delKeys, rb.2.1.delEnds⟩ $$ [] as %dw2 #Hd2
    · isplit
      · iexact Hd1
      · iapply wsetOwn_dels $$ Hde
    wp_for_post
    iframe
    iexists j + W64 1, op, psl2, dw2, cur2,
      unionL (unionL d ⟨[], ra.2.1.delKeys, ra.2.1.delEnds⟩) ⟨[], rb.2.1.delKeys, rb.2.1.delEnds⟩
    iframe
    isplit
    · iexact Hcur2
    isplit
    · iexact Hd2
    ipureintro
    refine ⟨h2.1, h2.2, ?_, wsOk_union _ _ (wsOk_union _ _ hdok hoka) hokb⟩
    rw [h1, hst, hFj, hb1, hb2]; simp only [hA1, hA2]; rfl
  have hle : ops.length ≤ sint.nat j := by word
  have hSl : S ops.length = .inr (ps, d) := by
    have h := Hj.2.2.1
    rw [hS] at h ⊢; simp only at h ⊢
    rw [List.take_of_length_le hle] at h; rw [List.take_length]; exact h
  have hdok := Hj.2.2.2
  rw [hSl, eiFin_inr]
  clear Hif
  irename : (i_ptr ↦ (W64 0) : IProp GF) => Hic2
  irename : (op_ptr ↦ (zero_val TOp) : IProp GF) => Hop2
  obtain ⟨PK, hPK⟩ : ∃ PK : Nat → List GoString,
      PK = fun j => ((ops.take j).filter (fun op => decide (op.Kind' = W64 1))).map TOp.Key' := ⟨_, rfl⟩
  ihave HC : (∃ (j : w64) (op0 : TOp) (psl : GoSlice) (cur : List GoString),
      "Hic2" ∷ i_ptr ↦ j ∗ "Hop2" ∷ op_ptr ↦ op0 ∗ "puts" ∷ puts_ptr ↦ psl ∗ "#Hcur" ∷ psl ↦*□ cur ∗
      "Hpc" ∷ ownSliceCap GoString psl (DFrac.own 1) ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z osl.len ∧ addKeys (eiBadT d) (PK (sint.nat j)) ps = some cur⌝ : IProp GF)
      $$ [Hic2 Hop2 puts Hpc]
  · iexists W64 0, _, psl, ps
    iframe
    isplit
    · iexact Hps
    ipureintro; refine ⟨by word, by word, by rw [hPK]; rfl⟩
  wp_for HC
  wp_if_destruct
  · have Hbj : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z osl.len := ⟨Hj.1, Hif⟩
    clear Hif
    simp only [Hbj, _root_.and_self, ↓reduceIte]
    list_elem ops (sint.nat j) as op
    wp_apply wp_load_slice_index osl (sint.Z j) ops DFrac.discard op Hj.1 $$ [Hops] as -
    · isplit
      · iexact Hops
      · ipureintro; exact Hop_lookup
    have h1 : sint.nat (j + W64 1) = sint.nat j + 1 := by word
    have h2 : 0 ≤ sint.Z (j + W64 1) ∧ sint.Z (j + W64 1) ≤ sint.Z osl.len := by constructor <;> word
    have hPKs : PK (sint.nat j + 1) = PK (sint.nat j) ++ (if decide (op.Kind' = W64 1) then [op.Key'] else []) := by
      rw [hPK]; simp only; rw [filter_take_succ _ ops _ op Hop_lookup, List.map_append]; split <;> simp
    have hfull : ∀ k, addKeys (eiBadT d) (PK k) ps = none →
        addKeys (eiBadT d) ((ops.filter fun op => decide (op.Kind' = W64 1)).map TOp.Key') ps = none := by
      intro k hk
      rw [filter_map_take_append _ _ ops k]
      apply addKeys_none_append
      rw [hPK] at hk; exact hk
    wp_if_destruct
    · have Hk1 : op.Kind' = W64 1 := by simpa using Hif
      clear Hif
      have hak : addKeys (eiBadT d) (PK (sint.nat j + 1)) ps = akStep (eiBadT d) (some cur) op.Key' := by
        rw [hPKs]; simp only [Hk1, _root_.decide_true, ↓reduceIte]; rw [addKeys_snoc, Hj.2.2]
      wp_apply wp_hasKey psl cur DFrac.discard op.Key' $$ [Hcur] as -
      · iexact Hcur
      cases Hh : decide (op.Key' ∈ cur)
      · wp_auto
        wp_method_call
        wp_auto
        wp_apply wp_covers dw d op.Key' $$ []
        · isplit
          · iexact Hd
          · ipureintro; exact hdok
        cases Hc : coversL d op.Key'
        · wp_auto
          wp_apply wp_slice_literal (V := GoString) [op.Key']
          isplitr
          · ipureintro; rfl
          iintro %l1 ⟨Hl1, -⟩
          wp_apply wp_slice_append_persistent $$ [$Hpc $Hl1] as %psl' ⟨#Hcur', Hpc', -⟩
          · iexact Hcur
          wp_for_post
          iframe
          iexists j + W64 1, op, psl', cur ++ [op.Key']
          iframe
          isplit
          · iexact Hcur'
          ipureintro; refine ⟨h2.1, h2.2, ?_⟩
          rw [h1, hak]; simp [akStep, eiBadT, of_decide_eq_false Hh, Hc]
        · have hnone := hfull _ (by rw [hak]; simp [akStep, eiBadT, Hc])
          wp_auto
          wp_for_post
          iapply HΦ
          rw [hnone]; dsimp only
          isplit
          · iapply ownSlice_nil
          isplit
          · iexact Hd
          · ipureintro; trivial
      · have hnone := hfull _ (by rw [hak]; simp [akStep, eiBadT, of_decide_eq_true Hh])
        wp_auto
        wp_for_post
        iapply HΦ
        rw [hnone]; dsimp only
        isplit
        · iapply ownSlice_nil
        isplit
        · iexact Hd
        · ipureintro; trivial
    · have Hn1 : ¬ op.Kind' = W64 1 := by simpa using Hif
      wp_for_post
      iframe
      iexists j + W64 1, op, psl, cur
      iframe
      isplit
      · iexact Hcur
      ipureintro; refine ⟨h2.1, h2.2, ?_⟩
      rw [h1, hPKs]; simp only [Hn1, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      exact Hj.2.2
  · have hle2 : ops.length ≤ sint.nat j := by word
    have hfin : addKeys (eiBadT d) ((ops.filter fun op => decide (op.Kind' = W64 1)).map TOp.Key') ps = some cur := by
      have h := Hj.2.2; rw [hPK] at h; simp only at h; rw [List.take_of_length_le hle2] at h; exact h
    iapply HΦ
    rw [hfin]; dsimp only
    isplit
    · iexact Hcur
    isplit
    · iexact Hd
    · ipureintro; trivial

end proof

end etcd_txnlin
end EtcdGrove
end Perennial

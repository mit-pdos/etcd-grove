/-
Lean-first (no Rocq counterpart).

The proof of `runTx`: by induction on the transaction's measure (`txMeasure`), the loop over the branch
its comparisons choose, as `runStepL`'s fold (`runTxL_unfold`); the store stays sorted and grows by at
most one entry per result (`runTxL_inv`), so the spec's bound covers every write.
-/
module

public import Proof.AbstractBullets
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.runTx
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.nodeTx
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.holdsAll
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.putIgn
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.delRange
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.rangeAll
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.more
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.RunLemmas

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -6% of this module's CPU (2026-12-23; notes/STATUS.md, "Build performance (2026-12-23)").
set_option abstractBullets 20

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

/-- A result literal of kind `k` with nothing else set holds `zRes k` (its key-values the nil slice). -/
theorem tresOwn_del (k n : w64) :
    ⊢ tresOwn (GF := GF) { Kind' := k, N' := n, Ok' := false, KVs' := slice.nil, Count' := 0, More' := false }
      { zRes k with n := n } := by
  iunfold tresOwn
  isplit
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · dsimp only [zRes]; iapply ownSlice_nil

theorem tresOwn_zero (k : w64) :
    ⊢ tresOwn (GF := GF) { Kind' := k, N' := 0, Ok' := false, KVs' := slice.nil, Count' := 0, More' := false }
      (zRes k) := tresOwn_del k (W64 0)

theorem tresOwn_range (out : GoSlice) (cnt : w64) (mr : Bool) (kvs : List KV) :
    out ↦*□ kvs ⊢ tresOwn (GF := GF)
      { Kind' := W64 0, N' := 0, Ok' := false, KVs' := out, Count' := cnt, More' := mr }
      { zRes (W64 0) with kvs := kvs, count := cnt, more := mr } := by
  iintro #H
  iunfold tresOwn
  isplit
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · iexact H

theorem tresOwn_txn (ok : Bool) :
    ⊢ tresOwn (GF := GF) { Kind' := W64 3, N' := 0, Ok' := ok, KVs' := slice.nil, Count' := 0, More' := false }
      { zRes (W64 3) with ok := ok } := by
  iunfold tresOwn
  isplit
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · dsimp only [zRes]; iapply ownSlice_nil

theorem runTx.wp_proof (wp_nodeTx : nodeTx.spec (GF := GF) (hG := hG))
    (wp_holdsAll : holdsAll.spec (GF := GF) (hG := hG)) (wp_putIgn : putIgn.spec (GF := GF) (hG := hG))
    (wp_delRange : delRange.spec (GF := GF) (hG := hG)) (wp_rangeAll : rangeAll.spec (GF := GF) (hG := hG))
    (wp_more : more.spec (GF := GF) (hG := hG)) :
    runTx.spec (GF := GF) (hG := hG) := by
  intro x m psl ksl ps ks r t tm
  induction hn : txMeasure m tm using Nat.strongRecOn generalizing ksl ks t tm with
  | _ n IH =>
  wp_start as ⟨#Hin, %Hw, #Hp, #Hk, %Hpre, #Ht⟩
  iunfold txOwn at Ht
  icases Ht with ⟨#Hcm, #Hth, #He, %Hidx⟩
  wp_auto
  wp_apply wp_holdsAll psl ps DFrac.discard t.cmps' tm.cmps DFrac.discard $$ [] as -
  · isplit
    · iexact Hp
    · isplit
      · ipureintro; exact Hpre.1
      · iexact Hcm
  obtain ⟨ok, hok⟩ : ∃ ok, ok = holdsAllL ps tm.cmps := ⟨_, rfl⟩
  rw [← hok]
  obtain ⟨osl, hosl⟩ : ∃ osl, osl = (if ok then t.then' else t.els') := ⟨_, rfl⟩
  obtain ⟨ol, hol⟩ : ∃ ol, ol = (if ok then tm.thn else tm.els) := ⟨_, rfl⟩
  ihave #Hol : osl ↦*□ ol $$ []
  · rw [hosl, hol]; cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte]; iexact He
    · simp only [↓reduceIte]; iexact Hth
  wp_join iprop(ops_ptr ↦ osl ∗ t_ptr ↦ t) with [ops t] as ⟨ops, t⟩
  · rw [hosl]; simp only [Bool.false_eq_true, ↓reduceIte]
    iframe
  · rw [hosl]; simp only [↓reduceIte]
    iframe
  irename : (in_ptr ↦ x : IProp GF) => Hx
  wp_apply wp_slice_literal (V := TRes) []
  isplitr
  · ipureintro; rfl
  iintro %rs0 ⟨Hrs0, Hrc0⟩
  have h00 : (max (max (0 : Int) 0) 0) = 0 := by decide
  simp only [go.arrayLiteralSize, List.foldl, h00]
  wp_auto
  wp_apply wp_slice_literal (V := TOp) []
  isplitr
  · ipureintro; rfl
  iintro %rp0 ⟨Hrp0, Hrpc0⟩
  simp only [go.arrayLiteralSize, List.foldl, h00]
  wp_auto
  ipersist Hrs0
  ipersist Hrp0
  ihave %Hll := ownSlice_len $$ Hol
  obtain ⟨F, hF⟩ : ∃ F : RunAcc → TOp → RunAcc, F = runStepL m ps r tm.idx := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Nat → RunAcc, A = fun j => (ol.take j).foldl F (ks, [], [], false) := ⟨_, rfl⟩
  have hfin : runTxL m ps ks r tm = ((A ol.length).1, (A ol.length).2.1, (A ol.length).2.2.1,
      (A ol.length).2.2.2, ok) := by
    rw [runTxL_unfold, hA, hF]; simp only; rw [List.take_length, hol, ← hok]
  have hAinv : ∀ j, KeysSorted (A j).1 ∧ (A j).1.length ≤ ks.length + (A j).2.1.length := by
    intro j; rw [hA, hF]
    exact foldl_runStepL_inv m ps r tm.idx _ _ ks.length Hpre.2.1 (by simp)
  have hAstep : ∀ j op, ol[j]? = some op → A (j + 1) = F (A j) op := by
    intro j op h; rw [hA]; exact foldl_take_succ F ol _ j op h
  have hAle : ∀ j op, ol[j]? = some op → (F (A j) op).2.1.length ≤ (A ol.length).2.1.length := by
    intro j op h; rw [hA, hF]; simp only; rw [List.take_length]; exact runStepL_le_final m ps r tm.idx ol _ j op h
  have hbound : ks.length + (A ol.length).2.1.length < 2 ^ 63 := by
    have := Hpre.2.2; rw [hfin] at this; exact this
  ihave HJ : (∃ (j : w64) (op0 : TOp) (kv rsl rpl : GoSlice) (rs : List TRes),
      "i" ∷ i_ptr ↦ j ∗ "op" ∷ op_ptr ↦ op0 ∗ "kvs" ∷ kvs_ptr ↦ kv ∗ "res" ∷ res_ptr ↦ rsl ∗
      "rops" ∷ rops_ptr ↦ rpl ∗ "changed" ∷ changed_ptr ↦ (A (sint.nat j)).2.2.2 ∗
      "#Hkv" ∷ kv ↦*□ (A (sint.nat j)).1 ∗ "#Hrs" ∷ rsl ↦*□ rs ∗
      "#Hrso" ∷ ([∗list] y;ym ∈ rs;(A (sint.nat j)).2.1, tresOwn y ym) ∗
      "Hrc" ∷ ownSliceCap TRes rsl (DFrac.own 1) ∗
      "#Hrp" ∷ rpl ↦*□ (A (sint.nat j)).2.2.1 ∗ "Hrpc" ∷ ownSliceCap TOp rpl (DFrac.own 1) ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z osl.len⌝ : IProp GF) $$ [i op kvs res rops changed Hrc0 Hrpc0]
  · have hA0 : A (sint.nat (W64 0)) = (ks, [], [], false) := by rw [hA]; rfl
    iexists W64 0, _, ksl, slice.mk rs0 (W64 0) (W64 0), slice.mk rp0 (W64 0) (W64 0), []
    rw [hA0]
    dsimp only
    iframe
    isplit
    · iexact Hk
    isplit
    · iexact Hrs0
    isplit
    · iapply BigSepL2.bigSepL2_nil.2; iempintro
    isplit
    · iexact Hrp0
    ipureintro; constructor <;> word
  try clear Hif
  wp_for HJ
  wp_if_destruct
  · have Hbj : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z osl.len := ⟨Hj.1, by simpa using Hif⟩
    clear Hif
    simp only [Hbj, _root_.and_self, ↓reduceIte]
    list_elem ol (sint.nat j) as op
    wp_apply wp_load_slice_index osl (sint.Z j) ol DFrac.discard op Hj.1 $$ [Hol] as -
    · isplit
      · iexact Hol
      · ipureintro; exact Hop_lookup
    have hmem : op ∈ tm.thn ++ tm.els := by
      have ho : op ∈ ol := List.mem_of_getElem? Hop_lookup
      rw [hol] at ho; split at ho <;> simp [ho]
    have h1 : sint.nat (j + W64 1) = sint.nat j + 1 := by word
    have h2 : 0 ≤ sint.Z (j + W64 1) ∧ sint.Z (j + W64 1) ≤ sint.Z osl.len := by constructor <;> word
    have hst := hAstep _ _ Hop_lookup
    have hle := hAle _ _ Hop_lookup
    have hinv := hAinv (sint.nat j)
    wp_if_destruct
    · have hFj : F (A (sint.nat j)) op = (putIgnL (A (sint.nat j)).1 r op.Key' op.Val' op.Ign',
          (A (sint.nat j)).2.1 ++ [zRes (W64 1)], (A (sint.nat j)).2.2.1 ++ [op], true) := by
        rw [hF]; unfold runStepL; rw [if_pos Hif]
      have hlen : (A (sint.nat j)).1.length + 1 < 2 ^ 63 := by
        rw [hFj] at hle; simp only [List.length_append, List.length_singleton] at hle; omega
      wp_apply wp_putIgn kv (A (sint.nat j)).1 DFrac.discard r op.Key' op.Val' op.Ign' $$ [Hkv] as %out ⟨-, Hout, Houtc⟩
      · isplit
        · iexact Hkv
        · ipureintro; exact ⟨hinv.1, hlen⟩
      ipersist Hout
      wp_apply wp_slice_literal (V := TRes)
        [{ Kind' := W64 1, N' := 0, Ok' := false, KVs' := slice.nil, Count' := 0, More' := false }]
      isplitr
      · ipureintro; rfl
      iintro %l1 ⟨Hl1, -⟩
      wp_apply wp_slice_append_persistent $$ [$Hrc $Hl1] as %rsl' ⟨#Hrs', Hrc', -⟩
      · iexact Hrs
      wp_apply wp_slice_literal (V := TOp) [op]
      isplitr
      · ipureintro; rfl
      iintro %l2 ⟨Hl2, -⟩
      wp_apply wp_slice_append_persistent $$ [$Hrpc $Hl2] as %rpl' ⟨#Hrp', Hrpc', -⟩
      · iexact Hrp
      wp_for_post
      iframe
      iexists j + W64 1, op, out, rsl', rpl',
        rs ++ [{ Kind' := W64 1, N' := 0, Ok' := false, KVs' := slice.nil, Count' := 0, More' := false }]
      rw [h1, hst, hFj]
      dsimp only
      iframe
      isplit
      · iexact Hout
      isplit
      · iexact Hrs'
      isplit
      · iapply BigSepL2.bigSepL2_snoc.2
        isplit
        · iexact Hrso
        · iapply tresOwn_zero
      isplit
      · iexact Hrp'
      ipureintro; exact h2
    have Hk1 := Hif
    clear Hif
    wp_if_destruct
    · have hFj : F (A (sint.nat j)) op = ((delRangeL (A (sint.nat j)).1 op.Key' op.End').1,
          (A (sint.nat j)).2.1 ++ [{ zRes (W64 2) with n := (delRangeL (A (sint.nat j)).1 op.Key' op.End').2 }],
          (A (sint.nat j)).2.2.1 ++ [op], Bool.or (A (sint.nat j)).2.2.2
            (decide (0 < sint.Z (delRangeL (A (sint.nat j)).1 op.Key' op.End').2))) := by
        rw [hF]; unfold runStepL; rw [if_neg Hk1, if_pos Hif]
      wp_apply wp_delRange kv (A (sint.nat j)).1 DFrac.discard op.Key' op.End' $$ [Hkv] as %out %nd ⟨-, Hout, Houtc, %Hnd⟩
      · iexact Hkv
      ipersist Hout
      wp_apply wp_slice_literal (V := TRes)
        [{ Kind' := W64 2, N' := nd, Ok' := false, KVs' := slice.nil, Count' := 0, More' := false }]
      isplitr
      · ipureintro; rfl
      iintro %l1 ⟨Hl1, -⟩
      wp_apply wp_slice_append_persistent $$ [$Hrc $Hl1] as %rsl' ⟨#Hrs', Hrc', -⟩
      · iexact Hrs
      wp_apply wp_slice_literal (V := TOp) [op]
      isplitr
      · ipureintro; rfl
      iintro %l2 ⟨Hl2, -⟩
      wp_apply wp_slice_append_persistent $$ [$Hrpc $Hl2] as %rpl' ⟨#Hrp', Hrpc', -⟩
      · iexact Hrp
      wp_auto
      wp_join iprop(changed_ptr ↦ Bool.or (A (sint.nat j)).2.2.2 (decide (0 < sint.Z nd))) with [changed] as changed
      · rw [decide_eq_true (by word : 0 < sint.Z nd), Bool.or_true]
        iframe
      · rw [decide_eq_false (by word : ¬ 0 < sint.Z nd), Bool.or_false]
        iframe
      wp_for_post
      iframe
      iexists j + W64 1, op, out, rsl', rpl',
        rs ++ [{ Kind' := W64 2, N' := nd, Ok' := false, KVs' := slice.nil, Count' := 0, More' := false }]
      rw [h1, hst, hFj, ← Hnd]
      dsimp only [delRangeL]
      iframe
      isplit
      · iexact Hout
      isplit
      · iexact Hrs'
      isplit
      · iapply BigSepL2.bigSepL2_snoc.2
        isplit
        · iexact Hrso
        · iapply tresOwn_del
      isplit
      · iexact Hrp'
      ipureintro; exact h2
    have Hk2 := Hif
    clear Hif
    wp_if_destruct
    · have hFj : F (A (sint.nat j)) op = ((A (sint.nat j)).1,
          (A (sint.nat j)).2.1 ++ [{ zRes (W64 0) with
                          kvs := (rangeAllL (A (sint.nat j)).1 op.Key' op.End' op.Opt').1,
                          count := (rangeAllL (A (sint.nat j)).1 op.Key' op.End' op.Opt').2,
                          more := moreL op.Opt' (rangeAllL (A (sint.nat j)).1 op.Key' op.End' op.Opt').2 }],
          (A (sint.nat j)).2.2.1 ++ [op], (A (sint.nat j)).2.2.2) := by
        rw [hF]; unfold runStepL; rw [if_neg Hk1, if_neg Hk2, if_pos Hif]
      wp_apply wp_rangeAll kv (A (sint.nat j)).1 DFrac.discard op.Key' op.End' op.Opt' $$ [Hkv] as %out %cnt ⟨-, Hout, Houtc, %Hcnt⟩
      · iexact Hkv
      ipersist Hout
      wp_apply wp_more
      wp_apply wp_slice_literal (V := TRes)
        [{ Kind' := W64 0, N' := 0, Ok' := false, KVs' := out, Count' := cnt, More' := moreL op.Opt' cnt }]
      isplitr
      · ipureintro; rfl
      iintro %l1 ⟨Hl1, -⟩
      wp_apply wp_slice_append_persistent $$ [$Hrc $Hl1] as %rsl' ⟨#Hrs', Hrc', -⟩
      · iexact Hrs
      wp_apply wp_slice_literal (V := TOp) [op]
      isplitr
      · ipureintro; rfl
      iintro %l2 ⟨Hl2, -⟩
      wp_apply wp_slice_append_persistent $$ [$Hrpc $Hl2] as %rpl' ⟨#Hrp', Hrpc', -⟩
      · iexact Hrp
      wp_for_post
      iframe
      iexists j + W64 1, op, kv, rsl', rpl',
        rs ++ [{ Kind' := W64 0, N' := 0, Ok' := false, KVs' := out, Count' := cnt, More' := moreL op.Opt' cnt }]
      rw [h1, hst, hFj, ← Hcnt]
      iframe
      isplit
      · iexact Hkv
      isplit
      · iexact Hrs'
      isplit
      · iapply BigSepL2.bigSepL2_snoc.2
        isplit
        · iexact Hrso
        · iapply tresOwn_range
          dsimp only [rangeAllL]
          iexact Hout
      isplit
      · iexact Hrp'
      ipureintro; exact h2
    have Hk3 := Hif
    clear Hif
    wp_if_destruct
    · obtain ⟨sub, hsub⟩ : ∃ sub, sub = nodeTxL m tm.idx (sint.Z op.Sub') := ⟨_, rfl⟩
      obtain ⟨q, hq⟩ : ∃ q, q = runTxL m ps (A (sint.nat j)).1 r sub := ⟨_, rfl⟩
      have hFj : F (A (sint.nat j)) op = (q.1,
          (A (sint.nat j)).2.1 ++ { zRes (W64 3) with ok := q.2.2.2.2 } :: q.2.1,
          (A (sint.nat j)).2.2.1 ++ op :: q.2.2.1, Bool.or (A (sint.nat j)).2.2.2 q.2.2.2.1) := by
        rw [hF, hq, hsub]; unfold runStepL; rw [if_neg Hk1, if_neg Hk2, if_neg Hk3, if_pos Hif]
      have hqb : (A (sint.nat j)).1.length + q.2.1.length < 2 ^ 63 := by
        rw [hFj] at hle; simp only [List.length_append, List.length_cons] at hle; omega
      wp_apply wp_nodeTx x m t.idx' op.Sub' as %t' #Ht'
      · isplit
        · iexact Hin
        · ipureintro; rw [Hidx.1]; exact Hidx.2
      rw [Hidx.1, ← hsub]
      have hlt : txMeasure m sub < n := by
        rw [hsub, ← hn]; exact txMeasure_lt m tm _ (ne_of_mem_app hmem)
      wp_apply IH _ hlt kv (A (sint.nat j)).1 t' sub rfl $$ [] as %nkv %nres %nops %nch %nok ⟨#Hnkv, ⟨%nrs, #Hnrs, #Hnrso⟩, #Hnops, %Hnch⟩
      · isplit
        · iexact Hin
        isplit
        · ipureintro; exact Hw
        isplit
        · iexact Hp
        isplit
        · iexact Hkv
        isplit
        · ipureintro; rw [← hq]; exact ⟨Hpre.1, hinv.1, hqb⟩
        · iexact Ht'
      rw [← hq] at Hnch ⊢
      obtain ⟨hnch, hnok⟩ := Hnch
      wp_apply wp_slice_literal (V := TRes)
        [{ Kind' := W64 3, N' := 0, Ok' := nok, KVs' := slice.nil, Count' := 0, More' := false }]
      isplitr
      · ipureintro; rfl
      iintro %l1 ⟨Hl1, -⟩
      wp_apply wp_slice_append_persistent $$ [$Hrc $Hl1] as %rsl1 ⟨#Hrs1, Hrc1, -⟩
      · iexact Hrs
      wp_apply wp_slice_literal (V := TOp) [op]
      isplitr
      · ipureintro; rfl
      iintro %l2 ⟨Hl2, -⟩
      wp_apply wp_slice_append_persistent $$ [$Hrpc $Hl2] as %rpl1 ⟨#Hrp1, Hrpc1, -⟩
      · iexact Hrp
      wp_auto
      wp_apply wp_slice_append_persistent $$ [$Hrc1 $Hnrs] as %rsl' ⟨#Hrs', Hrc', -⟩
      · iexact Hrs1
      wp_auto
      wp_apply wp_slice_append_persistent $$ [$Hrpc1 $Hnops] as %rpl' ⟨#Hrp', Hrpc', -⟩
      · iexact Hrp1
      wp_auto
      wp_join iprop(changed_ptr ↦ Bool.or (A (sint.nat j)).2.2.2 nch) with [changed] as changed
      · rw [Bool.or_false]
        iframe
      · rw [Bool.or_true]
        iframe
      wp_for_post
      iframe
      ihave %Hrsl := BigSepL2.bigSepL2_length $$ Hrso
      iexists j + W64 1, op, nkv, rsl', rpl',
        (rs ++ [{ Kind' := W64 3, N' := 0, Ok' := nok, KVs' := slice.nil, Count' := 0, More' := false }]) ++ nrs
      rw [h1, hst, hFj, ← hnch, hnok]
      rw [show (A (sint.nat j)).2.1 ++ { zRes (W64 3) with ok := q.2.2.2.2 } :: q.2.1 =
          ((A (sint.nat j)).2.1 ++ [{ zRes (W64 3) with ok := q.2.2.2.2 }]) ++ q.2.1 by simp,
        show (A (sint.nat j)).2.2.1 ++ op :: q.2.2.1 = ((A (sint.nat j)).2.2.1 ++ [op]) ++ q.2.2.1 by simp]
      iframe
      isplit
      · iexact Hnkv
      isplit
      · iexact Hrs'
      isplit
      · iapply (BigSepL2.bigSepL2_append (Or.inl (by simp [Hrsl]))).2
        isplit
        · iapply BigSepL2.bigSepL2_snoc.2
          isplit
          · iexact Hrso
          · iapply tresOwn_txn
        · iexact Hnrso
      isplit
      · iexact Hrp'
      ipureintro; exact h2
    have hFj : F (A (sint.nat j)) op = A (sint.nat j) := by
      rw [hF]; unfold runStepL; rw [if_neg Hk1, if_neg Hk2, if_neg Hk3, if_neg Hif]
    wp_for_post
    iframe
    iexists j + W64 1, op, kv, rsl, rpl, rs
    rw [h1, hst, hFj]
    iframe
    isplit
    · iexact Hkv
    isplit
    · iexact Hrs
    isplit
    · iexact Hrso
    isplit
    · iexact Hrp
    ipureintro; exact h2
  · have hle : ol.length ≤ sint.nat j := by word
    have hAj : A (sint.nat j) = A ol.length := by
      rw [hA]; simp only; rw [List.take_of_length_le hle, List.take_length]
    rw [hAj]
    iapply HΦ
    rw [hfin]
    isplit
    · iexact Hkv
    isplit
    · iexists rs
      isplit
      · iexact Hrs
      · iexact Hrso
    isplit
    · iexact Hrp
    · ipureintro; exact ⟨rfl, rfl⟩

end proof

end etcd_txnlin
end EtcdGrove
end Perennial

/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/baseReadTx__UnsafeRange.lean`. Lean-first (no Rocq
counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.baseReadTx__UnsafeRange
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.ReadLemmas
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.txReadBuffer__Range
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.unsafeRange
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.SnapshotBboltRead
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBatch

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend backend

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

theorem backend.bktEnts_empty : bktEnts (∅ : BktData) = [] := by
  unfold bktEnts; rw [GMap.toList_empty]; simp

theorem backend.cursorRange_nil (kb eb : GoString) (limit : w64) : cursorRange [] kb eb limit = [] := by
  unfold cursorRange seekIdx; split <;> simp

/-- A single key's range with the read buffer's entry: that entry. -/
theorem backend.rtRange_buf (rv : RView) (bi : BucketInfo) (kb eb : GoString) (limit : w64)
    (h : eb = [] ∧ bbRange (bkOf rv.2.bks bi.id) kb eb (rangeLimit eb limit) ≠ []) :
    rtRange rv bi kb eb limit = bbRange (bkOf rv.2.bks bi.id) kb eb (rangeLimit eb limit) := by
  unfold rtRange; exact if_pos h

/-- Otherwise: bbolt's range and the read buffer's, merged, at most the limit. -/
theorem backend.rtRange_merge (rv : RView) (bi : BucketInfo) (kb eb : GoString) (limit : w64)
    (h : ¬ (eb = [] ∧ bbRange (bkOf rv.2.bks bi.id) kb eb (rangeLimit eb limit) ≠ [])) :
    rtRange rv bi kb eb limit =
      (entMerge (cursorRange (bktEnts (bktOf rv.1 bi.name)) kb eb (rangeLimit eb limit))
        (bbRange (bkOf rv.2.bks bi.id) kb eb (rangeLimit eb limit))).take
        (sint.Z (rangeLimit eb limit)).toNat := by
  unfold rtRange; exact if_neg h

/-- An element of read slices. -/
theorem backend.rdSlices_get (γd : DBNames) (rtx : Loc) (ss : List GoSlice) (bs : List GoString)
    (i : Nat) (s : GoSlice) (b : GoString) (hs : ss[i]? = some s) (hb : bs[i]? = some b) :
    rdSlices (GF := GF) γd rtx ss bs ⊢ rdB γd rtx s b := by
  unfold rdSlices
  iintro ⟨-, H⟩
  iapply (BigSepL.bigSepL_lookup (Φ := fun _ x => rdB (GF := GF) γd rtx x.1 x.2) (x := (s, b))
    (List.getElem?_zip_eq_some.2 ⟨hs, hb⟩)) $$ H

/-- An element of read-only slices. -/
theorem backend.slicesAre_get (ss : List GoSlice) (bs : List GoString)
    (i : Nat) (s : GoSlice) (b : GoString) (hs : ss[i]? = some s) (hb : bs[i]? = some b) :
    slicesAre (GF := GF) ss bs ⊢ s ↦*□ b := by
  unfold slicesAre
  iintro ⟨-, H⟩
  iapply (BigSepL.bigSepL_lookup (Φ := fun _ x => (x.1 ↦*□ x.2 : IProp GF)) (x := (s, b))
    (List.getElem?_zip_eq_some.2 ⟨hs, hb⟩)) $$ H

/-- The merge's loop at its exit: the merged prefix is the merge's first `n` entries, when it has
`n` of them or both lists are done. -/
theorem backend.merge_exit (ds bs out : List Ent) (i j n : Nat)
    (hinv : out ++ entMerge (ds.drop i) (bs.drop j) = entMerge ds bs) (hle : out.length ≤ n)
    (hend : out.length = n ∨ (ds.length ≤ i ∧ bs.length ≤ j)) :
    out = (entMerge ds bs).take n := by
  rcases hend with h | ⟨hi, hj⟩
  · rw [← h]; exact prefix_take hinv
  · rw [List.drop_eq_nil_of_le hi, List.drop_eq_nil_of_le hj, entMerge_nil_left,
      List.append_nil] at hinv
    rw [← hinv, List.take_of_length_le hle]

set_option maxHeartbeats 1600000 in
theorem backend.baseReadTx.UnsafeRange.wp_proof
    (hRange : backend.txReadBuffer.Range.spec (GF := GF) (hG := hG))
    (hBucket : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.Tx.Bucket.spec (GF := GF) (hG := hG))
    (hCursor : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.Bucket.Cursor.spec (GF := GF) (hG := hG))
    (hur : backend.unsafeRange.spec (GF := GF) (hG := hG)) :
    backend.baseReadTx.UnsafeRange.spec (GF := GF) (hG := hG) := by
  replace hBucket := bbolt.kvGlue_Tx__Bucket_kvr hBucket
  replace hCursor := bbolt.kvGlue_Bucket__Cursor_kvr hCursor
  intro γ P W Pk b base dq rtx rv q bk bi key endKey kb eb dk de limit Hnil Hsafe Hhas
  wp_start as ⟨Hrd, #Hbk, Hk, He⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  unfold baseRd
  icases Hrd with ⟨%m, %Pb, %cm, %tm, Hrb, Hrtx, Hcm, #Htm, Hown, #Hg, Hlive, #Hintv,
    %Hwf⟩
  ihave %Hel := ownSlice_len _ _ _ $$ He
  unfold isBucket
  icases Hbk with ⟨%bo, %hbo, #Hid, #Hname, #Hsafe'⟩
  subst hbo
  wp_auto
  -- the limit: `rangeLimit`
  have Heb0 : endKey.len = W64 0 ↔ eb = [] := by
    constructor
    · intro h; exact List.eq_nil_of_length_eq_zero (by rw [Hel.1, h]; rfl)
    · intro h; subst h; simp at Hel; word
  wp_join iprop(limit_ptr ↦ (if eb = [] then W64 1 else limit)) with [limit] as limit
  · rw [if_pos (Heb0.1 Hif)]; iframe
  · rw [if_neg (fun h => Hif (Heb0.2 h))]; iframe
  wp_join iprop(limit_ptr ↦ rangeLimit eb limit) with [limit] as limit
  · unfold rangeLimit
    by_cases heb : eb = []
    · simp only [heb, ite_true] at Hif ⊢; exfalso; revert Hif; decide
    · simp only [heb, ite_false] at Hif ⊢; rw [if_pos (by word)]; iframe
  · unfold rangeLimit
    by_cases heb : eb = []
    · simp only [heb, ite_true] at Hif ⊢; iframe
    · simp only [heb, ite_false] at Hif ⊢; rw [if_neg (by word)]; iframe
  -- the safe-range check: no panic
  wp_join with [limit bucketType]
  · wp_apply Hsafe'
    cases hs : bi.safe
    · exfalso; rcases Hsafe with h | h
      · word
      · rw [hs] at h; cases h
    · wp_auto
      wp_join_done
  wp_apply hRange _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hwf.1 $$ [$Hrb $Hk $He]
    as %keys %vals ⟨Hrb, Hk, He, Hout⟩
  · unfold isBucket; iexists bo; iframe #; ipureintro; rfl
  unfold kvsOut
  icases Hout with ⟨%ks, %vs, Hks, Hksc, Hvs, Hvsc, #Hka, #Hva⟩
  ihave %Hksl := ownSlice_len _ _ _ $$ Hks
  ihave %Hkal := slicesAre_len _ _ $$ Hka
  simp only [List.length_map] at Hkal
  -- a single key the read buffer has: its entry
  wp_join (Q := fun v => iprop(⌜v = #(decide (eb = [] ∧ keys.len ≠ W64 0))⌝ ∗
      bufferKeys_ptr ↦ keys))
    at (if: #(decide (endKey.len = W64 0)) then _ else _) with [bufferKeys] as ⟨%Hv, bufferKeys⟩
  · wp_if_destruct
    · iframe
      ipureintro
      have h1 := Heb0.1 Hif
      by_cases h2 : keys.len = W64 0
      · simp [h1, h2]
      · simp [h1, h2]
    · iframe
      ipureintro
      have h1 : ¬ eb = [] := fun h => Hif (Heb0.2 h)
      simp [h1]
  subst Hv
  by_cases hc : eb = [] ∧ keys.len ≠ W64 0
  · rw [_root_.decide_eq_true hc]
    wp_auto
    rw [rtRange_buf rv bi kb eb limit ⟨hc.1, by
      intro h; apply hc.2; rw [h] at Hkal; simp only [List.length_nil] at Hkal
      have := Hksl.1; rw [Hkal] at this; word⟩]
    iapply HΦ
    isplitl [Hrb Hrtx Hcm Hown Hlive]
    · iexists m, Pb, cm, tm; iframe; iframe #; ipureintro; exact Hwf
    iframe
    iapply kvsOutRd_of_kvsOut
    unfold kvsOut
    iexists ks, vs
    iframe; iframe #
  rw [_root_.decide_eq_false hc]
  wp_auto
  have hne : ¬ (eb = [] ∧ bbRange (bkOf rv.2.bks bi.id) kb eb (rangeLimit eb limit) ≠ []) := by
    intro h; apply hc; refine ⟨h.1, ?_⟩
    intro h0; apply h.2
    apply List.eq_nil_of_length_eq_zero
    rw [← Hkal, Hksl.1, h0]; rfl
  rw [rtRange_merge rv bi kb eb limit hne]
  wp_apply Hid
  -- the buckets cache, under `txMu.RLock()`
  wp_apply sync.RWMutex.wp_RLock $$ [$Hown] as ⟨Hrl, Hta⟩
  unfold tmTok
  imod intv_borrow γ P rtx cm rv.1 sync.rfrac ⊤ (by solve_ndisj) $$ [$Hintv $Hta]
    with ⟨%M, HM, #Hf⟩
  wp_apply wp_map_lookup2 $$ HM as HM
  imod intv_return γ P rtx cm rv.1 sync.rfrac M ⊤ (by solve_ndisj) $$ [$Hintv $HM $Hf] with Hta
  wp_apply sync.RWMutex.wp_RUnlock $$ [$Hrl Hta] as Hown
  · iframe
  -- not cached: `txMu.Lock()`, the bucket from the transaction, cached
  wp_join iprop(∃ (bkv : Loc) (lh : Bool), bucket_ptr ↦ bkv ∗ lockHeld_ptr ↦ lh ∗
      bktFact γ rtx rv.1 bi.name bkv ∗ rtxOf base ↦{dq} rtx ∗ txLive rtx γ.db q (bbolt.TxView.ro rv.1) ∗
      baseReadTx_ptr ↦ base ∗ bucketType_ptr ↦ GoInterface.ok bo ∗ bn_ptr ↦ bi.id ∗
      rbktOf base ↦{dq} cm ∗
      (if lh then sync.ownRWMutexWLocked tm (fun q => tmTok γ q) ∗ ghostVar γ.txa 1 ()
        else iprop(True)))
    with [bucket lockHeld Hrtx Hlive baseReadTx bucketType bn Hcm]
    as ⟨%bkv, %lh, bucket, lockHeld, #Hbf, Hrtx, Hlive, baseReadTx, bucketType, bn, Hcm, Hlh⟩
  · -- in the cache
    have hsome : ∃ bk0, M.lookup bi.id = some bk0 := by
      cases h : M.lookup bi.id with
      | none => rw [show M !! bi.id = M.lookup bi.id from rfl, h] at Hif; simp at Hif
      | some bk0 => exact ⟨bk0, rfl⟩
    obtain ⟨bk0, hbk0⟩ := hsome
    ihave #Hbf := cmFacts_lookup γ P rtx rv.1 M bi bk0 Hwf.2.2.1 Hhas hbk0 $$ Hf
    rw [show M !! bi.id = M.lookup bi.id from rfl, hbk0]
    iexists bk0, false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe; iframe #
  · -- not in the cache
    wp_apply sync.RWMutex.wp_Lock_guard $$ [$Hg] as ⟨Hwl, Hta⟩
    unfold tmTok
    wp_apply Hname as %sn #Hsn
    wp_apply (hBucket rtx γ.db q rv.1) $$ [$Hlive $Hsn] as %bkv ⟨Hlive, -, #Hbf⟩
    imod intv_borrow γ P rtx cm rv.1 1 ⊤ (by solve_ndisj) $$ [$Hintv $Hta]
      with ⟨%M', HM, #Hf'⟩
    wp_apply +noauto wp_mapInsert $$ HM as HM
    ihave #Hf'' := cmFacts_insert γ P rtx rv.1 M' bi bkv Hhas $$ [Hf' Hbf]
    · iframe #; unfold bktFact; iexact Hbf
    imod intv_return γ P rtx cm rv.1 1 _ ⊤ (by solve_ndisj) $$ [$Hintv $HM $Hf''] with Hta
    wp_auto
    isplitr
    · ipureintro; rfl
    iexists bkv, true
    simp only [↓reduceIte]
    iframe; iframe #
    unfold bktFact; iexact Hbf
  wp_if_destruct
  · -- no such bucket in the transaction's snapshot: the read buffer's entries
    unfold bktFact
    icases Hbf with (%Hnone | ⟨%m', %Hsome, -⟩)
    rotate_left
    · exfalso; exact Hsome.2 rfl
    rw [show bktOf rv.1 bi.name = ∅ by unfold bktOf; rw [Hnone.1]; rfl, bktEnts_empty,
      cursorRange_nil, entMerge_nil_left, List.take_of_length_le (bbRange_length_le _ _ _ _)]
    cases lh
    · simp only [Bool.false_eq_true, ↓reduceIte]
      wp_auto
      iapply HΦ
      isplitl [Hrb Hrtx Hcm Hown Hlive]
      · iexists m, Pb, cm, tm; iframe; iframe #; ipureintro; exact Hwf
      iframe
      iapply kvsOutRd_of_kvsOut
      unfold kvsOut
      iexists ks, vs
      iframe; iframe #
    · simp only [↓reduceIte]
      icases Hlh with ⟨Hwl, Hta⟩
      wp_auto
      wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hwl Hta]
      · unfold tmTok; iframe
      iapply HΦ
      isplitl [Hrb Hrtx Hcm Hown Hlive]
      · iexists m, Pb, cm, tm; iframe; iframe #; ipureintro; exact Hwf
      iframe
      iapply kvsOutRd_of_kvsOut
      unfold kvsOut
      iexists ks, vs
      iframe; iframe #
  -- the bucket is there: a cursor, under `txMu.Lock()`
  unfold bktFact
  icases Hbf with (%Hnone | ⟨%mb, %Hsome, #Hrb'⟩)
  · exfalso; exact Hif Hnone.2
  wp_join iprop(baseReadTx_ptr ↦ base ∗
      sync.ownRWMutexWLocked tm (fun q => tmTok γ q) ∗ ghostVar γ.txa 1 ())
      at next with [baseReadTx Hlh] as ⟨baseReadTx, Hwl, Hta⟩
  · cases lh
    · simp only [Bool.false_eq_true, ↓reduceIte]
      wp_auto
      wp_apply sync.RWMutex.wp_Lock_guard $$ [$Hg] as ⟨Hwl, Hta⟩
      unfold tmTok
      wp_join_done
    · simp only [↓reduceIte]
      icases Hlh with ⟨Hwl, Hta⟩
      wp_auto
      wp_join_done
  wp_apply (hCursor rtx γ.db q rv.1 bkv bi.name mb Hsome.1) $$ [$Hrb' $Hlive] as %c ⟨Hc, Hlive⟩
  wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hwl Hta]
  · unfold tmTok; iframe
  rw [show bktOf rv.1 bi.name = mb by unfold bktOf; rw [Hsome.1]; rfl]
  wp_apply hur $$ [$Hc $Hlive $Hk $He] as %k2 %v2 ⟨-, Hlive, Hk, He, Hout2⟩
  unfold kvsOutRd
  icases Hout2 with ⟨%kl2, %vl2, Hk2, Hk2c, Hv2, Hv2c, #Hka2, #Hva2⟩
  -- the merge: bbolt's range `D` and the read buffer's `B`, at most `n` entries
  generalize cursorRange (bktEnts mb) kb eb (rangeLimit eb limit) = D
  generalize bbRange (bkOf rv.2.bks bi.id) kb eb (rangeLimit eb limit) = B at Hkal hne ⊢
  have hL1 := rangeLimit_pos eb limit
  ihave %Hk2l := ownSlice_len _ _ _ $$ Hk2
  ihave %Hv2l := ownSlice_len _ _ _ $$ Hv2
  ihave %Hka2l := rdSlices_length _ _ _ _ $$ Hka2
  ihave %Hva2l := rdSlices_length _ _ _ _ $$ Hva2
  ihave %Hvsl := ownSlice_len _ _ _ $$ Hvs
  ihave %Hval := slicesAre_len _ _ $$ Hva
  simp only [List.length_map] at Hka2l Hva2l Hval
  ihave Hn1 := ownSlice_nil (GF := GF) (V := GoSlice) (DFrac.own 1)
  ihave Hn1c := ownSliceCap_nil (GF := GF) (V := GoSlice)
  ihave Hn2 := ownSlice_nil (GF := GF) (V := GoSlice) (DFrac.own 1)
  ihave Hn2c := ownSliceCap_nil (GF := GF) (V := GoSlice)
  ihave Hr1 := rdSlices_nil (GF := GF) γ.db rtx
  ihave Hr2 := rdSlices_nil (GF := GF) γ.db rtx
  generalize hn : (sint.Z (rangeLimit eb limit)).toNat = n
  ihave HI : (∃ (i j : w64) (ko vo : GoSlice) (klo vlo : List GoSlice) (out : List Ent),
      "i" ∷ i_ptr ↦ i ∗ "j" ∷ j_ptr ↦ j ∗ "keys" ∷ keys_ptr ↦ ko ∗ "vals" ∷ vals_ptr ↦ vo ∗
      "Hko" ∷ ko ↦* klo ∗ "Hkoc" ∷ ownSliceCap GoSlice ko (DFrac.own 1) ∗
      "Hvo" ∷ vo ↦* vlo ∗ "Hvoc" ∷ ownSliceCap GoSlice vo (DFrac.own 1) ∗
      "#Hro" ∷ rdSlices γ.db rtx klo (out.map Prod.fst) ∗
      "#Hrv" ∷ rdSlices γ.db rtx vlo (out.map Prod.snd) ∗
      "%Hm" ∷ ⌜out ++ entMerge (D.drop (sint.nat i)) (B.drop (sint.nat j)) = entMerge D B⌝ ∗
      "%Hij" ∷ ⌜0 ≤ sint.Z i ∧ sint.nat i ≤ D.length ∧ 0 ≤ sint.Z j ∧ sint.nat j ≤ B.length ∧
        out.length ≤ n⌝ : IProp GF)
    $$ [i j keys vals Hn1 Hn1c Hn2 Hn2c Hr1 Hr2]
  · iexists W64 0, W64 0, slice.nil, slice.nil, [], [], []
    rw [show (zero_val GoSlice) = slice.nil from rfl]; simp only [List.map_nil]
    iframe; iframe #
    ipureintro
    refine ⟨by simp only [show sint.nat (W64 0) = 0 from rfl, List.drop_zero, List.nil_append],
      by decide, by simp, by decide, by simp, by simp⟩
  wp_for HI
  ihave %Hkol := ownSlice_len _ _ _ $$ Hko
  ihave %Hrol := rdSlices_length _ _ _ _ $$ Hro
  ihave %Hvol := ownSlice_len _ _ _ $$ Hvo
  ihave %Hrvl := rdSlices_length _ _ _ _ $$ Hrv
  simp only [List.length_map] at Hrol Hrvl
  have hko : sint.Z ko.len = out.length := by have := Hkol.1; have := Hkol.2; word
  have hlimn : sint.Z (rangeLimit eb limit) = n := by omega
  have hk2 : sint.Z k2.len = D.length := by have := Hk2l.1; have := Hk2l.2; word
  have hbk : sint.Z keys.len = B.length := by have := Hksl.1; have := Hksl.2; word
  have hv2 : sint.Z v2.len = D.length := by have := Hv2l.1; have := Hv2l.2; word
  have hbvl : sint.Z vals.len = B.length := by have := Hvsl.1; have := Hvsl.2; word
  have hiZ : sint.Z i = sint.nat i := by have := Hij.1; word
  have hjZ : sint.Z j = sint.nat j := by have := Hij.2.2.1; word
  by_cases hlt : out.length < n
  rotate_left
  · -- the limit: the loop ends
    rw [_root_.decide_eq_false (show ¬ sint.Z ko.len < sint.Z (rangeLimit eb limit) by omega)]
    wp_auto
    cleanup_bool_decide
    wp_auto
    have hres := merge_exit D B out _ _ n Hm Hij.2.2.2.2 (Or.inl (by omega))
    rw [← hres]
    iapply HΦ
    isplitl [Hrb Hrtx Hcm Hown Hlive]
    · iexists m, Pb, cm, tm; iframe; iframe #; ipureintro; exact Hwf
    iframe; iframe #
  rw [_root_.decide_eq_true (show sint.Z ko.len < sint.Z (rangeLimit eb limit) by omega)]
  wp_auto
  by_cases hi : sint.nat i < D.length
  · rw [_root_.decide_eq_true (show sint.Z i < sint.Z k2.len by omega)]
    wp_auto
    rw [if_pos (decide_eq_true rfl)]
    wp_auto
    by_cases hj : sint.nat j < B.length
    · -- both: by the keys' order
      rw [show decide (true = decide (i = k2.len)) = false by
        rw [_root_.decide_eq_false (show ¬ i = k2.len by intro h; subst h; omega)]; rfl]
      wp_auto
      rw [show decide (true = decide (j = keys.len)) = false by
        rw [_root_.decide_eq_false (show ¬ j = keys.len by intro h; subst h; omega)]; rfl]
      wp_auto
      have hii : (sint.Z i).toNat = sint.nat i := rfl
      have hjj : (sint.Z j).toNat = sint.nat j := rfl
      have hsk : kl2[sint.nat i]? = some (kl2[sint.nat i]'(by omega)) := List.getElem?_eq_getElem _
      have hsv : vl2[sint.nat i]? = some (vl2[sint.nat i]'(by omega)) := List.getElem?_eq_getElem _
      have hdk : (D.map Prod.fst)[sint.nat i]? = some (D[sint.nat i]'hi).1 := by simp [hi]
      have hdv : (D.map Prod.snd)[sint.nat i]? = some (D[sint.nat i]'hi).2 := by simp [hi]
      ihave #Hrk := rdSlices_get γ.db rtx _ _ _ _ _ hsk hdk $$ Hka2
      have hsb : ks[sint.nat j]? = some (ks[sint.nat j]'(by omega)) := List.getElem?_eq_getElem _
      have hsbv : vs[sint.nat j]? = some (vs[sint.nat j]'(by omega)) := List.getElem?_eq_getElem _
      have hbk' : (B.map Prod.fst)[sint.nat j]? = some (B[sint.nat j]'hj).1 := by simp [hj]
      have hbv : (B.map Prod.snd)[sint.nat j]? = some (B[sint.nat j]'hj).2 := by simp [hj]
      ihave #Hbs := slicesAre_get _ _ _ _ _ hsb hbk' $$ Hka
      rw [if_pos (show 0 ≤ sint.Z i ∧ sint.Z i < sint.Z k2.len by omega)]
      wp_apply wp_load_slice_index k2 (sint.Z i) kl2 (DFrac.own 1) _ (by omega) $$ [Hk2] as Hk2
      · iframe; ipureintro; rw [hii]; exact hsk
      rw [if_pos (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z keys.len by omega)]
      wp_apply wp_load_slice_index keys (sint.Z j) ks (DFrac.own 1) _ (by omega) $$ [Hks] as Hks
      · iframe; ipureintro; rw [hjj]; exact hsb
      icases rdB_acc γ.db rtx _ _ q _ $$ [$Hrk $Hlive] with ⟨%dq1, Hsk, Hback⟩
      wp_apply (bytes.wp_Compare _ _ dq1 DFrac.discard _ _) $$ [$Hsk $Hbs] as ⟨Hsk, -⟩
      ihave Hlive := Hback $$ Hsk
      rw [compareResult_neg]
      by_cases hc1 : strLt (D[sint.nat i]'hi).1 (B[sint.nat j]'hj).1
      · -- bbolt's key first
        rw [_root_.decide_eq_true hc1, show decide (true = true) = true from rfl]
        wp_auto
        rw [if_pos (show 0 ≤ sint.Z i ∧ sint.Z i < sint.Z k2.len by omega)]
        wp_apply wp_load_slice_index k2 (sint.Z i) kl2 (DFrac.own 1) _ (by omega) $$ [Hk2] as Hk2
        · iframe; ipureintro; rw [hii]; exact hsk
        wp_apply (wp_slice_literal (V := GoSlice) [kl2[sint.nat i]'(by omega)])
        try (isplitr; (ipureintro; rfl))
        iintro %lk ⟨Hlk, -⟩
        wp_apply (wp_slice_append ko klo _ [_] (DFrac.own 1)) $$ [Hko Hkoc Hlk] as %ko' ⟨Hko, Hkoc, -⟩
        · iframe
        rw [if_pos (show 0 ≤ sint.Z i ∧ sint.Z i < sint.Z v2.len by omega)]
        wp_apply wp_load_slice_index v2 (sint.Z i) vl2 (DFrac.own 1) _ (by omega) $$ [Hv2] as Hv2
        · iframe; ipureintro; rw [hii]; exact hsv
        wp_apply (wp_slice_literal (V := GoSlice) [vl2[sint.nat i]'(by omega)])
        try (isplitr; (ipureintro; rfl))
        iintro %lv ⟨Hlv, -⟩
        wp_apply (wp_slice_append vo vlo _ [_] (DFrac.own 1)) $$ [Hvo Hvoc Hlv] as %vo' ⟨Hvo, Hvoc, -⟩
        · iframe
        ihave #Hro' := rdSlices_snoc γ.db rtx klo (out.map Prod.fst) _ (D[sint.nat i]'hi).1 $$ [Hro Hrk]
        · iframe #
        ihave #Hrdv := rdSlices_get γ.db rtx _ _ _ _ _ hsv hdv $$ Hva2
        ihave #Hrv' := rdSlices_snoc γ.db rtx vlo (out.map Prod.snd) _ (D[sint.nat i]'hi).2 $$ [Hrv Hrdv]
        · iframe #
        have hsi : sint.nat (i + W64 1) = sint.nat i + 1 := by word
        have hsiZ : 0 ≤ sint.Z (i + W64 1) := by word
        wp_for_post
        iframe
        iexists i + W64 1, j, ko', vo', _, _, out ++ [D[sint.nat i]'hi]
        simp only [List.map_append, List.map_cons, List.map_nil]
        iframe; iframe #
        ipureintro
        have hstep : entMerge (D.drop (sint.nat i)) (B.drop (sint.nat j)) =
            D[sint.nat i]'hi :: entMerge (D.drop (sint.nat i + 1)) (B.drop (sint.nat j)) := by
          rw [entMerge_drop_both D B _ _ hi hj, if_pos hc1]
        refine ⟨?_, hsiZ, by omega, Hij.2.2.1, Hij.2.2.2.1, ?_⟩
        rotate_left
        · simp only [List.length_append, List.length_singleton]; omega
        rw [List.append_assoc, List.singleton_append, hsi, ← hstep]; exact Hm

      rw [_root_.decide_eq_false hc1, show decide (true = false) = false from rfl]
      wp_auto
      by_cases hc2 : strLt (B[sint.nat j]'hj).1 (D[sint.nat i]'hi).1
      · -- the read buffer's key first
        rw [_root_.decide_eq_true (show sint.Z (W64 0) < sint.Z (bytes.compareResult _ _) from
          (compareResult_gt_iff _ _).2 hc2), show decide (true = true) = true from rfl]
        wp_auto
        rw [if_pos (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z keys.len by omega)]
        wp_apply wp_load_slice_index keys (sint.Z j) ks (DFrac.own 1) _ (by omega) $$ [Hks] as Hks
        · iframe; ipureintro; rw [hjj]; exact hsb
        wp_apply (wp_slice_literal (V := GoSlice) [ks[sint.nat j]'(by omega)])
        try (isplitr; (ipureintro; rfl))
        iintro %lk ⟨Hlk, -⟩
        wp_apply (wp_slice_append ko klo _ [_] (DFrac.own 1)) $$ [Hko Hkoc Hlk] as %ko' ⟨Hko, Hkoc, -⟩
        · iframe
        rw [if_pos (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z vals.len by omega)]
        wp_apply wp_load_slice_index vals (sint.Z j) vs (DFrac.own 1) _ (by omega) $$ [Hvs] as Hvs
        · iframe; ipureintro; rw [hjj]; exact hsbv
        wp_apply (wp_slice_literal (V := GoSlice) [vs[sint.nat j]'(by omega)])
        try (isplitr; (ipureintro; rfl))
        iintro %lv ⟨Hlv, -⟩
        wp_apply (wp_slice_append vo vlo _ [_] (DFrac.own 1)) $$ [Hvo Hvoc Hlv] as %vo' ⟨Hvo, Hvoc, -⟩
        · iframe
        ihave #Hro' := rdSlices_snoc γ.db rtx klo (out.map Prod.fst) _ (B[sint.nat j]'hj).1 $$ [Hro]
        · iframe #; unfold rdB; ileft; iexact Hbs
        ihave #Hbsv := slicesAre_get _ _ _ _ _ hsbv hbv $$ Hva
        ihave #Hrv' := rdSlices_snoc γ.db rtx vlo (out.map Prod.snd) _ (B[sint.nat j]'hj).2 $$ [Hrv]
        · iframe #; unfold rdB; ileft; iexact Hbsv
        have hsj : sint.nat (j + W64 1) = sint.nat j + 1 := by word
        have hsjZ : 0 ≤ sint.Z (j + W64 1) := by word
        wp_for_post
        iframe
        iexists i, j + W64 1, ko', vo', _, _, out ++ [B[sint.nat j]'hj]
        simp only [List.map_append, List.map_cons, List.map_nil]
        iframe; iframe #
        ipureintro
        have hstep : entMerge (D.drop (sint.nat i)) (B.drop (sint.nat j)) =
            B[sint.nat j]'hj :: entMerge (D.drop (sint.nat i)) (B.drop (sint.nat j + 1)) := by
          rw [entMerge_drop_both D B _ _ hi hj, if_neg hc1, if_pos hc2]
        refine ⟨?_, Hij.1, Hij.2.1, hsjZ, by omega, ?_⟩
        rotate_left
        · simp only [List.length_append, List.length_singleton]; omega
        rw [List.append_assoc, List.singleton_append, hsj, ← hstep]; exact Hm
      -- equal keys: the read buffer's entry, both advance
      rw [_root_.decide_eq_false (show ¬ sint.Z (W64 0) < sint.Z (bytes.compareResult _ _) from
        fun h => hc2 ((compareResult_gt_iff _ _).1 h)), show decide (true = false) = false from rfl]
      wp_auto
      rw [if_pos (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z keys.len by omega)]
      wp_apply wp_load_slice_index keys (sint.Z j) ks (DFrac.own 1) _ (by omega) $$ [Hks] as Hks
      · iframe; ipureintro; rw [hjj]; exact hsb
      wp_apply (wp_slice_literal (V := GoSlice) [ks[sint.nat j]'(by omega)])
      try (isplitr; (ipureintro; rfl))
      iintro %lk ⟨Hlk, -⟩
      wp_apply (wp_slice_append ko klo _ [_] (DFrac.own 1)) $$ [Hko Hkoc Hlk] as %ko' ⟨Hko, Hkoc, -⟩
      · iframe
      rw [if_pos (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z vals.len by omega)]
      wp_apply wp_load_slice_index vals (sint.Z j) vs (DFrac.own 1) _ (by omega) $$ [Hvs] as Hvs
      · iframe; ipureintro; rw [hjj]; exact hsbv
      wp_apply (wp_slice_literal (V := GoSlice) [vs[sint.nat j]'(by omega)])
      try (isplitr; (ipureintro; rfl))
      iintro %lv ⟨Hlv, -⟩
      wp_apply (wp_slice_append vo vlo _ [_] (DFrac.own 1)) $$ [Hvo Hvoc Hlv] as %vo' ⟨Hvo, Hvoc, -⟩
      · iframe
      ihave #Hro' := rdSlices_snoc γ.db rtx klo (out.map Prod.fst) _ (B[sint.nat j]'hj).1 $$ [Hro]
      · iframe #; unfold rdB; ileft; iexact Hbs
      ihave #Hbsv := slicesAre_get _ _ _ _ _ hsbv hbv $$ Hva
      ihave #Hrv' := rdSlices_snoc γ.db rtx vlo (out.map Prod.snd) _ (B[sint.nat j]'hj).2 $$ [Hrv]
      · iframe #; unfold rdB; ileft; iexact Hbsv
      have hsi : sint.nat (i + W64 1) = sint.nat i + 1 := by word
      have hsiZ : 0 ≤ sint.Z (i + W64 1) := by word
      have hsj : sint.nat (j + W64 1) = sint.nat j + 1 := by word
      have hsjZ : 0 ≤ sint.Z (j + W64 1) := by word
      wp_for_post
      iframe
      iexists i + W64 1, j + W64 1, ko', vo', _, _, out ++ [B[sint.nat j]'hj]
      simp only [List.map_append, List.map_cons, List.map_nil]
      iframe; iframe #
      ipureintro
      have hstep : entMerge (D.drop (sint.nat i)) (B.drop (sint.nat j)) =
          B[sint.nat j]'hj :: entMerge (D.drop (sint.nat i + 1)) (B.drop (sint.nat j + 1)) := by
        rw [entMerge_drop_both D B _ _ hi hj, if_neg hc1, if_neg hc2]
      refine ⟨?_, hsiZ, by omega, hsjZ, by omega, ?_⟩
      rotate_left
      · simp only [List.length_append, List.length_singleton]; omega
      rw [List.append_assoc, List.singleton_append, hsi, hsj, ← hstep]; exact Hm
    · -- the read buffer done: bbolt's entry
      rw [show decide (true = decide (i = k2.len)) = false by
        rw [_root_.decide_eq_false (show ¬ i = k2.len by intro h; subst h; omega)]; rfl]
      wp_auto
      rw [show decide (true = decide (j = keys.len)) = true by
        rw [_root_.decide_eq_true (show j = keys.len by
          apply BitVec.eq_of_toInt_eq; show sint.Z j = sint.Z keys.len; omega)]; rfl]
      wp_auto
      have hii : (sint.Z i).toNat = sint.nat i := rfl
      have hjj : (sint.Z j).toNat = sint.nat j := rfl
      have hsk : kl2[sint.nat i]? = some (kl2[sint.nat i]'(by omega)) := List.getElem?_eq_getElem _
      have hsv : vl2[sint.nat i]? = some (vl2[sint.nat i]'(by omega)) := List.getElem?_eq_getElem _
      have hdk : (D.map Prod.fst)[sint.nat i]? = some (D[sint.nat i]'hi).1 := by simp [hi]
      have hdv : (D.map Prod.snd)[sint.nat i]? = some (D[sint.nat i]'hi).2 := by simp [hi]
      ihave #Hrk := rdSlices_get γ.db rtx _ _ _ _ _ hsk hdk $$ Hka2
      rw [if_pos (show 0 ≤ sint.Z i ∧ sint.Z i < sint.Z k2.len by omega)]
      wp_apply wp_load_slice_index k2 (sint.Z i) kl2 (DFrac.own 1) _ (by omega) $$ [Hk2] as Hk2
      · iframe; ipureintro; rw [hii]; exact hsk
      wp_apply (wp_slice_literal (V := GoSlice) [kl2[sint.nat i]'(by omega)])
      try (isplitr; (ipureintro; rfl))
      iintro %lk ⟨Hlk, -⟩
      wp_apply (wp_slice_append ko klo _ [_] (DFrac.own 1)) $$ [Hko Hkoc Hlk] as %ko' ⟨Hko, Hkoc, -⟩
      · iframe
      rw [if_pos (show 0 ≤ sint.Z i ∧ sint.Z i < sint.Z v2.len by omega)]
      wp_apply wp_load_slice_index v2 (sint.Z i) vl2 (DFrac.own 1) _ (by omega) $$ [Hv2] as Hv2
      · iframe; ipureintro; rw [hii]; exact hsv
      wp_apply (wp_slice_literal (V := GoSlice) [vl2[sint.nat i]'(by omega)])
      try (isplitr; (ipureintro; rfl))
      iintro %lv ⟨Hlv, -⟩
      wp_apply (wp_slice_append vo vlo _ [_] (DFrac.own 1)) $$ [Hvo Hvoc Hlv] as %vo' ⟨Hvo, Hvoc, -⟩
      · iframe
      ihave #Hro' := rdSlices_snoc γ.db rtx klo (out.map Prod.fst) _ (D[sint.nat i]'hi).1 $$ [Hro Hrk]
      · iframe #
      ihave #Hrdv := rdSlices_get γ.db rtx _ _ _ _ _ hsv hdv $$ Hva2
      ihave #Hrv' := rdSlices_snoc γ.db rtx vlo (out.map Prod.snd) _ (D[sint.nat i]'hi).2 $$ [Hrv Hrdv]
      · iframe #
      have hsi : sint.nat (i + W64 1) = sint.nat i + 1 := by word
      have hsiZ : 0 ≤ sint.Z (i + W64 1) := by word
      wp_for_post
      iframe
      iexists i + W64 1, j, ko', vo', _, _, out ++ [D[sint.nat i]'hi]
      simp only [List.map_append, List.map_cons, List.map_nil]
      iframe; iframe #
      ipureintro
      have hstep := entMerge_drop_right D B _ _ hi (show sint.nat j = B.length by omega)
      refine ⟨?_, hsiZ, by omega, Hij.2.2.1, Hij.2.2.2.1, ?_⟩
      rotate_left
      · simp only [List.length_append, List.length_singleton]; omega
      rw [List.append_assoc, List.singleton_append, hsi, ← hstep]; exact Hm
  · rw [_root_.decide_eq_false (show ¬ sint.Z i < sint.Z k2.len by omega)]
    wp_auto
    by_cases hj : sint.nat j < B.length
    · rw [_root_.decide_eq_true (show sint.Z j < sint.Z keys.len by omega)]
      rw [if_pos (decide_eq_true rfl)]
      wp_auto
      -- bbolt done: the read buffer's entry
      rw [show decide (true = decide (i = k2.len)) = true by
        rw [_root_.decide_eq_true (show i = k2.len by
          apply BitVec.eq_of_toInt_eq; show sint.Z i = sint.Z k2.len; omega)]; rfl]
      wp_auto
      have hii : (sint.Z i).toNat = sint.nat i := rfl
      have hjj : (sint.Z j).toNat = sint.nat j := rfl
      have hsb : ks[sint.nat j]? = some (ks[sint.nat j]'(by omega)) := List.getElem?_eq_getElem _
      have hsbv : vs[sint.nat j]? = some (vs[sint.nat j]'(by omega)) := List.getElem?_eq_getElem _
      have hbk' : (B.map Prod.fst)[sint.nat j]? = some (B[sint.nat j]'hj).1 := by simp [hj]
      have hbv : (B.map Prod.snd)[sint.nat j]? = some (B[sint.nat j]'hj).2 := by simp [hj]
      ihave #Hbs := slicesAre_get _ _ _ _ _ hsb hbk' $$ Hka
      rw [if_pos (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z keys.len by omega)]
      wp_apply wp_load_slice_index keys (sint.Z j) ks (DFrac.own 1) _ (by omega) $$ [Hks] as Hks
      · iframe; ipureintro; rw [hjj]; exact hsb
      wp_apply (wp_slice_literal (V := GoSlice) [ks[sint.nat j]'(by omega)])
      try (isplitr; (ipureintro; rfl))
      iintro %lk ⟨Hlk, -⟩
      wp_apply (wp_slice_append ko klo _ [_] (DFrac.own 1)) $$ [Hko Hkoc Hlk] as %ko' ⟨Hko, Hkoc, -⟩
      · iframe
      rw [if_pos (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z vals.len by omega)]
      wp_apply wp_load_slice_index vals (sint.Z j) vs (DFrac.own 1) _ (by omega) $$ [Hvs] as Hvs
      · iframe; ipureintro; rw [hjj]; exact hsbv
      wp_apply (wp_slice_literal (V := GoSlice) [vs[sint.nat j]'(by omega)])
      try (isplitr; (ipureintro; rfl))
      iintro %lv ⟨Hlv, -⟩
      wp_apply (wp_slice_append vo vlo _ [_] (DFrac.own 1)) $$ [Hvo Hvoc Hlv] as %vo' ⟨Hvo, Hvoc, -⟩
      · iframe
      ihave #Hro' := rdSlices_snoc γ.db rtx klo (out.map Prod.fst) _ (B[sint.nat j]'hj).1 $$ [Hro]
      · iframe #; unfold rdB; ileft; iexact Hbs
      ihave #Hbsv := slicesAre_get _ _ _ _ _ hsbv hbv $$ Hva
      ihave #Hrv' := rdSlices_snoc γ.db rtx vlo (out.map Prod.snd) _ (B[sint.nat j]'hj).2 $$ [Hrv]
      · iframe #; unfold rdB; ileft; iexact Hbsv
      have hsj : sint.nat (j + W64 1) = sint.nat j + 1 := by word
      have hsjZ : 0 ≤ sint.Z (j + W64 1) := by word
      wp_for_post
      iframe
      iexists i, j + W64 1, ko', vo', _, _, out ++ [B[sint.nat j]'hj]
      simp only [List.map_append, List.map_cons, List.map_nil]
      iframe; iframe #
      ipureintro
      have hstep := entMerge_drop_left D B _ _ (show sint.nat i = D.length by omega) hj
      refine ⟨?_, Hij.1, Hij.2.1, hsjZ, by omega, ?_⟩
      rotate_left
      · simp only [List.length_append, List.length_singleton]; omega
      rw [List.append_assoc, List.singleton_append, hsj, ← hstep]; exact Hm
    · cleanup_bool_decide
      rw [_root_.decide_eq_false (show ¬ sint.Z j < sint.Z keys.len by omega)]
      cleanup_bool_decide
      wp_auto
      have hres := merge_exit D B out _ _ n Hm Hij.2.2.2.2 (Or.inr ⟨by omega, by omega⟩)
      rw [← hres]
      iapply HΦ
      isplitl [Hrb Hrtx Hcm Hown Hlive]
      · iexists m, Pb, cm, tm; iframe; iframe #; ipureintro; exact Hwf
      iframe; iframe #

end proof

end EtcdGrove
end Perennial

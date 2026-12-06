/-
Lean-first (no Rocq counterpart).

# txnwork: the pure lemmas of `runTx`'s proof

- the store's writes keep it sorted by key and grow it by at most one entry (`keysSorted_setKey`,
  `keysSorted_putIgn`, `keysSorted_delRange`, `length_putIgn_le`, `length_delRange_le`);
- `runTxL` as a plain `foldl` of `runStepL` over the chosen branch (`runTxL_unfold`), as the Go loop
  runs it;
- a run keeps the store sorted (`runTxL_sorted`) and grows it by at most its number of results
  (`runTxL_len`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.StoreLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open Classical

section pure
variable [GooseExts]

theorem keysSorted_setKey (es : List entry) (k : GoString) (r : VR) (hs : KeysSorted es) :
    KeysSorted (setKeyL es k r) ∧ (setKeyL es k r).length ≤ es.length + 1 := by
  unfold setKeyL
  simp only
  obtain ⟨p, hp⟩ : ∃ p : entry → Bool, p = fun e => decide (go.GoStringLt e.key' k) := ⟨_, rfl⟩
  have hsplit := List.takeWhile_append_dropWhile (p := p) (l := es)
  have hfind : findL es k = (es.takeWhile p).length := by rw [hp]; rfl
  have htake : es.take (findL es k) = es.takeWhile p := by
    rw [hfind]
    calc es.take (es.takeWhile p).length
        = (es.takeWhile p ++ es.dropWhile p).take (es.takeWhile p).length := by rw [hsplit]
      _ = es.takeWhile p := by simp [-List.takeWhile_append_dropWhile]
  have hdrop : es.drop (findL es k) = es.dropWhile p := by
    rw [hfind]
    calc es.drop (es.takeWhile p).length
        = (es.takeWhile p ++ es.dropWhile p).drop (es.takeWhile p).length := by rw [hsplit]
      _ = es.dropWhile p := by simp [-List.takeWhile_append_dropWhile]
  have hA : ∀ a ∈ es.takeWhile p, go.GoStringLt a.key' k := by
    intro a ha; have := List.all_eq_true.1 (List.all_takeWhile (p := p) (l := es)) a ha
    simpa [hp] using this
  have hsD : KeysSorted (es.dropWhile p) := by
    have : KeysSorted (es.takeWhile p ++ es.dropWhile p) := by rw [hsplit]; exact hs
    exact (List.pairwise_append.1 this).2.1
  have hsA : KeysSorted (es.takeWhile p) := by
    have : KeysSorted (es.takeWhile p ++ es.dropWhile p) := by rw [hsplit]; exact hs
    exact (List.pairwise_append.1 this).1
  -- the entries after the new one have keys above `k`
  have hB : ∀ b ∈ es.drop (if (es[findL es k]?.map entry.key') = some k then findL es k + 1
      else findL es k), go.GoStringLt k b.key' := by
    rw [show es.drop (if (es[findL es k]?.map entry.key') = some k then findL es k + 1
        else findL es k) = (if (es[findL es k]?.map entry.key') = some k then
          (es.dropWhile p).drop 1 else es.dropWhile p) by
      split <;> rw [← hdrop]; simp [List.drop_drop, Nat.add_comm]]
    have hget : es[findL es k]? = (es.dropWhile p).head? := by
      rw [← hdrop, List.head?_drop]
    cases hd : es.dropWhile p with
    | nil => simp [hd]
    | cons e rest =>
      have hne : ¬ go.GoStringLt e.key' k := by
        have := List.head?_dropWhile_not p es
        rw [hd] at this
        simpa [hp] using this
      have hsr : KeysSorted (e :: rest) := hd ▸ hsD
      have hrest : ∀ b ∈ rest, go.GoStringLt e.key' b.key' := (List.pairwise_cons.1 hsr).1
      rw [hget, hd]
      simp only [List.head?_cons, Option.map_some, Option.some.injEq]
      split
      · rename_i heq
        intro b hb
        simp only [List.drop_succ_cons, List.drop_zero] at hb
        rw [← heq]; exact hrest b hb
      · rename_i hneq
        have hlt : go.GoStringLt k e.key' :=
          Classical.byContradiction fun h => hneq (go.goStringLt_eq_of_not_lt hne h)
        intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · exact hlt
        · exact go.goStringLt_trans hlt (hrest b hb)
  constructor
  · rw [htake]
    unfold KeysSorted
    rw [List.pairwise_append]
    refine ⟨hsA, ?_, ?_⟩
    · rw [List.pairwise_cons]
      refine ⟨fun b hb => hB b hb, ?_⟩
      have : KeysSorted (es.drop (if (es[findL es k]?.map entry.key') = some k then findL es k + 1
          else findL es k)) := List.Pairwise.sublist (List.drop_sublist _ _) hs
      exact this
    · intro a ha b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact hA a ha
      · exact go.goStringLt_trans (hA a ha) (hB b hb)
  · simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
    have := findL_le es k
    split <;> omega

theorem keysSorted_putIgn (es : List entry) (r : w64) (k v : GoString) (ign : w64) (hs : KeysSorted es) :
    KeysSorted (putIgnL es r k v ign) ∧ (putIgnL es r k v ign).length ≤ es.length + 1 := by
  unfold putIgnL putL
  split <;> exact keysSorted_setKey _ _ _ hs

theorem keysSorted_delRange (es : List entry) (key e : GoString) (hs : KeysSorted es) :
    KeysSorted (delRangeL es key e).1 ∧ (delRangeL es key e).1.length ≤ es.length := by
  unfold delRangeL
  exact ⟨List.Pairwise.sublist List.filter_sublist hs, List.length_filter_le _ _⟩

theorem foldl_attach_val {α β : Type} (l : List α) (f : β → α → β) (b : β) :
    (l.attach.foldl (fun acc x => f acc x.1) b) = l.foldl f b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => simp [List.attach_cons, List.foldl_map]

theorem foldl_inv {α β : Type} (P : β → Prop) (f : β → α → β) (l : List α) (b : β) (h0 : P b)
    (hs : ∀ b a, a ∈ l → P b → P (f b a)) : P (l.foldl f b) := by
  induction l generalizing b with
  | nil => exact h0
  | cons a l ih =>
    exact ih (f b a) (hs b a (List.mem_cons_self) h0) (fun b' a' ha' hb' => hs b' a' (List.mem_cons_of_mem _ ha') hb')

/-- One iteration of `runTx`'s loop, on the operation `op` of the transaction at place `idx`. -/
def runStepL (x : InM) (pre : List entry) (r : w64) (idx : Int) (acc : RunAcc) (op : TOp) : RunAcc :=
  if op.Kind' = W64 1 then
    (putIgnL acc.1 r op.Key' op.Val' op.Ign', acc.2.1 ++ [zRes (W64 1)], acc.2.2.1 ++ [op], true)
  else if op.Kind' = W64 2 then
    (( delRangeL acc.1 op.Key' op.End').1, acc.2.1 ++ [{ zRes (W64 2) with n := (delRangeL acc.1 op.Key' op.End').2 }],
      acc.2.2.1 ++ [op], Bool.or acc.2.2.2 (decide (0 < sint.Z (delRangeL acc.1 op.Key' op.End').2)))
  else if op.Kind' = W64 0 then
    (acc.1, acc.2.1 ++ [{ zRes (W64 0) with
                          kvs := (rangeAllL acc.1 op.Key' op.End' op.Opt').1,
                          count := (rangeAllL acc.1 op.Key' op.End' op.Opt').2,
                          more := moreL op.Opt' (rangeAllL acc.1 op.Key' op.End' op.Opt').2 }],
      acc.2.2.1 ++ [op], acc.2.2.2)
  else if op.Kind' = W64 3 then
    ((runTxL x pre acc.1 r (nodeTxL x idx (sint.Z op.Sub'))).1,
      acc.2.1 ++ { zRes (W64 3) with ok := (runTxL x pre acc.1 r (nodeTxL x idx (sint.Z op.Sub'))).2.2.2.2 } ::
        (runTxL x pre acc.1 r (nodeTxL x idx (sint.Z op.Sub'))).2.1,
      acc.2.2.1 ++ op :: (runTxL x pre acc.1 r (nodeTxL x idx (sint.Z op.Sub'))).2.2.1,
      Bool.or acc.2.2.2 (runTxL x pre acc.1 r (nodeTxL x idx (sint.Z op.Sub'))).2.2.2.1)
  else acc

theorem runTxL_unfold (x : InM) (pre kvs : List entry) (r : w64) (t : TxM) :
    runTxL x pre kvs r t =
      ((((if holdsAllL pre t.cmps then t.thn else t.els).foldl (runStepL x pre r t.idx) (kvs, [], [], false)).1,
        ((if holdsAllL pre t.cmps then t.thn else t.els).foldl (runStepL x pre r t.idx) (kvs, [], [], false)).2.1,
        ((if holdsAllL pre t.cmps then t.thn else t.els).foldl (runStepL x pre r t.idx) (kvs, [], [], false)).2.2.1,
        ((if holdsAllL pre t.cmps then t.thn else t.els).foldl (runStepL x pre r t.idx) (kvs, [], [], false)).2.2.2,
        holdsAllL pre t.cmps)) := by
  rw [runTxL]
  exact congrArg (fun acc : RunAcc => (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2, holdsAllL pre t.cmps))
    (foldl_attach_val (if holdsAllL pre t.cmps then t.thn else t.els) (runStepL x pre r t.idx) (kvs, [], [], false))

/-- A step's results extend the ones before it. -/
theorem runStepL_res (x : InM) (pre : List entry) (r : w64) (idx : Int) (acc : RunAcc) (op : TOp) :
    ∃ l, (runStepL x pre r idx acc op).2.1 = acc.2.1 ++ l := by
  unfold runStepL
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  · exact ⟨[], by simp⟩

theorem foldl_runStepL_res (x : InM) (pre : List entry) (r : w64) (idx : Int) (l : List TOp) (acc : RunAcc) :
    acc.2.1 <+: (l.foldl (runStepL x pre r idx) acc).2.1 := by
  apply foldl_inv (fun b : RunAcc => acc.2.1 <+: b.2.1) _ _ _ (List.prefix_refl _)
  intro b a _ hb
  obtain ⟨l', hl'⟩ := runStepL_res x pre r idx b a
  rw [hl']
  exact hb.trans (List.prefix_append _ _)

/-- A run keeps the store sorted, and grows it by at most one entry per result. -/
theorem runTxL_inv (x : InM) (pre : List entry) (r : w64) :
    ∀ (t : TxM) (kvs : List entry), KeysSorted kvs →
      KeysSorted (runTxL x pre kvs r t).1 ∧
        (runTxL x pre kvs r t).1.length ≤ kvs.length + (runTxL x pre kvs r t).2.1.length := by
  intro t
  induction hn : txMeasure x t using Nat.strongRecOn generalizing t with
  | _ n IH =>
  intro kvs hs
  rw [runTxL_unfold]
  simp only
  apply foldl_inv (fun b : RunAcc => KeysSorted b.1 ∧ b.1.length ≤ kvs.length + b.2.1.length)
  · exact ⟨hs, by simp⟩
  intro b op hmem ⟨hb1, hb2⟩
  unfold runStepL
  split
  · have := keysSorted_putIgn b.1 r op.Key' op.Val' op.Ign' hb1
    refine ⟨this.1, ?_⟩
    simp only [List.length_append, List.length_singleton]; omega
  split
  · have := keysSorted_delRange b.1 op.Key' op.End' hb1
    refine ⟨this.1, ?_⟩
    simp only [List.length_append, List.length_singleton]; omega
  split
  · refine ⟨hb1, ?_⟩
    simp only [List.length_append, List.length_singleton]; omega
  split
  · have hlt : txMeasure x (nodeTxL x t.idx (sint.Z op.Sub')) < n := by
      rw [← hn]; exact txMeasure_lt x t _ (ne_of_mem_ite hmem)
    have := IH _ hlt _ rfl b.1 hb1
    refine ⟨this.1, ?_⟩
    simp only [List.length_append, List.length_cons]; omega
  · exact ⟨hb1, hb2⟩

theorem runStepL_inv (x : InM) (pre : List entry) (r : w64) (idx : Int) (b : RunAcc) (op : TOp)
    (hs : KeysSorted b.1) :
    KeysSorted (runStepL x pre r idx b op).1 ∧
      (runStepL x pre r idx b op).1.length + b.2.1.length ≤ b.1.length + (runStepL x pre r idx b op).2.1.length := by
  unfold runStepL
  split
  · have := keysSorted_putIgn b.1 r op.Key' op.Val' op.Ign' hs
    refine ⟨this.1, ?_⟩
    simp only [List.length_append, List.length_singleton]; omega
  split
  · have := keysSorted_delRange b.1 op.Key' op.End' hs
    refine ⟨this.1, ?_⟩
    simp only [List.length_append, List.length_singleton]; omega
  split
  · refine ⟨hs, ?_⟩
    simp only [List.length_append, List.length_singleton]; omega
  split
  · have := runTxL_inv x pre r (nodeTxL x idx (sint.Z op.Sub')) b.1 hs
    refine ⟨this.1, ?_⟩
    simp only [List.length_append, List.length_cons]; omega
  · exact ⟨hs, Nat.le_refl _⟩

theorem foldl_runStepL_inv (x : InM) (pre : List entry) (r : w64) (idx : Int) (l : List TOp) (b : RunAcc)
    (K : Nat) (hs : KeysSorted b.1) (hl : b.1.length ≤ K + b.2.1.length) :
    KeysSorted (l.foldl (runStepL x pre r idx) b).1 ∧
      (l.foldl (runStepL x pre r idx) b).1.length ≤ K + (l.foldl (runStepL x pre r idx) b).2.1.length := by
  apply foldl_inv (fun b : RunAcc => KeysSorted b.1 ∧ b.1.length ≤ K + b.2.1.length) _ _ _ ⟨hs, hl⟩
  intro b op _ ⟨hb1, hb2⟩
  have := runStepL_inv x pre r idx b op hb1
  exact ⟨this.1, by omega⟩

theorem foldl_take_succ {α β : Type} (f : β → α → β) (l : List α) (b : β) (j : Nat) (a : α)
    (h : l[j]? = some a) : (l.take (j + 1)).foldl f b = f ((l.take j).foldl f b) a := by
  rw [List.take_add_one, h]; simp [List.foldl_append]

/-- A step of the loop has at most the run's results. -/
theorem runStepL_le_final (x : InM) (pre : List entry) (r : w64) (idx : Int) (l : List TOp) (b : RunAcc)
    (j : Nat) (a : TOp) (h : l[j]? = some a) :
    (runStepL x pre r idx ((l.take j).foldl (runStepL x pre r idx) b) a).2.1.length ≤
      (l.foldl (runStepL x pre r idx) b).2.1.length := by
  rw [← foldl_take_succ (runStepL x pre r idx) l b j a h]
  conv => rhs; rw [← List.take_append_drop (j + 1) l, List.foldl_append]
  exact (foldl_runStepL_res x pre r idx _ _).length_le


/-- A sorted store of workload keys has at most `NKeys` entries (`mrun`'s bound on the store). -/
theorem kvs_length_le_wks (es : List entry) (hs : KeysSorted es) (hk : ∀ e ∈ es, e.key' ∈ wksL) :
    es.length ≤ 1024 := by
  have hnd : (es.map entry.key').Nodup := by
    unfold KeysSorted at hs
    rw [List.Nodup, List.pairwise_map]
    exact hs.imp (fun {a b} (h : go.GoStringLt a.key' b.key') (he : a.key' = b.key') =>
      go.goStringLt_irrefl _ (he ▸ h))
  have hsub : es.map entry.key' ⊆ wksL := by
    intro k hk'; obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk'; exact hk e he
  have := (List.subperm_of_subset hnd hsub).length_le
  simpa [wksL] using this

end pure

end etcd_txnlin
end EtcdGrove
end Perennial

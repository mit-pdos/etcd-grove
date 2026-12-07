/-
Lean-first (no Rocq counterpart).

# txnwork: a transaction's results are at most its input's size (`mrun`'s bound)

`runTx`'s spec takes `ks.length + results < 2^63`. A run visits each node a nested transaction
references at most once when no node is referenced twice (`WorkIn`'s `(allRefs x).Nodup`):

- `kidsAt x i`: the nodes the operations at place `i` (`opsAt`: the input's, or node `i`'s)
  reference after `i`; `reachAt x i`: the nodes reachable from `i`, as a list;
- references only go to later places and each node is referenced from one place
  (`rawRefs_opsAt_uniq`), so the nodes reachable from `i` are distinct (`reachAt_nodup`: the
  places reaching a node form a chain, `reachAt_chain`);
- a run's results are at most the operations at the places it may visit (`runTxL_res_le`, with
  `wTot`), so at most `sizeIn x` (`runTxL_top_res_le_size`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.RunLemmas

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

/-! ## Sums -/

theorem sublist_sum_le {l₁ l₂ : List Nat} (h : l₁.Sublist l₂) : l₁.sum ≤ l₂.sum := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => simp only [List.sum_cons]; omega
  | cons_cons a _ ih => simp only [List.sum_cons]; omega

theorem subperm_sum_le {l₁ l₂ : List Int} (f : Int → Nat) (h : l₁.Subperm l₂) :
    (l₁.map f).sum ≤ (l₂.map f).sum := by
  obtain ⟨l, hp, hs⟩ := h
  rw [← (hp.map f).sum_nat]
  exact sublist_sum_le (hs.map f)

theorem sum_map_le {α : Type} (l : List α) (f g : α → Nat) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    omega

theorem sum_range_getD (l : List NodeM) (d : NodeM) (f : NodeM → Nat) :
    ((List.range l.length).map fun k => f (l.getD k d)).sum = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, List.sum_cons, List.getD_cons_zero]
    rw [← ih]
    congr 2

/-! ## References -/

/-- The nested-transaction references of `ops`. -/
def rawRefs (ops : List TOp) : List Int :=
  (ops.filter fun op => decide (op.Kind' = W64 3)).map fun op => sint.Z op.Sub'

theorem rawRefs_append (a b : List TOp) : rawRefs (a ++ b) = rawRefs a ++ rawRefs b := by
  simp [rawRefs, List.filter_append]

/-- A node's operations. -/
def nodeOps (n : NodeM) : List TOp := n.thn ++ n.els

theorem rawRefs_flatMap (l : List NodeM) :
    rawRefs (l.flatMap nodeOps) = l.flatMap fun n => rawRefs (nodeOps n) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.flatMap_cons, rawRefs_append, ih]

theorem allRefs_eq (x : InM) :
    allRefs x = rawRefs (x.thn ++ x.els) ++ x.subs.flatMap (fun n => rawRefs (nodeOps n)) := by
  rw [← rawRefs_flatMap, ← rawRefs_append]; rfl

/-- The operations at place `i`: the input's (`i < 0`) or node `i`'s. -/
def opsAt (x : InM) (i : Int) : List TOp :=
  if i < 0 then x.thn ++ x.els else nodeOps (x.subs.getD i.toNat ⟨[], [], []⟩)

/-- The nodes `ops`, at place `i`, reference after `i`. -/
def refsIn (x : InM) (i : Int) (ops : List TOp) : List Int :=
  (rawRefs ops).filter fun s => decide (i < s ∧ s < x.subs.length)

theorem refsIn_append (x : InM) (i : Int) (a b : List TOp) :
    refsIn x i (a ++ b) = refsIn x i a ++ refsIn x i b := by
  simp only [refsIn, rawRefs_append, List.filter_append]

theorem mem_refsIn {x : InM} {i s : Int} {ops : List TOp} :
    s ∈ refsIn x i ops ↔ s ∈ rawRefs ops ∧ i < s ∧ s < x.subs.length := by
  simp [refsIn]

/-- The nodes the operations at place `i` reference after `i`. -/
def kidsAt (x : InM) (i : Int) : List Int := refsIn x i (opsAt x i)

theorem kidsAt_gt {x : InM} {i s : Int} (h : s ∈ kidsAt x i) : i < s ∧ s < x.subs.length :=
  (mem_refsIn.1 h).2

theorem kidsAt_sublist (x : InM) (i : Int) : (kidsAt x i).Sublist (rawRefs (opsAt x i)) :=
  List.filter_sublist

/-- The nodes reachable from place `i`. -/
def reachAt (x : InM) (i : Int) : List Int :=
  kidsAt x i ++ (kidsAt x i).attach.flatMap fun (p : {s // s ∈ kidsAt x i}) => reachAt x p.1
termination_by ((x.subs.length : Int) - i).toNat
decreasing_by have := kidsAt_gt p.2; omega

theorem flatMap_attach_val {α β : Type} (l : List α) (g : α → List β) :
    (l.attach.flatMap fun p => g p.1) = l.flatMap g := by
  conv => rhs; rw [← List.attach_map_subtype_val l]
  rw [List.flatMap_map]

theorem reachAt_eq (x : InM) (i : Int) :
    reachAt x i = kidsAt x i ++ (kidsAt x i).flatMap (reachAt x) := by
  rw [reachAt, flatMap_attach_val]

theorem mem_reachAt {x : InM} {i j : Int} :
    j ∈ reachAt x i ↔ j ∈ kidsAt x i ∨ ∃ s ∈ kidsAt x i, j ∈ reachAt x s := by
  rw [reachAt_eq, List.mem_append, List.mem_flatMap]

theorem reachAt_gt (x : InM) : ∀ (i j : Int), j ∈ reachAt x i → i < j ∧ j < x.subs.length := by
  intro i
  induction hn : ((x.subs.length : Int) - i).toNat using Nat.strongRecOn generalizing i with
  | _ n IH =>
  intro j hj
  rcases mem_reachAt.1 hj with h | ⟨s, hs, h⟩
  · exact kidsAt_gt h
  · have h1 := kidsAt_gt hs
    have h2 := IH _ (by omega) s rfl j h
    omega

/-- A reachable node is a child of the place, or of a reachable node. -/
theorem reachAt_tail (x : InM) :
    ∀ (i j : Int), j ∈ reachAt x i → ∃ k, (k = i ∨ k ∈ reachAt x i) ∧ j ∈ kidsAt x k := by
  intro i
  induction hn : ((x.subs.length : Int) - i).toNat using Nat.strongRecOn generalizing i with
  | _ n IH =>
  intro j hj
  rcases mem_reachAt.1 hj with h | ⟨s, hs, h⟩
  · exact ⟨i, Or.inl rfl, h⟩
  · have h1 := kidsAt_gt hs
    obtain ⟨k, hk, hkj⟩ := IH _ (by omega) s rfl j h
    refine ⟨k, Or.inr ?_, hkj⟩
    rcases hk with e | m
    · rw [e]; exact mem_reachAt.2 (Or.inl hs)
    · exact mem_reachAt.2 (Or.inr ⟨s, hs, m⟩)

/-! ## No node referenced twice -/

theorem rawRefs_opsAt_nodup (x : InM) (hnd : (allRefs x).Nodup) (i : Int) :
    (rawRefs (opsAt x i)).Nodup := by
  rw [allRefs_eq, List.nodup_append] at hnd
  obtain ⟨hA, hB, -⟩ := hnd
  unfold opsAt
  split
  · exact hA
  · rw [List.Nodup, List.pairwise_flatMap] at hB
    by_cases hi : i.toNat < x.subs.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact hB.1 _ (List.getElem_mem hi)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      exact List.nodup_nil

theorem kidsAt_nodup (x : InM) (hnd : (allRefs x).Nodup) (i : Int) : (kidsAt x i).Nodup :=
  (rawRefs_opsAt_nodup x hnd i).sublist (kidsAt_sublist x i)

/-- A node is referenced from one place. -/
theorem rawRefs_opsAt_uniq (x : InM) (hnd : (allRefs x).Nodup) (k1 k2 j : Int)
    (h1 : -1 ≤ k1) (h1' : k1 < x.subs.length) (h2 : -1 ≤ k2) (h2' : k2 < x.subs.length)
    (hj1 : j ∈ rawRefs (opsAt x k1)) (hj2 : j ∈ rawRefs (opsAt x k2)) : k1 = k2 := by
  rw [allRefs_eq, List.nodup_append] at hnd
  obtain ⟨-, hB, hAB⟩ := hnd
  rw [List.Nodup, List.pairwise_flatMap, List.pairwise_iff_getElem] at hB
  have hnode : ∀ k : Int, (hk0 : 0 ≤ k) → (hk : k < x.subs.length) →
      opsAt x k = nodeOps (x.subs[k.toNat]'(by omega)) := by
    intro k hk0 hk
    unfold opsAt
    rw [if_neg (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      Option.getD_some]
  have hmemB : ∀ k : Int, 0 ≤ k → k < x.subs.length → j ∈ rawRefs (opsAt x k) →
      j ∈ x.subs.flatMap (fun n => rawRefs (nodeOps n)) := by
    intro k hk0 hk hj
    rw [hnode k hk0 hk] at hj
    exact List.mem_flatMap.2 ⟨_, List.getElem_mem _, hj⟩
  have hA : ∀ k : Int, k < 0 → opsAt x k = x.thn ++ x.els := by
    intro k hk; unfold opsAt; rw [if_pos hk]
  by_cases c1 : k1 < 0 <;> by_cases c2 : k2 < 0
  · omega
  · rw [hA k1 c1] at hj1
    exact absurd rfl (hAB j hj1 j (hmemB k2 (by omega) h2' hj2))
  · rw [hA k2 c2] at hj2
    exact absurd rfl (hAB j hj2 j (hmemB k1 (by omega) h1' hj1))
  · rw [hnode k1 (by omega) h1'] at hj1
    rw [hnode k2 (by omega) h2'] at hj2
    rcases Int.lt_trichotomy k1 k2 with hlt | heq | hgt
    · exact absurd rfl (hB.2 k1.toNat k2.toNat (by omega) (by omega) (by omega) j hj1 j hj2)
    · exact heq
    · exact absurd rfl (hB.2 k2.toNat k1.toNat (by omega) (by omega) (by omega) j hj2 j hj1)

theorem kidsAt_uniq (x : InM) (hnd : (allRefs x).Nodup) {k1 k2 j : Int}
    (h1 : -1 ≤ k1) (h2 : -1 ≤ k2) (hj1 : j ∈ kidsAt x k1) (hj2 : j ∈ kidsAt x k2) : k1 = k2 := by
  have a1 := mem_refsIn.1 hj1
  have a2 := mem_refsIn.1 hj2
  exact rawRefs_opsAt_uniq x hnd k1 k2 j h1 (by omega) h2 (by omega) a1.1 a2.1

/-- The places reaching a node form a chain. -/
theorem reachAt_chain (x : InM) (hnd : (allRefs x).Nodup) :
    ∀ (j s1 s2 : Int), -1 ≤ s1 → -1 ≤ s2 → j ∈ reachAt x s1 → j ∈ reachAt x s2 →
      s1 = s2 ∨ s1 ∈ reachAt x s2 ∨ s2 ∈ reachAt x s1 := by
  intro j
  induction hn : j.toNat using Nat.strongRecOn generalizing j with
  | _ n IH =>
  intro s1 s2 h1 h2 hj1 hj2
  obtain ⟨k1, hk1, hkj1⟩ := reachAt_tail x s1 j hj1
  obtain ⟨k2, hk2, hkj2⟩ := reachAt_tail x s2 j hj2
  have lo1 : -1 ≤ k1 := by
    rcases hk1 with e | m
    · omega
    · have := reachAt_gt x s1 k1 m; omega
  have lo2 : -1 ≤ k2 := by
    rcases hk2 with e | m
    · omega
    · have := reachAt_gt x s2 k2 m; omega
  have e12 : k1 = k2 := kidsAt_uniq x hnd lo1 lo2 hkj1 hkj2
  subst e12
  rcases hk1 with e1 | m1 <;> rcases hk2 with e2 | m2
  · left; omega
  · right; left; rw [← e1]; exact m2
  · right; right; rw [← e2]; exact m1
  · have g := kidsAt_gt hkj1
    have := reachAt_gt x s1 k1 m1
    exact IH k1.toNat (by omega) k1 rfl s1 s2 h1 h2 m1 m2

/-- **The nodes reachable from a place are distinct.** -/
theorem reachAt_nodup (x : InM) (hnd : (allRefs x).Nodup) :
    ∀ i, -1 ≤ i → (reachAt x i).Nodup := by
  intro i
  induction hn : ((x.subs.length : Int) - i).toNat using Nat.strongRecOn generalizing i with
  | _ n IH =>
  intro hi
  have D1 : ∀ s ∈ kidsAt x i, ∀ j ∈ reachAt x s, j ∉ kidsAt x i := by
    intro s hs j hj hji
    have gs := kidsAt_gt hs
    obtain ⟨k, hk, hkj⟩ := reachAt_tail x s j hj
    have gk : s ≤ k := by
      rcases hk with e | m
      · omega
      · have := reachAt_gt x s k m; omega
    have := kidsAt_uniq x hnd (by omega) hi hkj hji
    omega
  rw [reachAt_eq, List.nodup_append]
  refine ⟨kidsAt_nodup x hnd i, ?_, ?_⟩
  · rw [List.Nodup, List.pairwise_flatMap]
    refine ⟨fun s hs => ?_, ?_⟩
    · have gs := kidsAt_gt hs
      exact IH _ (by omega) s rfl (by omega)
    · refine List.Pairwise.imp_of_mem ?_ (kidsAt_nodup x hnd i)
      intro a b ha hb hab y hya z hzb hyz
      subst hyz
      have ga := kidsAt_gt ha
      have gb := kidsAt_gt hb
      rcases reachAt_chain x hnd y a b (by omega) (by omega) hya hzb with e | m | m
      · exact hab e
      · exact D1 b hb a m ha
      · exact D1 a ha b m hb
  · intro a ha b hb hab
    subst hab
    obtain ⟨s, hs, hbs⟩ := List.mem_flatMap.1 hb
    exact D1 s hs a hbs ha

/-! ## The bound -/

/-- The operations at a place. -/
def wAt (x : InM) (j : Int) : Nat := (opsAt x j).length

/-- The operations at place `i` and at the places reachable from it. -/
def wTot (x : InM) (i : Int) : Nat := (opsAt x i).length + ((reachAt x i).map (wAt x)).sum

theorem sum_wTot (x : InM) (K : List Int) :
    (K.map (wTot x)).sum = (K.map (wAt x)).sum + ((K.flatMap (reachAt x)).map (wAt x)).sum := by
  induction K with
  | nil => rfl
  | cons a K ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append,
      ih, wTot, wAt]
    try omega

theorem wTot_unfold (x : InM) (i : Int) :
    wTot x i = (opsAt x i).length + ((kidsAt x i).map (wTot x)).sum := by
  rw [wTot, reachAt_eq, List.map_append, List.sum_append, sum_wTot]
  try omega

/-- **A run's results are at most the operations it may visit.** -/
theorem runTxL_res_le (x : InM) (pre : List entry) (r : w64) :
    ∀ (t : TxM), -1 ≤ t.idx → ∀ (kvs : List entry),
      (runTxL x pre kvs r t).2.1.length ≤
        t.thn.length + t.els.length + ((refsIn x t.idx (t.thn ++ t.els)).map (wTot x)).sum := by
  intro t
  induction hn : txMeasure x t using Nat.strongRecOn generalizing t with
  | _ n IH =>
  intro ht kvs
  have key : ∀ (l : List TOp), (∀ op ∈ l, op ∈ (if holdsAllL pre t.cmps then t.thn else t.els)) →
      ∀ acc : RunAcc, (l.foldl (runStepL x pre r t.idx) acc).2.1.length ≤
        acc.2.1.length + l.length + ((refsIn x t.idx l).map (wTot x)).sum := by
    intro l
    induction l with
    | nil => intro _ acc; simp [refsIn, rawRefs]
    | cons op l ihl =>
      intro hl acc
      have hop : op ∈ (if holdsAllL pre t.cmps then t.thn else t.els) := hl op List.mem_cons_self
      have h1 := ihl (fun o ho => hl o (List.mem_cons_of_mem _ ho)) (runStepL x pre r t.idx acc op)
      have h2 : (runStepL x pre r t.idx acc op).2.1.length ≤
          acc.2.1.length + 1 + ((refsIn x t.idx [op]).map (wTot x)).sum := by
        unfold runStepL
        by_cases k1 : op.Kind' = W64 1
        · rw [if_pos k1]; simp only [List.length_append, List.length_singleton]; omega
        rw [if_neg k1]
        by_cases k2 : op.Kind' = W64 2
        · rw [if_pos k2]; simp only [List.length_append, List.length_singleton]; omega
        rw [if_neg k2]
        by_cases k0 : op.Kind' = W64 0
        · rw [if_pos k0]; simp only [List.length_append, List.length_singleton]; omega
        rw [if_neg k0]
        by_cases k3 : op.Kind' = W64 3
        · rw [if_pos k3]
          simp only [List.length_append, List.length_cons]
          have hlt : txMeasure x (nodeTxL x t.idx (sint.Z op.Sub')) < n := by
            rw [← hn]; exact txMeasure_lt x t _ (ne_of_mem_ite hop)
          by_cases hv : t.idx < sint.Z op.Sub' ∧ sint.Z op.Sub' < x.subs.length
          · obtain ⟨nd, hnd⟩ : ∃ nd, nd = x.subs.getD (sint.Z op.Sub').toNat ⟨[], [], []⟩ :=
              ⟨_, rfl⟩
            have hc : nodeTxL x t.idx (sint.Z op.Sub') = ⟨nd.cmps, nd.thn, nd.els, sint.Z op.Sub'⟩ := by
              unfold nodeTxL; rw [if_pos hv, hnd]
            have hops : opsAt x (sint.Z op.Sub') = nd.thn ++ nd.els := by
              unfold opsAt nodeOps; rw [if_neg (by omega), hnd]
            have hr : refsIn x t.idx [op] = [sint.Z op.Sub'] := by
              simp [refsIn, rawRefs, k3, hv]
            have hw := wTot_unfold x (sint.Z op.Sub')
            unfold kidsAt at hw
            rw [hops, List.length_append] at hw
            have hih := IH _ hlt _ rfl (by rw [hc]; dsimp only; omega) acc.1
            rw [hc] at hih ⊢
            simp only at hih
            rw [hr]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
            omega
          · have hc : nodeTxL x t.idx (sint.Z op.Sub') = ⟨[], [], [], x.subs.length⟩ := by
              unfold nodeTxL; rw [if_neg hv]
            have hr : refsIn x t.idx [op] = [] := by
              simp [refsIn, rawRefs, k3, hv]
            have hih := IH _ hlt _ rfl (by rw [hc]; dsimp only; omega) acc.1
            rw [hc] at hih ⊢
            simp only [List.length_nil, List.nil_append, refsIn, rawRefs, List.filter_nil,
              List.map_nil, List.sum_nil, Nat.add_zero] at hih
            rw [hr]
            simp only [List.map_nil, List.sum_nil]
            omega
        · rw [if_neg k3]; omega
      rw [List.foldl_cons, show refsIn x t.idx (op :: l) = refsIn x t.idx [op] ++ refsIn x t.idx l
        from refsIn_append x t.idx [op] l, List.map_append, List.sum_append, List.length_cons]
      omega
  rw [runTxL_unfold]
  simp only
  have h := key _ (fun _ h => h) (kvs, [], [], false)
  rw [refsIn_append, List.map_append, List.sum_append]
  by_cases hc : holdsAllL pre t.cmps = true
  · simp only [hc, ↓reduceIte, List.length_nil] at h ⊢; omega
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.length_nil] at h ⊢; omega

theorem runTxL_top_res_le (x : InM) (pre kvs : List entry) (r : w64) :
    (runTxL x pre kvs r (topTxL x)).2.1.length ≤ wTot x (-1) := by
  have h : (runTxL x pre kvs r (topTxL x)).2.1.length ≤
      x.thn.length + x.els.length + ((refsIn x (-1) (x.thn ++ x.els)).map (wTot x)).sum :=
    runTxL_res_le x pre r (topTxL x) (Int.le_refl _) kvs
  have h4 : opsAt x (-1) = x.thn ++ x.els := by unfold opsAt; rw [if_pos (by omega)]
  rw [wTot_unfold]
  unfold kidsAt
  rw [h4, List.length_append]
  omega

theorem wTot_top_le (x : InM) (hnd : (allRefs x).Nodup) : wTot x (-1) ≤ sizeIn x := by
  have hN := reachAt_nodup x hnd (-1) (Int.le_refl _)
  have hsub : reachAt x (-1) ⊆ (List.range x.subs.length).map (fun k : Nat => (k : Int)) := by
    intro j hj
    have := reachAt_gt x (-1) j hj
    exact List.mem_map.2 ⟨j.toNat, List.mem_range.2 (by omega), by omega⟩
  have h1 := subperm_sum_le (wAt x) (List.subperm_of_subset hN hsub)
  have h2 : ((List.range x.subs.length).map (fun k : Nat => (k : Int))).map (wAt x) =
      (List.range x.subs.length).map (fun k => (fun n => (nodeOps n).length)
        (x.subs.getD k ⟨[], [], []⟩)) := by
    rw [List.map_map]
    congr 1 <;> (try funext k) <;> (try simp [Function.comp, wAt, opsAt])
  rw [h2] at h1
  have h1' := Nat.le_trans h1
    (Nat.le_of_eq (sum_range_getD x.subs ⟨[], [], []⟩ (fun n => (nodeOps n).length)))
  have h3 : (x.subs.map fun n => (nodeOps n).length).sum ≤
      (x.subs.map fun n => 1 + n.cmps.length + n.thn.length + n.els.length).sum :=
    sum_map_le _ _ _ (fun n _ => by simp only [nodeOps, List.length_append]; omega)
  have h4 : opsAt x (-1) = x.thn ++ x.els := by unfold opsAt; rw [if_pos (by omega)]
  unfold wTot sizeIn
  rw [h4, List.length_append]
  omega

/-- **`mrun`'s bound on a transaction's results.** -/
theorem runTxL_top_res_le_size (x : InM) (hw : WorkIn x) (pre kvs : List entry) (r : w64) :
    (runTxL x pre kvs r (topTxL x)).2.1.length ≤ sizeIn x :=
  Nat.le_trans (runTxL_top_res_le x pre kvs r) (wTot_top_le x hw.1)

end pure

end etcd_txnlin
end EtcdGrove
end Perennial

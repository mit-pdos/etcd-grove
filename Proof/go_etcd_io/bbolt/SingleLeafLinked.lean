/- A bucket with at most one committed entry cannot have a branch root.
Each branch child contributes at least one entry to the ordered leaf walk. -/
module

public import Proof.go_etcd_io.bbolt.Model.Cursor
public import Proof.go_etcd_io.bbolt.Read.GetFacts

@[expose] public section

namespace Perennial.EtcdGrove.bbolt

private theorem length_flatMap_ge {α β : Type} (xs : List α) (f : α → List β)
    (h : ∀ x ∈ xs, 0 < (f x).length) : xs.length ≤ (xs.flatMap f).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [List.length_cons, List.flatMap_cons, List.length_append]
    omega

variable [GooseExts]

/-- A leaf accounts for its own entries. A branch accounts for at least
one entry per child, since treeKeys rules out empty children. -/
private theorem pageCount_le_walk (P : Pages) (pht : Nat → Nat) (hht : pageHts P pht)
    (fuel id : Nat) (lo hi : Option (List w8)) (pg : List w8)
    (hk : treeKeys P id lo hi) (hp : P !! id = some pg) (hf : pht id < fuel) :
    pageCount pg ≤ ((leavesF fuel P id).flatMap leafEnts).length := by
  induction fuel generalizing id lo hi pg with
  | zero => omega
  | succ fuel ih =>
    cases hk with
    | leaf _ pg' _ _ hp' hl _ _ =>
      rw [hp] at hp'
      cases hp'
      simp [leavesF, hp, hl, leafEnts]
    | branch _ pg' _ _ _ hp' hb _ _ hkind hchild =>
      rw [hp] at hp'
      cases hp'
      have hnl : pageFlags pg ≠ leafPageFlag := by
        rw [hb]; simp [branchPageFlag, leafPageFlag]
      simp only [leavesF, hp, hnl, ite_false, List.flatMap_assoc]
      have hlen : pageCount pg = (List.range (pageCount pg)).length := List.length_range.symm
      refine Nat.le_trans (Nat.le_of_eq hlen) (length_flatMap_ge _ _ ?_)
      intro i hi
      rw [List.mem_range] at hi
      obtain ⟨c, hc, hpos, -⟩ := hkind i hi
      have he := (hht id pg hp).2 hb i hi
      exact Nat.lt_of_lt_of_le hpos (ih _ _ _ c (hchild i hi) hc (by omega))

/-- The same root entry determines the writer's base root and base map.
Inline buckets and new generations have root zero. -/
private theorem root_entry (v : View) (T : TxView) (n : GoString) (hb : v.data = T.base)
    (hr : wRoot v T n ≠ 0) :
    ∃ bv, (n, bv) ∈ treeEntries v.pages v.root ∧
      T.base !! n = some (bktOfPage v.pages bv) ∧ wRoot v T n = inBucketRoot bv := by
  rw [← hb]
  unfold View.data
  rw [ofList_lookup_find, find?_map_fst]
  unfold wRoot baseRoot baseVal at hr ⊢
  split at hr
  · rename_i hg
    rw [ite_eq_left hg]
    cases hf : (treeEntries v.pages v.root).find? (fun e => decide (e.1 = n)) with
    | none => rw [hf] at hr; exact absurd rfl hr
    | some e =>
      have hn : e.1 = n := by simpa using List.find?_some hf
      refine ⟨e.2, ?_, rfl, rfl⟩
      rw [← hn]
      exact List.mem_of_find?_eq_some hf
  exact absurd rfl hr

/-- If the writer's base bucket has at most one entry and its root is
a page of the committed view, that page must be a leaf. -/
theorem sole_root_leaf (T : TxView) (n : GoString)
    (hs : (bktEnts ((T.base !! n).getD ∅)).length ≤ 1)
    (v : View) (hv : viewWF v) (hb : v.data = T.base) (pg : List w8)
    (hp : v.pages !! wRoot v T n = some pg) : pageFlags pg = leafPageFlag := by
  have h2 := (Read.viewWF_page v hv _ pg hp).1
  obtain ⟨bv, hmem, hm, hr⟩ := root_entry v T n hb (by omega)
  have hn : inBucketRoot bv ≠ 0 := by omega
  rw [hr] at hp
  obtain ⟨-, ht, hk⟩ := rBktOK_of v hv bv (Or.inr ⟨n, hmem⟩)
  rcases ht with ⟨hi, -⟩ | ⟨-, hwm, hw⟩
  · exact absurd hi hn
  obtain ⟨C, hok, hvC⟩ := hv
  have hpv : v.pages = C.pages := by rw [← hvC]; rfl
  have hrv : v.root = C.root := by rw [← hvC]; rfl
  have hd : T.base = treeData C := by rw [← hb]; unfold View.data treeData; rw [hpv, hrv]
  rw [hm] at hs
  rw [hd] at hm
  obtain ⟨bv', hmem', -, he⟩ := bktEnts_treeEntries' C hok n _ hm
  rw [hpv, hrv] at hmem
  have hsorted : Ents.esSorted (treeEntries C.pages C.root) :=
    TreeEnts.leavesF_sorted C hok _ _ _ _ hok.1.2.2.1
  have heq := esSorted_key_inj _ hsorted _ _ hmem hmem' rfl
  have heq' : bv = bv' := congrArg Prod.snd heq
  subst bv'
  rw [← hpv] at he
  simp only [Option.getD_some, he, bktEntries, bktLeaves, hn, ite_false] at hs
  obtain ⟨pht, hht⟩ := hok.1.2.2.2
  rw [← hpv] at hht
  have hf := pht_lt_size v.pages hwm pht hht _ hw
  have hc := pageCount_le_walk v.pages pht hht _ _ _ _ pg (hk hn) hp hf
  have hsmall : pageCount pg ≤ 1 := Nat.le_trans hc hs
  cases hk hn with
  | leaf _ _ _ _ hp' hl _ _ => rw [hp] at hp'; cases hp'; exact hl
  | branch _ _ _ _ _ hp' _ hcount _ _ _ => rw [hp] at hp'; cases hp'; omega

theorem sole_root (T : TxView) (n : GoString)
    (hs : (bktEnts ((T.base !! n).getD ∅)).length ≤ 1)
    (v : View) (hv : viewWF v) (hb : v.data = T.base) (pg : List w8)
    (hp : v.pages !! wRoot v T n = some pg) : pageFlags pg ≠ branchPageFlag := by
  rw [sole_root_leaf T n hs v hv hb pg hp]
  decide

end Perennial.EtcdGrove.bbolt

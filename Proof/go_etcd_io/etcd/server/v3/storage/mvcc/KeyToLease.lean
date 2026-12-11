/-
**`restore`'s map of keys to leases** (2026-11-06; until then `restore` was specified only over
entries without a lease). Lean-first (no Rocq counterpart). Pure.

`restoreChunk` updates `keyToLease` per entry of the `Key` bucket, in order: a tombstone, or a put
without a lease, deletes the key; a put with a lease sets it (`ktlStep`). `ktlApply M ents` is the
map after the entries `ents` from `M`. `ktlItems M ks` is the lessor's item map after
`restore`'s `Attach` of the keys `ks` (in order) of `M` to their leases, from the empty one.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.RestoreRecs
public import Proof.go_etcd_io.etcd.server.v3.lease.InvLessor

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

/-- One entry's update of `keyToLease` (`restoreChunk`'s branches). -/
def mvcc.ktlStep (M : GMap GoString w64) (e : mvcc.KvEnt) : GMap GoString w64 :=
  if e.tomb then GMap.delete e.kv.key M
  else if e.kv.lease = W64 0 then GMap.delete e.kv.key M
  else GMap.insert e.kv.key e.kv.lease M

/-- The map after the entries `ents`, in order. -/
def mvcc.ktlApply (M : GMap GoString w64) (ents : List mvcc.KvEnt) : GMap GoString w64 :=
  ents.foldl mvcc.ktlStep M

theorem mvcc.ktlApply_nil (M : GMap GoString w64) : mvcc.ktlApply M [] = M := rfl

theorem mvcc.ktlApply_append (M : GMap GoString w64) (a b : List mvcc.KvEnt) :
    mvcc.ktlApply M (a ++ b) = mvcc.ktlApply (mvcc.ktlApply M a) b := by
  unfold mvcc.ktlApply; exact List.foldl_append

theorem mvcc.ktlApply_snoc (M : GMap GoString w64) (a : List mvcc.KvEnt) (e : mvcc.KvEnt) :
    mvcc.ktlApply M (a ++ [e]) = mvcc.ktlStep (mvcc.ktlApply M a) e := by
  rw [mvcc.ktlApply_append]; rfl

/-- With no entry leased, the map from `∅` stays empty. -/
theorem mvcc.ktlApply_noLease (ents : List mvcc.KvEnt) (h : ∀ e ∈ ents, e.kv.lease = W64 0) :
    mvcc.ktlApply (∅ : GMap GoString w64) ents = ∅ := by
  unfold mvcc.ktlApply
  suffices ∀ (es : List mvcc.KvEnt), (∀ e ∈ es, e.kv.lease = W64 0) →
      es.foldl mvcc.ktlStep (∅ : GMap GoString w64) = ∅ from this ents h
  intro es
  induction es with
  | nil => intro _; rfl
  | cons e es ih =>
    intro he
    simp only [List.foldl_cons]
    have h0 : mvcc.ktlStep (∅ : GMap GoString w64) e = ∅ := by
      unfold mvcc.ktlStep
      rw [he e (by simp)]
      split <;> simp [GMap.delete_empty]
    rw [h0]
    exact ih (fun e' h' => he e' (by simp [h']))

section items
variable [GooseExts]

/-- The lessor's item map after `Attach`ing the keys `ks` of `M`, in order, each to its lease
(`restore`'s loop over `keyToLease`), from the empty map. -/
def mvcc.ktlItems (M : GMap GoString w64) (ks : List GoString) :
    GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64 :=
  ⟨fun it => if it.Key' ∈ ks then M.lookup it.Key' else none,
   ⟨ks.map (fun k => go_etcd_io.etcd.server.v3.lease.LeaseItem.mk k), by
     intro it h
     by_cases hk : it.Key' ∈ ks
     · exact List.mem_map.2 ⟨it.Key', hk, by cases it; rfl⟩
     · simp [hk] at h⟩⟩

theorem mvcc.ktlItems_lookup (M : GMap GoString w64) (ks : List GoString)
    (it : go_etcd_io.etcd.server.v3.lease.LeaseItem) :
    (mvcc.ktlItems M ks).lookup it = if it.Key' ∈ ks then M.lookup it.Key' else none := rfl

theorem mvcc.ktlItems_nil (M : GMap GoString w64) : mvcc.ktlItems M [] = ∅ := by
  apply GMap.ext; intro it; rw [mvcc.ktlItems_lookup]; simp

theorem mvcc.ktlItems_snoc (M : GMap GoString w64) (ks : List GoString) (k : GoString) (l : w64)
    (h : M.lookup k = some l) :
    mvcc.ktlItems M (ks ++ [k]) = lease.insertAll (mvcc.ktlItems M ks) [⟨k⟩] l := by
  apply GMap.ext
  intro it
  show (if it.Key' ∈ ks ++ [k] then M.lookup it.Key' else none) =
    (if (⟨k⟩ : go_etcd_io.etcd.server.v3.lease.LeaseItem) = it then some l
      else (if it.Key' ∈ ks then M.lookup it.Key' else none))
  by_cases h1 : it.Key' = k
  · have : it = ⟨k⟩ := by cases it; simp_all
    subst this; simp [h]
  · have : (⟨k⟩ : go_etcd_io.etcd.server.v3.lease.LeaseItem) ≠ it := by
      intro h'; subst h'; exact h1 rfl
    simp [this, h1]

end items

/-! ### The map's cost (C′ step 3, #90, 2026-12-09)

`restoreChunk` converts each entry's key (`string(rkv.kv.Key)`), which raises a persistent receipt by
at least the key's cost (`lease.keyCost`), so the receipt it ends with pays the map's keys
(`ktlCost`), and so the lessor's item map `restore` attaches (`itemCost_ktlItems_le`). -/

section cost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]

/-- **The cost of a key-to-lease map**: its keys' costs (`lease.keyCost`), summed. -/
def mvcc.ktlCost (M : GMap GoString w64) : Nat := (M.domList.map lease.keyCost).sum

theorem mvcc.ktlCost_empty : mvcc.ktlCost (∅ : GMap GoString w64) = 0 := by
  have h : (∅ : GMap GoString w64).domList = [] := by
    apply List.eq_nil_iff_forall_not_mem.2
    intro k hk
    have h1 := (GMap.mem_dom_list _ k).1 hk
    exact Bool.false_ne_true h1
  unfold mvcc.ktlCost; rw [h]; rfl

/-- A map whose keys are keys of `M`, but for `k`, costs at most `M` and `k`. -/
theorem mvcc.ktlCost_le_add {M N : GMap GoString w64} (k : GoString)
    (h : ∀ k', k' ≠ k → (N.lookup k').isSome → (M.lookup k').isSome) :
    mvcc.ktlCost N ≤ mvcc.ktlCost M + lease.keyCost k := by
  unfold mvcc.ktlCost
  have hnd := GMap.nodup_dom_list M
  by_cases hk : (M.lookup k).isSome
  · have := lease.sum_map_le_of_nodup_subset lease.keyCost (GMap.nodup_dom_list N) hnd
      (fun a ha => by
        rw [GMap.mem_dom_list] at ha ⊢
        by_cases e : a = k
        · subst e; exact hk
        · exact h a e ha)
    omega
  · have hnd' : (k :: M.domList).Nodup :=
      List.nodup_cons.2 ⟨fun hm => hk ((GMap.mem_dom_list M k).1 hm), hnd⟩
    have := lease.sum_map_le_of_nodup_subset lease.keyCost (GMap.nodup_dom_list N) hnd'
      (fun a ha => by
        rw [GMap.mem_dom_list] at ha
        by_cases e : a = k
        · subst e; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ ((GMap.mem_dom_list M a).2 (h a e ha)))
    simp only [List.map_cons, List.sum_cons] at this
    omega

/-- One entry's update adds at most its key's cost. -/
theorem mvcc.ktlCost_step_le (M : GMap GoString w64) (e : mvcc.KvEnt) :
    mvcc.ktlCost (mvcc.ktlStep M e) ≤ mvcc.ktlCost M + lease.keyCost e.kv.key := by
  apply mvcc.ktlCost_le_add
  intro k' hk' hs
  unfold mvcc.ktlStep at hs
  have hne : e.kv.key ≠ k' := fun h => hk' h.symm
  split at hs
  · rw [GMap.lookup_delete_ne _ hne] at hs; exact hs
  · split at hs
    · rw [GMap.lookup_delete_ne _ hne] at hs; exact hs
    · rw [GMap.lookup_insert_ne _ _ hne] at hs; exact hs

/-- **The lessor's item map `restore` attaches costs at most the map.** -/
theorem mvcc.itemCost_ktlItems_le (M : GMap GoString w64) (ks : List GoString) :
    lease.itemCost (mvcc.ktlItems M ks) ≤ mvcc.ktlCost M := by
  unfold lease.itemCost mvcc.ktlCost
  have hinj : ∀ a b : go_etcd_io.etcd.server.v3.lease.LeaseItem, a.Key' = b.Key' → a = b := by
    intro a b h; cases a; cases b; simp_all
  have hmap : ∀ l : List go_etcd_io.etcd.server.v3.lease.LeaseItem, l.Nodup →
      (l.map (·.Key')).Nodup := by
    intro l
    induction l with
    | nil => intro _; exact List.nodup_nil
    | cons x l ih =>
      intro hl
      rw [List.nodup_cons] at hl
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => hl.1 ?_, ih hl.2⟩
      obtain ⟨y, hy, e⟩ := List.mem_map.1 hm
      rw [hinj y x e] at hy
      exact hy
  have hnd : ((mvcc.ktlItems M ks).domList.map (·.Key')).Nodup :=
    hmap _ (GMap.nodup_dom_list _)
  have := lease.sum_map_le_of_nodup_subset lease.keyCost hnd (GMap.nodup_dom_list M)
    (fun a ha => by
      obtain ⟨it, hit, rfl⟩ := List.mem_map.1 ha
      rw [GMap.mem_dom_list] at hit ⊢
      rw [mvcc.ktlItems_lookup] at hit
      split at hit
      · exact hit
      · exact absurd hit (by simp))
  simp only [List.map_map] at this
  exact this

end cost

section costRcpt
open Iris Iris.BI Iris.ProofMode
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- **`restore`'s receipt for the restored log** (C′ step 3): a receipt paying a map of keys `M`
pays the pending item map when that is `restore`'s attached keys of `M` (`ktlItems M ks`). -/
theorem mvcc.pendCost_ktl (ilog : mvcc.Log) (pend : List mvcc.Change) (M : GMap GoString w64)
    (ks : List GoString) (B : Nat) (h : mvcc.pendItems ilog pend = mvcc.ktlItems M ks)
    (hB : mvcc.ktlCost M ≤ B) :
    ⧖B ⊢ mvcc.pendCost (GF := GF) ilog pend := by
  iintro #H
  unfold mvcc.pendCost lease.itemCostRcpt
  iexists B
  iframe H
  ipureintro
  rw [h]
  exact Nat.le_trans (mvcc.itemCost_ktlItems_le M ks) hB

end costRcpt

end EtcdGrove
end Perennial

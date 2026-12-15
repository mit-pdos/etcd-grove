/- Client-visible lease observations across server generations. A snapshot is
indexed by the length of a prefix of the member's request log. Only membership
is exposed. A snapshot does not confer ownership of a runtime lease pointer. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageLeasesOn
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorSlot

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.leaseview
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts]

def validLog (k : KVNames) (L : List EntryModel) : Prop :=
  (k.lm = .mono → plainLogOn .mono L) ∧ (k.lm = .revocable → (srvGrantLog L).Nodup)

theorem grantLog_prefix {L M : List EntryModel} (h : L <+: M) : srvGrantLog L <+: srvGrantLog M := by
  obtain ⟨B, rfl⟩ := h
  unfold srvGrantLog logRevGrantIds
  rw [List.filter_append, List.filterMap_append]
  exact List.prefix_append _ _

theorem validLog.prefix {k : KVNames} {L M : List EntryModel} (hv : validLog k M)
    (h : L <+: M) : validLog k L :=
  ⟨fun hm e he => hv.1 hm e (h.subset he), fun hr => (hv.2 hr).sublist (grantLog_prefix h).sublist⟩

theorem granted (k : KVNames) (L : List EntryModel) (id : w64) (hi : id ∈ (kvLeases k L).ids) :
    id ∈ srvGrantLog L := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hi
  unfold kvLeases kvFold claimMask at hq
  rcases kvRaftOfOn_table_mem _ _ _ _ q hq with h | h
  · cases h
  exact srvGrantLog_claimMask h

theorem mono_mem (k : KVNames) {L M : List EntryModel} (h : L <+: M)
    (hm : k.lm = .mono) (hv : validLog k M) (p : w64 × w64)
    (hp : p ∈ kvLeases k L) : p ∈ kvLeases k M := by
  obtain ⟨B, rfl⟩ := h
  unfold kvLeases kvFold claimMask
  rw [claimMaskFrom_append, kvRaftOfOn_append]
  exact kvRaftOfOn_table_mono _ _ _ _ (claimMaskFrom_forall
    (fun e he => hv.1 hm e (List.mem_append_right _ he)) (fun _ _ _ hd => absurd rfl hd)) p hp

theorem rev_mem (k : KVNames) {L M : List EntryModel} (h : L <+: M)
    (hr : k.lm = .revocable) (hv : validLog k M) (p : w64 × w64)
    (hg : p.1 ∈ srvGrantLog L) (hp : p ∈ kvLeases k M) : p ∈ kvLeases k L := by
  obtain ⟨B, rfl⟩ := h
  unfold kvLeases kvFold claimMask at hp
  rw [claimMaskFrom_append, kvRaftOfOn_append] at hp
  rcases kvRaftOfOn_table_mem _ _ _ _ p hp with h | h
  · exact h
  have hn := hv.2 hr
  have he : srvGrantLog (L ++ B) = srvGrantLog L ++ srvGrantLog B := by
    unfold srvGrantLog logRevGrantIds; rw [List.filter_append, List.filterMap_append]
  rw [he] at hn
  exact absurd rfl ((List.nodup_append.1 hn).2.2 _ hg _ (srvGrantLog_claimMask h))

/-- If an id is live at both ends of an interval it is live throughout. -/
theorem live_between (k : KVNames) {L M N : List EntryModel} (h : L <+: M) (h' : M <+: N)
    (hm : k.lm ≠ .none) (hv : validLog k N) (id : w64) (hi : id ∈ (kvLeases k L).ids)
    (hj : id ∈ (kvLeases k N).ids) : id ∈ (kvLeases k M).ids := by
  cases he : k.lm with
  | none => exact absurd he hm
  | mono =>
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hi
    exact List.mem_map.2 ⟨q, mono_mem k h he (hv.prefix h') q hq, rfl⟩
  | revocable =>
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hj
    exact List.mem_map.2 ⟨q, rev_mem k h' he hv q ((grantLog_prefix h).subset (granted k _ _ hi)) hq, rfl⟩

def idMap : List w64 → GMap w64 Loc
  | [] => ∅
  | id :: ids => (idMap ids).insert id null

theorem idMap_lookup (ids : List w64) (id : w64) : (idMap ids).lookup id = some null ↔ id ∈ ids := by
  induction ids with
  | nil => simp [idMap]
  | cons x xs ih =>
    by_cases h : id = x
    · subst x; simp [idMap]
    · rw [idMap, GMap.lookup_insert_ne _ _ (Ne.symm h)]
      simp [h, ih]

def snap (k : KVNames) (L : List EntryModel) : lease.LSnap :=
  (idMap (kvLeases k L).ids, ∅, ∅)

def history (k : KVNames) (L : List EntryModel) : List lease.LSnap :=
  (List.range (L.length + 1)).map fun n => snap k (L.take n)

theorem history_get (k : KVNames) (L : List EntryModel) (i : Nat) (hi : i ≤ L.length) :
    (history k L)[i]? = some (snap k (L.take i)) := by
  have hl : i < (history k L).length := by simp [history]; omega
  rw [List.getElem?_eq_getElem hl]
  simp [history]

theorem history_length (k : KVNames) (L : List EntryModel) : (history k L).length = L.length + 1 := by
  simp [history]

theorem history_prefix (k : KVNames) {L M : List EntryModel} (h : L <+: M) :
    history k L <+: history k M := by
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem
  · rw [List.length_take, history_length, history_length, Nat.min_eq_left (Nat.add_le_add_right h.length_le 1)]
  intro i hi hj
  rw [List.getElem_take]
  have he : L.take i = M.take i := by
    rw [history_length] at hi
    have h1 := congrArg (List.take i) (List.prefix_iff_eq_take.mp h)
    rwa [List.take_take, Nat.min_eq_left (by omega : i ≤ L.length)] at h1
  simp [history, he]

theorem snap_mem (k : KVNames) (L : List EntryModel) (id : w64) :
    ((snap k L).1.lookup id).isSome ↔ id ∈ (kvLeases k L).ids := by
  unfold snap
  generalize (kvLeases k L).ids = ids
  change (GMap.lookup (idMap ids) id).isSome ↔ _
  induction ids with
  | nil => simp [idMap]
  | cons x xs ih =>
    by_cases h : id = x
    · subst x; simp [idMap]
    · rw [idMap, GMap.lookup_insert_ne _ _ (Ne.symm h)]
      simp [h, ih]

theorem snapshot_at (k : KVNames) (L : List EntryModel) (i : Nat) (σ : lease.LSnap)
    (h : (history k L)[i]? = some σ) : σ = snap k (L.take i) := by
  have hi := List.getElem?_eq_some_iff.mp h
  have hl := hi.choose
  rw [history_length] at hl
  exact Option.some.inj (h.symm.trans (history_get k L i (by omega)))

theorem absent_stays (k : KVNames) (hm : k.lm ≠ .none) (L : List EntryModel) (hv : validLog k L)
    (i j n : Nat) (σ ρ τ : lease.LSnap) (id : w64)
    (hf : (σ.1.lookup id).isSome ∧ i ≤ j ∧ ρ.1.lookup id = none ∧ j ≤ n)
    (hi : (history k L)[i]? = some σ) (hj : (history k L)[j]? = some ρ)
    (hn : (history k L)[n]? = some τ) : τ.1.lookup id = none := by
  rw [snapshot_at k L i σ hi, snapshot_at k L j ρ hj] at hf
  rw [snapshot_at k L n τ hn]
  apply Classical.byContradiction; intro he
  have h := live_between k (List.take_prefix_take_left hf.2.1) (List.take_prefix_take_left hf.2.2.2)
    hm (hv.prefix (List.take_prefix _ L)) id ((snap_mem _ _ _).mp hf.1)
      ((snap_mem _ _ _).mp (Option.isSome_iff_ne_none.mpr he))
  have hh := (snap_mem _ _ _).mpr h
  simp [hf.2.2.1] at hh

theorem ttl_agree (k : KVNames) {L M : List EntryModel} (h : L <+: M) (hv : validLog k M)
    (hr : k.lm = .revocable) {id t t' : w64}
    (hl : (id,t) ∈ kvLeases k L) (hm : (id,t') ∈ kvLeases k M) : t = t' := by
  have hn : (kvLeases k L).ids.Nodup := by
    unfold kvLeases kvFold; exact kvRaftOfOn_table_nodup _ _ _ _ List.nodup_nil
  have hg := granted k L id (List.mem_map.2 ⟨_, hl, rfl⟩)
  exact (Prod.mk.inj (table_eq_of_id hn hl (rev_mem k h hr hv _ hg hm) rfl)).2

end Perennial.EtcdGrove.etcd_dist.leaseview

/- Lean-first (no Rocq counterpart).

# The mirror workload's copy, as a model (#102 item 8, 2026-12-22)

`mirrorRound` copies the prefix `mi/` into a Go map from keys to `mirrorKV`s: `SyncBase`'s key-values, then the watch's
events applied in order. The pure part of its proof:

- `MirOk M p s`: the map `M` is exactly the key-values of the state `s` under `p` (a key's `mirrorKV` is `mkvOf` of its
  key-value). It holds of the copy of a base (`mirOk_base`) and determines the map's size (`mirOk_size`).
- `mirApply M ev`: the workload's step at an event. The prefix's events of the revisions `[lo, hi)` of a well-formed log
  take the copy at `lo - 1` to the copy at `hi - 1` (`mirOk_events`), and so, for a state of etcd, a watch response's
  events do (`mirOk_rangeEvents`); a range of revisions without events keeps the copy (`mirOk_before_first`: up to the
  revision before the first event's).
-/
module

public import Code.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchStep
public import Proof.go_etcd_io.etcd.client.v3.KMWatchDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open mvcc txn client go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.client (mirrorKV)

variable [GooseExts]

/-- **A key-value's `mirrorKV`** (`mirrorOf`): every field but the key. -/
def mkvOf (kv : EtcdKv) : mirrorKV :=
  { val' := kv.value, create' := kv.createRev, mod' := kv.modRev, ver' := kv.version, lease' := kv.lease }

/-- **The map `M` is the copy of the prefix `p`** in the key-values `s`. -/
def MirOk (M : GMap GoString mirrorKV) (p : GoString) (s : List EtcdKv) : Prop :=
  ∀ k, M !! k = if p <+: k then (findKey k s).map mkvOf else none

/-- **The workload's step at an event.** -/
def mirApply (M : GMap GoString mirrorKV) (ev : EvM) : GMap GoString mirrorKV :=
  if ev.del then GMap.delete ev.kv.key M else <[ev.kv.key := mkvOf ev.kv]> M

/-- The copy of a list of key-values, as `mirrorRound`'s loop over the pages builds it. -/
def mirIns (M : GMap GoString mirrorKV) (kvs : List EtcdKv) : GMap GoString mirrorKV :=
  kvs.foldl (fun M kv => <[kv.key := mkvOf kv]> M) M

theorem mirIns_lookup_none : ∀ (kvs : List EtcdKv) (M : GMap GoString mirrorKV) (k : GoString),
    (∀ v ∈ kvs, v.key ≠ k) → mirIns M kvs !! k = M !! k
  | [], _, _, _ => rfl
  | v :: vs, M, k, h => by
    show mirIns (<[v.key := mkvOf v]> M) vs !! k = _
    rw [mirIns_lookup_none vs _ k (fun w hw => h w (List.mem_cons_of_mem _ hw)),
      GMap.lookup_insert_ne _ _ (h v List.mem_cons_self)]

theorem mirIns_lookup : ∀ (kvs : List EtcdKv) (M : GMap GoString mirrorKV) (k : GoString),
    kvs.Pairwise etcdKvLess → mirIns M kvs !! k = ((findKey k kvs).map mkvOf).or (M !! k)
  | [], _, _, _ => rfl
  | v :: vs, M, k, hs => by
    show mirIns (<[v.key := mkvOf v]> M) vs !! k = _
    have ⟨h1, h2⟩ := List.pairwise_cons.1 hs
    by_cases hk : v.key = k
    · rw [mirIns_lookup_none vs _ k (fun w hw he => by
        have := h1 w hw
        unfold etcdKvLess at this
        rw [hk, he] at this
        exact absurd this (go.goStringLt_irrefl _))]
      subst hk
      rw [GMap.lookup_insert]
      simp [findKey]
    · rw [mirIns_lookup vs _ k h2, GMap.lookup_insert_ne _ _ hk]
      simp [findKey, hk]

/-- **The copy of a prefix's key-values**, inserted in the empty map, is the prefix's copy. -/
theorem mirOk_base (p : GoString) (s : List EtcdKv) (hs : s.Pairwise etcdKvLess) :
    MirOk (mirIns ∅ (s.filter fun v => decide (p <+: v.key))) p s := by
  intro k
  rw [mirIns_lookup _ _ _ (hs.filter _)]
  rw [show ((∅ : GMap GoString mirrorKV) !! k) = none from rfl, Option.or_none]
  by_cases hk : p <+: k
  · rw [if_pos hk]
    rw [txn.findKey_filter_of (fun k => decide (p <+: k)) k (by simpa using hk)]
  · rw [if_neg hk]
    have : findKey k (s.filter fun v => decide (p <+: v.key)) = none := by
      unfold findKey
      rw [List.find?_eq_none]
      intro v hv
      have := (List.mem_filter.1 hv).2
      simp only [decide_eq_true_eq] at this ⊢
      intro h; exact hk (h ▸ this)
    rw [this]; rfl

theorem mirOk_unique {M M' : GMap GoString mirrorKV} {p : GoString} {s : List EtcdKv}
    (h : MirOk M p s) (h' : MirOk M' p s) : M = M' :=
  GMap.map_eq fun k => (h k).trans (h' k).symm

theorem mirIns_size : ∀ (kvs : List EtcdKv) (M : GMap GoString mirrorKV), kvs.Pairwise etcdKvLess →
    (∀ v ∈ kvs, M !! v.key = none) → GMap.size (mirIns M kvs) = GMap.size M + kvs.length
  | [], _, _, _ => rfl
  | v :: vs, M, hs, hn => by
    show GMap.size (mirIns (<[v.key := mkvOf v]> M) vs) = _
    have ⟨h1, h2⟩ := List.pairwise_cons.1 hs
    rw [mirIns_size vs _ h2, GMap.map_size_insert_None _ _ _ (hn v List.mem_cons_self),
      List.length_cons]
    · omega
    · intro w hw
      rw [GMap.lookup_insert_ne]
      · exact hn w (List.mem_cons_of_mem _ hw)
      · intro he
        have := h1 w hw
        unfold etcdKvLess at this
        rw [he] at this
        exact absurd this (go.goStringLt_irrefl _)

/-- **The copy has as many keys as the prefix has key-values.** -/
theorem mirOk_size {M : GMap GoString mirrorKV} {p : GoString} {s : List EtcdKv}
    (hs : s.Pairwise etcdKvLess) (h : MirOk M p s) :
    GMap.size M = (s.filter fun v => decide (p <+: v.key)).length := by
  rw [mirOk_unique h (mirOk_base p s hs), mirIns_size _ _ (hs.filter _) (fun _ _ => rfl),
    GMap.map_size_empty, Nat.zero_add]

/-- **Each of the prefix's key-values is in the copy.** -/
theorem mirOk_lookup {M : GMap GoString mirrorKV} {p : GoString} {s : List EtcdKv}
    (hs : s.Pairwise etcdKvLess) (h : MirOk M p s) {kv : EtcdKv}
    (hkv : kv ∈ s.filter fun v => decide (p <+: v.key)) : M !! kv.key = some (mkvOf kv) := by
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hkv
  rw [h kv.key, if_pos (by simpa using h2), txn.findKey_of_mem_sorted hs h1]
  rfl

/-! ## The events -/

/-- One change's event takes the copy before it to the copy after it. -/
theorem mirOk_change {M : GMap GoString mirrorKV} {p : GoString} {s : List EtcdKv} (m : Nat)
    (hm : W64 (m : Int) ≠ W64 0) (hs : s.Pairwise etcdKvLess) (hc : CrPos s) (c : Change)
    (h : MirOk M p s) :
    MirOk (((evOfKv m (v3rpc.chKv (W64 (m : Int)) s c)) :: []).filter (fun ev => decide (p <+: ev.kv.key))
      |>.foldl mirApply M) p (applyChange (W64 (m : Int)) s c) := by
  have hkey : (evOfKv m (v3rpc.chKv (W64 (m : Int)) s c)).kv.key = c.key := by
    unfold evOfKv; split <;> simp [v3rpc.chKv_key]
  by_cases hp : p <+: c.key
  · rw [List.filter_cons_of_pos (by rw [hkey]; simpa using hp)]
    simp only [List.filter_nil, List.foldl_cons, List.foldl_nil]
    intro k
    cases c with
    | del k' =>
      have he : evOfKv m (v3rpc.chKv (W64 (m : Int)) s (.del k')) =
          ⟨true, { zeroKv k' with modRev := W64 m }, none⟩ := by
        unfold evOfKv v3rpc.chKv; simp [zeroKv]
      rw [he]
      simp only [mirApply, ↓reduceIte, zeroKv, applyChange]
      rw [GMap.lookup_delete_iff, findKey_filter_ne, h k]
      by_cases hk : k' = k
      · simp [hk]
      · simp [hk]
    | put k' v l =>
      have hf : findKey k' (applyChange (W64 (m : Int)) s (.put k' v l)) =
          some (v3rpc.chKv (W64 (m : Int)) s (.put k' v l)) := by
        have := v3rpc.changeKv_zero (W64 (m : Int)) s hs (.put k' v l) []
        exact this
      have hcr : (v3rpc.chKv (W64 (m : Int)) s (.put k' v l)).createRev ≠ W64 0 :=
        hc.applyChange _ hm (.put k' v l) _ (findKey_mem hf)
      have he : evOfKv m (v3rpc.chKv (W64 (m : Int)) s (.put k' v l)) =
          ⟨false, v3rpc.chKv (W64 (m : Int)) s (.put k' v l), none⟩ := by
        unfold evOfKv; rw [if_neg hcr]
      rw [he]
      simp only [mirApply, Bool.false_eq_true, ↓reduceIte, v3rpc.chKv_key]
      rw [GMap.lookup_insert_eq_iff]
      by_cases hk : k' = k
      · subst hk
        have hp' : p <+: k' := hp
        rw [hf]; simp [Change.key, hp']
      · simp only [Change.key, hk, ↓reduceIte]
        rw [h k]
        show _ = if p <+: k then (findKey k (putKv _ k' v l s)).map mkvOf else none
        rw [findKey_putKv_other hs _ k k' v l hk]
  · rw [List.filter_cons_of_neg (by rw [hkey]; simpa using hp)]
    intro k
    simp only [List.filter_nil, List.foldl_nil]
    rw [h k]
    by_cases hk : p <+: k
    · rw [if_pos hk, if_pos hk]
      have hne : c.key ≠ k := fun he => hp (he ▸ hk)
      congr 1
      cases c with
      | put k' v l => exact (findKey_putKv_other hs _ k k' v l hne).symm
      | del k' =>
        simp only [applyChange]
        rw [findKey_filter_ne]
        simp only [Change.key] at hne
        simp [hne]
    · rw [if_neg hk, if_neg hk]

/-- A revision's events under the prefix take the copy before it to the copy after it. -/
theorem mirOk_rev {p : GoString} (m : Nat) (hm : W64 (m : Int) ≠ W64 0) :
    ∀ (cs : List Change) (s : List EtcdKv) (M : GMap GoString mirrorKV), s.Pairwise etcdKvLess → CrPos s →
      MirOk M p s →
      MirOk (((evsOfRevM m s cs).filter (fun ev => decide (p <+: ev.kv.key))).foldl mirApply M) p
        (applyChanges (W64 (m : Int)) s cs)
  | [], _, _, _, _, h => h
  | c :: cs, s, M, hs, hc, h => by
    rw [v3rpc.evsOfRevM_cons m s hs c cs, ← List.singleton_append, List.filter_append,
      List.foldl_append, applyChanges_cons]
    exact mirOk_rev m hm cs _ _ (applyChange_sorted hs _ c) (hc.applyChange _ hm c)
      (mirOk_change m hm hs hc c h)

/-- The watch events of a prefix's range are the log's with a key under it. -/
theorem watchEvents_pfx (L : Log) (p : GoString) (hp : p ≠ []) (lo hi : Nat) :
    watchEvents L (pfxRange p) lo hi = (logEvents L lo hi).filter (fun ev => decide (p <+: ev.kv.key)) := by
  unfold watchEvents
  apply List.filter_congr
  intro ev _
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  exact pfxRange_cov p hp _

/-- **The prefix's events of `[lo, hi)`** take the copy at `lo - 1` to the copy at `hi - 1`. -/
theorem mirOk_events {p : GoString} (hp : p ≠ []) (L : Log) (hwf : LogWf' L) (hlen : L.length < 2 ^ 63)
    (lo : Nat) (hlo : 1 ≤ lo) (M : GMap GoString mirrorKV) (h : MirOk M p (stateAt L (lo - 1))) :
    ∀ n, lo + n ≤ L.length →
      MirOk ((watchEvents L (pfxRange p) lo (lo + n)).foldl mirApply M) p (stateAt L (lo + n - 1))
  | 0, _ => by rw [Nat.add_zero, watchEvents_empty L _ (Nat.le_refl _)]; exact h
  | n + 1, hn => by
    have ih := mirOk_events hp L hwf hlen lo hlo M h n (by omega)
    rw [watchEvents_append L _ (show lo ≤ lo + n by omega) (show lo + n ≤ lo + (n + 1) by omega),
      List.foldl_append, watchEvents_pfx L p hp (lo + n) (lo + (n + 1)),
      show lo + (n + 1) = (lo + n) + 1 by omega, logEvents_succ]
    have hx : lo + n < L.length := by omega
    have hst : stateAt L (lo + n + 1 - 1) =
        applyChanges (W64 ((lo + n : Nat) : Int)) (stateAt L (lo + n - 1)) (L.getD (lo + n) []) := by
      obtain ⟨j, hj⟩ : ∃ j, lo + n = j + 1 := ⟨lo + n - 1, by omega⟩
      rw [hj] at hx ⊢
      rw [show j + 1 + 1 - 1 = j + 1 by omega, txn.stateAt_succ L j hx, show j + 1 - 1 = j by omega,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx]
      rfl
    rw [hst]
    refine mirOk_rev (lo + n) ?_ _ _ _ (stateAt_sorted L _) (CrPos.stateAt L hwf hlen _) ih
    intro h0
    have := W64_inj_of_lt (a := lo + n) (b := 0) (by omega) (by omega) h0
    omega

/-- No event of the prefix in a range of revisions keeps the copy. -/
theorem mirOk_none {p : GoString} (hp : p ≠ []) (L : Log) (hwf : LogWf' L) (hlen : L.length < 2 ^ 63)
    (a b : Nat) (hab : a ≤ b) (hb : b < L.length) (M : GMap GoString mirrorKV)
    (h : MirOk M p (stateAt L a)) (hn : watchEvents L (pfxRange p) (a + 1) (b + 1) = []) :
    MirOk M p (stateAt L b) := by
  have := mirOk_events hp L hwf hlen (a + 1) (by omega) M (by simpa using h) (b - a) (by omega)
  rw [show a + 1 + (b - a) = b + 1 by omega, hn] at this
  simpa using this

/-! ## A state of etcd -/

/-- A state's key-values at a revision it is well formed to are its log's. -/
theorem at_kvs_log {σ : KVState} {r : Nat} (h : kvLogOkTo σ r) (n : Nat) (hn : n ≤ r) :
    (σ.at n).kvs = stateAt (σ.log.take (r + 1)) n := by
  obtain ⟨hl, -⟩ := kvLogOkTo_len h
  have hr := h.2.1
  have h1 := kvStateOf_at_kvs σ.log (lt := σ.leases) n (by omega)
  rw [← h.1] at h1
  rw [h1]
  exact (v3rpc.stateAt_prefix (List.take_prefix (r + 1) σ.log) (by rw [List.length_take]; omega)).symm

/-- A prefix-range event of a well-formed state is at one of the revisions asked for. -/
theorem rangeEvents_rev {σ : KVState} {o : OpFull} {c c' : Nat} (h : kvLogOkTo σ c') {ev : EvM}
    (hev : ev ∈ σ.rangeEvents o (c + 1) (c' + 1)) :
    ∃ j, c + 1 ≤ j ∧ j < c' + 1 ∧ ev.kv.modRev = W64 (j : Int) := by
  obtain ⟨hl, -⟩ := kvLogOkTo_len h
  have hr := h.2.1
  have h1 := rangeEvents_kvStateOf σ.log (lt := σ.leases) o (c + 1) (c' + 1) (by omega) (by omega)
  rw [← h.1] at h1
  rw [h1] at hev
  obtain ⟨j, hj1, hj2, -, hj⟩ := logEvents_rev _ _ _ ev (List.mem_filter.1 hev).1
  exact ⟨j, hj1, hj2, hj⟩

/-- **A prefix watch's events of a state, applied to the copy** at the cursor `c`, give the copy at the
revision `c'` (`Watch`'s element, `watchStateRespOk`: the events of `[c + 1, c' + 1)`). -/
theorem mirOk_rangeEvents {σ : KVState} {o : OpFull} {p : GoString} (hp : p ≠ []) (hk : o.key = p)
    (he : o.base.rangeEnd = prefixRangeEnd p)
    (hnf : o.base.filterPut = false ∧ o.base.filterDelete = false) {c c' : Nat} (hcc : c ≤ c')
    (h : kvLogOkTo σ c') {M : GMap GoString mirrorKV} (hM : MirOk M p (σ.at c).kvs) :
    MirOk ((σ.rangeEvents o (c + 1) (c' + 1)).foldl mirApply M) p (σ.at c').kvs := by
  obtain ⟨hl, -⟩ := kvLogOkTo_len h
  have hr := h.2.1
  have hlt : (σ.log.take (c' + 1)).length = c' + 1 := by rw [List.length_take]; omega
  rw [at_kvs_log h c hcc] at hM
  rw [at_kvs_log h c' (Nat.le_refl _),
    rangeEvents_take σ o p hp hk he hnf c' h (c + 1) (c' + 1) (by omega) (Nat.le_refl _)]
  have := mirOk_events hp _ h.2.2.2.1 (by rw [hlt]; exact h.2.2.1) (c + 1) (by omega) M (by simpa using hM)
    (c' - c) (by rw [hlt]; omega)
  rw [show c + 1 + (c' - c) = c' + 1 by omega] at this
  simpa using this

/-- **The copy at the cursor is the copy at the revision before the first event's**: that revision is at least the
cursor, and the prefix has no change between. -/
theorem mirOk_before_first {σ : KVState} {o : OpFull} {p : GoString} (hp : p ≠ []) (hk : o.key = p)
    (he : o.base.rangeEnd = prefixRangeEnd p)
    (hnf : o.base.filterPut = false ∧ o.base.filterDelete = false) {c c' : Nat} (hcc : c ≤ c')
    (h : kvLogOkTo σ c') {M : GMap GoString mirrorKV} (hM : MirOk M p (σ.at c).kvs)
    {ev : EvM} {evs : List EvM} (hev : σ.rangeEvents o (c + 1) (c' + 1) = ev :: evs) :
    ∃ r : Nat, ev.kv.modRev = W64 ((r + 1 : Nat) : Int) ∧ c ≤ r ∧ r < c' ∧ MirOk M p (σ.at r).kvs := by
  obtain ⟨hl, -⟩ := kvLogOkTo_len h
  have hr := h.2.1
  have h63 := h.2.2.1
  have hlt : (σ.log.take (c' + 1)).length = c' + 1 := by rw [List.length_take]; omega
  rw [rangeEvents_take σ o p hp hk he hnf c' h (c + 1) (c' + 1) (by omega) (Nat.le_refl _)] at hev
  generalize hL : σ.log.take (c' + 1) = L at hev hlt
  have hmem : ev ∈ watchEvents L (pfxRange p) (c + 1) (c' + 1) := by rw [hev]; exact List.mem_cons_self
  obtain ⟨j, hj1, hj2, -, hjm⟩ := logEvents_rev L (c + 1) (c' + 1) ev (List.mem_filter.1 hmem).1
  refine ⟨j - 1, by rw [show j - 1 + 1 = j by omega]; exact hjm, by omega, by omega, ?_⟩
  rw [at_kvs_log h c hcc, hL] at hM
  rw [at_kvs_log h (j - 1) (by omega), hL]
  refine mirOk_none hp L (hL ▸ h.2.2.2.1) (by omega) c (j - 1) (by omega) (by omega) M hM ?_
  rw [show j - 1 + 1 = j by omega]
  -- an earlier event would be the first
  cases hw : watchEvents L (pfxRange p) (c + 1) j with
  | nil => rfl
  | cons e es =>
    exfalso
    rw [watchEvents_append L _ hj1 (show j ≤ c' + 1 by omega), hw] at hev
    have hee : e = ev := (List.cons.inj hev).1
    have hme : e ∈ watchEvents L (pfxRange p) (c + 1) j := by rw [hw]; exact List.mem_cons_self
    obtain ⟨i, -, hi2, -, him⟩ := logEvents_rev L (c + 1) j e (List.mem_filter.1 hme).1
    rw [hee, hjm] at him
    have := W64_inj_of_lt (a := j) (b := i) (by omega) (by omega) him
    omega

end etcd_dist_client
end EtcdGrove
end Perennial

end

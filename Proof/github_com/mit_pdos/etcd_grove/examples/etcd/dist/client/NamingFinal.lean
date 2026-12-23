/-
What the naming workload's checks rest on, over the service's KV state at the end (`NmNow`): a past state is that state's
at an earlier revision, its registrations those left by the first updates (`nmCut`), and so are the endpoints the resolver
has at a revision, whenever its watch channel opened.
Lean-first (no Rocq counterpart); #102 item 7.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NamingDefs
public import Proof.go_etcd_io.etcd.client.v3.naming.resolver.ResDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.server.v3.etcdserver naming
open etcd_dist go_etcd_io.etcd.client.v3.naming

section pure
variable [GooseExts]

/-! ## The values of the service's keys -/

theorem putNv_value (r : w64) (k v : GoString) (l : w64) (b : List EtcdKv) : (txn.putNv r k v l b).value = v := by
  unfold txn.putNv; split <;> rfl

/-- The registrations of a store. -/
def nmKvOk (s : List EtcdKv) : Prop := ∀ v ∈ s, nmDir <+: v.key → epDec v.value

theorem nmKvOk.applyChange {s : List EtcdKv} (hs : nmKvOk s) (r : w64) (c : mvcc.Change)
    (hc : nmDir <+: c.key → nmChOk c) : nmKvOk (mvcc.applyChange r s c) := by
  cases c with
  | del k => intro v hv; exact hs v (List.mem_filter.1 hv).1
  | put k v l =>
    intro x hx hk
    rcases EtcdGrove.btInsert_mem (less := etcdKvLess) hx with rfl | hx
    · have h1 : (txn.putNv r k v l s).value = v := putNv_value r k v l s
      have h2 : (txn.putNv r k v l s).key = k := txn.putNv_key r k v l s
      show epDec (txn.putNv r k v l s).value
      rw [h1]
      exact hc (h2 ▸ hk) k v l rfl
    · exact hs x hx hk

theorem nmKvOk.applyChanges (r : w64) : ∀ (cs : List mvcc.Change) {s : List EtcdKv}, nmKvOk s →
    (∀ c ∈ cs, nmDir <+: c.key → nmChOk c) → nmKvOk (mvcc.applyChanges r s cs)
  | [], _, h, _ => h
  | c :: cs, _, h, hc => nmKvOk.applyChanges r cs (h.applyChange r c (hc c List.mem_cons_self))
      fun c' h' => hc c' (List.mem_cons_of_mem _ h')

theorem nmKvOk.runFrom : ∀ (l : List (List mvcc.Change)) (r0 : Nat) {s : List EtcdKv}, nmKvOk s →
    PfxChOk nmDir nmChOk l → nmKvOk (runFrom r0 s l)
  | [], _, _, h, _ => h
  | cs :: l, r0, _, h, hc => nmKvOk.runFrom l (r0 + 1) (h.applyChanges _ cs (hc cs List.mem_cons_self))
      fun cs' h' => hc cs' (List.mem_cons_of_mem _ h')

theorem evsOfRevM_nmOk (r : Nat) : ∀ (cs : List mvcc.Change) (b : List EtcdKv), b.Pairwise etcdKvLess →
    (∀ c ∈ cs, nmDir <+: c.key → nmChOk c) → ∀ ev ∈ mvcc.evsOfRevM r b cs, nmDir <+: ev.kv.key → ev.del = false →
      epDec ev.kv.value
  | [], b, _, _, ev, hev, _, _ => by simp [mvcc.evsOfRevM] at hev
  | c :: cs, b, hb, hc, ev, hev, hk, hd => by
    rw [v3rpc.evsOfRevM_cons r b hb c cs] at hev
    rcases List.mem_cons.1 hev with rfl | hev
    · cases c with
      | del k =>
        have h0 : (v3rpc.chKv (W64 (r : Int)) b (.del k)).createRev = W64 0 := rfl
        unfold mvcc.evOfKv at hd
        rw [if_pos h0] at hd
        simp at hd
      | put k v l =>
        have he : (mvcc.evOfKv r (v3rpc.chKv (W64 (r : Int)) b (.put k v l))).kv = txn.putNv (W64 (r : Int)) k v l b := by
          unfold mvcc.evOfKv at hd ⊢
          split
          · rename_i h; rw [if_pos h] at hd; simp at hd
          · rfl
        rw [he] at hk ⊢
        rw [putNv_value]
        rw [txn.putNv_key] at hk
        exact hc _ List.mem_cons_self hk k v l rfl
    · exact evsOfRevM_nmOk r cs _ (mvcc.applyChange_sorted hb _ c) (fun c' h' => hc c' (List.mem_cons_of_mem _ h'))
        ev hev hk hd

/-- **A state whose changes keep the service's discipline** has registrations only, now and before. -/
theorem epPast_of (σ : KVState) (hc : σ.compacted = 0) (hb : σ.base.kvs = []) (hok : PfxChOk nmDir nmChOk σ.changes) :
    epPast go!"nm/svc" σ := by
  constructor
  · intro v hv
    obtain ⟨hv, hk⟩ := List.mem_filter.1 hv
    rw [KVState.kvs_eq] at hv
    refine nmKvOk.runFrom σ.changes _ ?_ hok v hv (by simpa using hk)
    rw [hb]; intro v hv; simp at hv
  · intro ev hev hd
    obtain ⟨hev, hk⟩ := List.mem_filter.1 hev
    obtain ⟨evs, hevs, hev⟩ := List.mem_flatten.1 hev
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hevs
    unfold KVState.revEvents at hev
    refine evsOfRevM_nmOk r _ _ (KVStore.kvs_sorted _) ?_ ev hev (by simpa using hk) hd
    unfold KVState.changesAt
    intro c hcm
    split at hcm
    · simp at hcm
    · cases h : σ.changes[r - σ.compacted - 1]? with
      | none => rw [h] at hcm; simp at hcm
      | some cs => rw [h] at hcm; exact hok cs (List.mem_of_getElem? h) c hcm

/-! ## The first updates -/

/-- The number of the service's updates up to the revision `c`. -/
def nmCut (σ : KVState) (c : Nat) : Nat := (chsFrom nmDir 0 (σ.changes.take c)).length

theorem nmCut_mono (σ : KVState) {c c' : Nat} (h : c ≤ c') : nmCut σ c ≤ nmCut σ c' := by
  unfold nmCut
  obtain ⟨t, ht⟩ : σ.changes.take c <+: σ.changes.take c' := List.take_prefix_take_left h
  rw [← ht, chsFrom_append, List.length_append]
  omega

/-- The updates of a list of revisions. -/
def nmChUps (l : List (List mvcc.Change)) : List EpUp := (l.map fun cs => (pfxOf nmDir cs).map chUp).flatten

theorem nmChUps_append (l m : List (List mvcc.Change)) : nmChUps (l ++ m) = nmChUps l ++ nmChUps m := by
  simp [nmChUps]

variable {ops : List (NmId × Bool)} {σ : KVState} {is : List NmId}

theorem NmNow.cut (h : NmNow ops σ is) (c : Nat) :
    nmChUps (σ.changes.take c) = ((is.take (nmCut σ c)).map NmId.ups).flatten := by
  have hp : chsFrom nmDir 0 (σ.changes.take c) <+: chsFrom nmDir 0 σ.changes := by
    conv => rhs; rw [← List.take_append_drop c σ.changes, chsFrom_append]
    exact List.prefix_append _ _
  have h1 := List.prefix_iff_eq_take.1 hp
  have hu : (chsFrom nmDir 0 σ.changes).map (fun e => e.2.map chUp) = is.map NmId.ups := by
    rw [← h.ups]; unfold nmUps pfxChs; rw [h.comp]
  unfold nmChUps
  rw [← nmUps_flatten nmDir 0, h1, List.map_take, hu, List.map_take]
  rfl

/-- A past state's changes are the first ones. -/
theorem NmNow.past (h : NmNow ops σ is) {σ' : KVState} (hx : KVExt σ' σ) :
    σ'.compacted = 0 ∧ σ'.base.kvs = [] ∧ σ'.rev = σ'.changes.length ∧ σ'.changes = σ.changes.take σ'.rev ∧
      σ'.rev ≤ σ.rev := by
  have h1 : σ'.compacted = 0 := by rw [← hx.1]; exact h.comp
  have h2 : σ'.rev = σ'.changes.length := by unfold KVState.rev; omega
  exact ⟨h1, by rw [← hx.2.1]; exact h.base, h2, by rw [h2]; exact List.prefix_iff_eq_take.1 hx.2.2, hx.rev_le⟩

theorem runFrom_app (r0 : Nat) (s : List EtcdKv) :
    ∀ (l m : List (List mvcc.Change)), runFrom r0 s (l ++ m) = runFrom (r0 + l.length) (runFrom r0 s l) m := by
  intro l
  induction l generalizing r0 s with
  | nil => intro m; rfl
  | cons cs l ih =>
    intro m
    simp only [List.cons_append, runFrom, ih, List.length_cons]
    rw [show r0 + 1 + l.length = r0 + (l.length + 1) by omega]

/-- The store at the revision `c`. -/
def nmKvsAt (σ : KVState) (c : Nat) : List EtcdKv := runFrom 0 [] (σ.changes.take c)

theorem nmKvsAt_sorted (σ : KVState) (c : Nat) : (nmKvsAt σ c).Pairwise etcdKvLess := by
  unfold nmKvsAt
  generalize σ.changes.take c = l
  have : ∀ (l : List (List mvcc.Change)) (r0 : Nat) (s : List EtcdKv), s.Pairwise etcdKvLess →
      (runFrom r0 s l).Pairwise etcdKvLess := by
    intro l
    induction l with
    | nil => intro r0 s h; exact h
    | cons cs l ih => intro r0 s h; exact ih _ _ (mvcc.applyChanges_sorted _ cs h)
  exact this l 0 [] List.Pairwise.nil

theorem NmNow.kvs_past (h : NmNow ops σ is) {σ' : KVState} (hx : KVExt σ' σ) : σ'.kvs = nmKvsAt σ σ'.rev := by
  obtain ⟨h1, h2, -, h4, -⟩ := h.past hx
  rw [KVState.kvs_eq, h1, h2]
  unfold nmKvsAt
  rw [← h4]

/-- **The registrations at the revision `c`** are those the first updates leave. -/
theorem NmNow.kvs_at (h : NmNow ops σ is) (c : Nat) (k : GoString) (hk : nmDir <+: k) :
    (mvcc.findKey k (nmKvsAt σ c)).map epUpKv = upMap ((is.take (nmCut σ c)).map NmId.ups).flatten !! k := by
  rw [← h.cut c]
  exact (runFrom_up nmDir k hk (σ.changes.take c) 0 List.Pairwise.nil ∅ (by simp [mvcc.findKey])).symm

/-- `upMap` of a store's key-values. -/
theorem upMap_epKvs (s : List EtcdKv) (hs : s.Pairwise etcdKvLess) (k : GoString) (hk : nmDir <+: k) :
    upMap ((epKvs go!"nm/svc" s).map epUpKv) !! k = (mvcc.findKey k s).map epUpKv := by
  have key : ∀ (l : List EtcdKv), l.Pairwise etcdKvLess → ∀ m : GMap GoString EpUp,
      (l.map epUpKv).foldl upApply m !! k = ((mvcc.findKey k l).map epUpKv).or (m !! k) := by
    intro l
    induction l with
    | nil => intro _ m; simp [mvcc.findKey]
    | cons v l ih =>
      intro hl m
      rw [List.pairwise_cons] at hl
      rw [List.map_cons, List.foldl_cons, ih hl.2, EtcdGrove.findKey_cons]
      simp only [upApply, epUpKv, Bool.false_eq_true, ↓reduceIte]
      by_cases hv : v.key = k
      · subst hv
        have hn : mvcc.findKey v.key l = none := by
          cases hf : mvcc.findKey v.key l with
          | none => rfl
          | some w =>
            obtain ⟨hw, hwk⟩ := (mvcc.findKey_iff_sorted hl.2 _ _).1 hf
            exact absurd (hl.1 w hw) (by unfold etcdKvLess; rw [hwk]; exact go.goStringLt_irrefl _)
        rw [GMap.lookup_insert_eq, hn]; simp [epUpKv]
      · rw [GMap.lookup_insert_ne _ _ hv, if_neg hv]
  have hf : mvcc.findKey k (epKvs go!"nm/svc" s) = mvcc.findKey k s :=
    txn.findKey_filter_of (fun x => decide (nmDir <+: x)) k (by simpa using hk) s
  unfold upMap
  rw [key (epKvs go!"nm/svc" s) (hs.filter _), hf]
  simp

/-- The updates of a list of registrations and events are of the service's keys. -/
theorem upMap_none (us : List EpUp) (k : GoString) (h : ∀ u ∈ us, u.key ≠ k) : upMap us !! k = none := by
  have : ∀ (us : List EpUp) (m : GMap GoString EpUp), (∀ u ∈ us, u.key ≠ k) → us.foldl upApply m !! k = m !! k := by
    intro us
    induction us with
    | nil => intro m _; rfl
    | cons u us ih =>
      intro m h
      rw [List.foldl_cons, ih _ fun u' h' => h u' (List.mem_cons_of_mem _ h')]
      have hu := h u List.mem_cons_self
      unfold upApply
      split
      · exact GMap.lookup_delete_ne _ hu
      · exact GMap.lookup_insert_ne _ _ hu
  unfold upMap
  rw [this us ∅ h]; simp

/-- What the resolver has received up to `c`, its channel opened at `σ₀`. -/
def nmGot (σ₀ σ' : KVState) (c : Nat) (ups : List EpUp) : Prop :=
  σ₀.rev ≤ c ∧ c ≤ σ'.rev ∧ ups = (epKvs go!"nm/svc" σ₀.kvs).map epUpKv ++
    (epEvs go!"nm/svc" σ' (σ₀.rev + 1) (c + 1)).map epUpOf

theorem NmNow.evs (h : NmNow ops σ is) {σ₀ σ' : KVState} (h0 : KVExt σ₀ σ) (h' : KVExt σ' σ) {c : Nat}
    {ups : List EpUp} (hg : nmGot σ₀ σ' c ups) :
    (epEvs go!"nm/svc" σ' (σ₀.rev + 1) (c + 1)).map epUpOf = nmChUps ((σ.changes.take c).drop σ₀.rev) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.past h'
  obtain ⟨g1, g2, -⟩ := hg
  have hroom := h.room
  rw [epEvs_ups _ σ' h1 (by rw [h2]; intro v hv; simp at hv) (by omega) _ _ (by omega) (by omega)]
  unfold nmChUps
  rw [Nat.add_sub_cancel, h4, List.drop_take, List.take_take, List.drop_take]
  congr 3
  omega

/-- **What the resolver has at the revision `c`** is what the first updates leave. -/
theorem NmNow.got (h : NmNow ops σ is) {σ₀ σ' : KVState} (h0 : KVExt σ₀ σ) (h' : KVExt σ' σ) {c : Nat}
    {ups : List EpUp} (hg : nmGot σ₀ σ' c ups) (k : GoString) :
    upMap ups !! k = upMap ((is.take (nmCut σ c)).map NmId.ups).flatten !! k := by
  have he := h.evs h0 h' hg
  obtain ⟨g1, g2, g3⟩ := hg
  by_cases hk : nmDir <+: k
  · rw [g3, he, upMap_append, h.kvs_past h0, ← h.cut c]
    have h1 := upMap_epKvs (nmKvsAt σ σ₀.rev) (nmKvsAt_sorted σ _) k hk
    have h2 := runFrom_up nmDir k hk ((σ.changes.take c).drop σ₀.rev) (0 + (σ.changes.take σ₀.rev).length)
      (nmKvsAt_sorted σ σ₀.rev) _ h1
    have h3 := runFrom_up nmDir k hk (σ.changes.take c) 0 List.Pairwise.nil ∅ (by simp [mvcc.findKey])
    unfold nmChUps
    rw [h2]
    refine Eq.trans ?_ h3.symm
    unfold nmKvsAt
    rw [← runFrom_app]
    congr 2
    have : (σ.changes.take c).take σ₀.rev = σ.changes.take σ₀.rev := by
      rw [List.take_take, Nat.min_eq_left g1]
    rw [← this, List.take_append_drop]
  · rw [upMap_none, upMap_none]
    · intro u hu e
      rw [← h.cut c] at hu
      obtain ⟨l, hl, hu⟩ := List.mem_flatten.1 hu
      obtain ⟨cs, -, rfl⟩ := List.mem_map.1 hl
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu
      exact hk (by rw [← e, chUp_key]; simpa using (List.mem_filter.1 hx).2)
    · intro u hu e
      rw [g3, he] at hu
      rcases List.mem_append.1 hu with hu | hu
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
        have h2 : nmDir <+: v.key := by simpa using (List.mem_filter.1 hv).2
        exact hk (e ▸ h2)
      · obtain ⟨l, hl, hu⟩ := List.mem_flatten.1 hu
        obtain ⟨cs, -, rfl⟩ := List.mem_map.1 hl
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu
        exact hk (by rw [← e, chUp_key]; simpa using (List.mem_filter.1 hx).2)

/-- **A channel opened before any update** reports the first updates themselves. -/
theorem NmNow.got_start (h : NmNow ops σ is) {σ₀ σ' : KVState} (h0 : KVExt σ₀ σ) (h' : KVExt σ' σ) (hz : nmUps nmDir σ₀ = [])
    {c : Nat} {ups : List EpUp} (hg : nmGot σ₀ σ' c ups) :
    ups = ((is.take (nmCut σ c)).map NmId.ups).flatten := by
  have he := h.evs h0 h' hg
  obtain ⟨g1, g2, g3⟩ := hg
  obtain ⟨p1, p2, p3, p4, -⟩ := h.past h0
  have hz' : nmChUps (σ.changes.take σ₀.rev) = [] := by
    rw [← p4]
    have := congrArg List.flatten hz
    unfold nmUps pfxChs at this
    rw [nmUps_flatten] at this
    exact this
  have hk : epKvs go!"nm/svc" σ₀.kvs = [] := by
    apply List.filter_eq_nil_iff.2
    intro v hv hd
    have h1 := upMap_kvs nmDir σ₀ p2 v.key (by simpa using hd)
    rw [hz, (mvcc.findKey_iff_sorted (s := σ₀.kvs) (KVStore.kvs_sorted _) v.key v).2 ⟨hv, rfl⟩] at h1
    simp [upMap] at h1
  rw [g3, he, hk, ← h.cut c]
  conv => rhs; rw [← List.take_append_drop σ₀.rev (σ.changes.take c), nmChUps_append, List.take_take, Nat.min_eq_left g1, hz']
  rfl

/-! ## The checks -/

/-- The history's `m`-th state, for the first `m` updates of the run. -/
theorem NmNow.live (h : NmNow ops σ is) (m : Nat) : ((nmLive (is.take m)).map NmAd.str).Nodup :=
  nmStr_nodup (nmLive_nodup _ (h.run.seq.take m))

/-- **The addresses the resolver reports** are a state of the service's. -/
theorem NmNow.addrs (h : NmNow ops σ is) {σ₀ σ' : KVState} (h0 : KVExt σ₀ σ) (h' : KVExt σ' σ) {c : Nat}
    {ups : List EpUp} (hg : nmGot σ₀ σ' c ups) {addrs : List GoString} (ha : epAddrs ups addrs) :
    nmMatch ((nmLive (is.take (nmCut σ c))).map NmAd.str) addrs := by
  obtain ⟨keys, hnd, hkeys, rfl⟩ := ha
  have hm : ∀ k, k ∈ keys ↔ ∃ x ∈ nmLive (is.take (nmCut σ c)), k = nmKey x := by
    intro k
    rw [hkeys k, h.got h0 h' hg k, Option.isSome_iff_exists]
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨x, hx, -, hk⟩ := (upMap_nmLive _ k u).1 hu
      exact ⟨x, hx, hk⟩
    · rintro ⟨x, hx, hk⟩
      exact ⟨_, (upMap_nmLive _ k (nmAddUp x)).2 ⟨x, hx, rfl, hk⟩⟩
  have hv : ∀ x ∈ nmLive (is.take (nmCut σ c)), ((upMap ups !! nmKey x).map EpUp.addr).getD [] = x.str := by
    intro x hx
    rw [h.got h0 h' hg, (upMap_nmLive _ _ (nmAddUp x)).2 ⟨x, hx, rfl, rfl⟩]
    rfl
  refine nmMatch_of_mem (h.live _) ?_ ?_
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.1 hnd)
    intro a b ha hb hab he
    obtain ⟨x, hx, rfl⟩ := (hm a).1 ha
    obtain ⟨y, hy, rfl⟩ := (hm b).1 hb
    rw [hv x hx, hv y hy] at he
    exact hab (by rw [NmAd.str_inj he])
  · intro a
    constructor
    · intro ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      exact List.mem_map.2 ⟨nmKey x, (hm _).2 ⟨x, hx, rfl⟩, hv x hx⟩
    · intro ha
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
      obtain ⟨x, hx, rfl⟩ := (hm k).1 hk
      show ((upMap ups !! nmKey x).map EpUp.addr).getD [] ∈ _
      rw [hv x hx]
      exact List.mem_map_of_mem hx

theorem epMap_lookup (s : List EtcdKv) (hs : s.Pairwise etcdKvLess) (k : GoString) :
    epMap s !! k = (mvcc.findKey k s).map fun v => epOf v.value := by
  have key : ∀ (l : List EtcdKv), l.Pairwise etcdKvLess → ∀ m : GMap GoString endpoints.Endpoint,
      l.foldl (fun m v => <[v.key := epOf v.value]> m) m !! k = ((mvcc.findKey k l).map fun v => epOf v.value).or (m !! k) := by
    intro l
    induction l with
    | nil => intro _ m; simp [mvcc.findKey]
    | cons v l ih =>
      intro hl m
      rw [List.pairwise_cons] at hl
      rw [List.foldl_cons, ih hl.2, EtcdGrove.findKey_cons]
      by_cases hv : v.key = k
      · subst hv
        have hn : mvcc.findKey v.key l = none := by
          cases hf : mvcc.findKey v.key l with
          | none => rfl
          | some w =>
            obtain ⟨hw, hwk⟩ := (mvcc.findKey_iff_sorted hl.2 _ _).1 hf
            exact absurd (hl.1 w hw) (by unfold etcdKvLess; rw [hwk]; exact go.goStringLt_irrefl _)
        rw [GMap.lookup_insert_eq, hn]; simp
      · rw [GMap.lookup_insert_ne _ _ hv, if_neg hv]
  unfold epMap
  rw [key _ hs]; simp

/-- **What a `List` returned** is the endpoints of a state of the service's, by key. -/
theorem NmNow.list (h : NmNow ops σ is) {σ' : KVState} (h' : KVExt σ' σ) (k : GoString) (ep : endpoints.Endpoint) :
    epMap (epKvs go!"nm/svc" σ'.kvs) !! k = some ep ↔
      ∃ x ∈ nmLive (is.take (nmCut σ σ'.rev)), k = nmKey x ∧ ep = { Addr' := x.str, Metadata' := GoInterface.nil } := by
  have hs := nmKvsAt_sorted σ σ'.rev
  rw [h.kvs_past h', epMap_lookup (epKvs go!"nm/svc" (nmKvsAt σ σ'.rev)) (hs.filter _)]
  by_cases hk : nmDir <+: k
  · have hf : mvcc.findKey k (epKvs go!"nm/svc" (nmKvsAt σ σ'.rev)) = mvcc.findKey k (nmKvsAt σ σ'.rev) :=
      txn.findKey_filter_of (fun x => decide (nmDir <+: x)) k (by simpa using hk) _
    rw [hf]
    have hu := h.kvs_at σ'.rev k hk
    cases hv : mvcc.findKey k (nmKvsAt σ σ'.rev) with
    | none =>
      rw [hv] at hu
      simp only [Option.map_none, reduceCtorEq, false_iff, not_exists, not_and]
      intro x hx hkx
      have := (upMap_nmLive (is.take (nmCut σ σ'.rev)) k (nmAddUp x)).2 ⟨x, hx, rfl, hkx⟩
      rw [← hu] at this
      simp at this
    | some v =>
      rw [hv] at hu
      obtain ⟨x, hx, hux, hkx⟩ := (upMap_nmLive (is.take (nmCut σ σ'.rev)) k (epUpKv v)).1 hu.symm
      have hvx : addrOf v.value = x.str := by
        have := congrArg EpUp.addr hux
        exact this
      simp only [Option.map_some, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨x, hx, hkx, by unfold epOf; rw [hvx]⟩
      · rintro ⟨y, -, hky, rfl⟩
        have : x = y := nmKey_inj (hkx.symm.trans hky)
        subst this
        unfold epOf; rw [hvx]
  · have hn : mvcc.findKey k (epKvs go!"nm/svc" (nmKvsAt σ σ'.rev)) = none := by
      cases hf : mvcc.findKey k (epKvs go!"nm/svc" (nmKvsAt σ σ'.rev)) with
      | none => rfl
      | some w =>
        obtain ⟨hw, hwk⟩ := (mvcc.findKey_iff_sorted (hs.filter _) _ _).1 hf
        exact absurd (hwk ▸ (by simpa using (List.mem_filter.1 hw).2)) hk
    rw [hn]
    simp only [Option.map_none, reduceCtorEq, false_iff, not_exists, not_and]
    intro x _ hkx
    exact absurd (hkx ▸ nmKey_dir x) hk

/-- The addresses of a `List`'s endpoints, collected over its keys. -/
theorem NmNow.list_match (h : NmNow ops σ is) {σ' : KVState} (h' : KVExt σ' σ) {keys : List GoString} (hnd : keys.Nodup)
    (hk : ∀ k, k ∈ keys ↔ (epMap (epKvs go!"nm/svc" σ'.kvs) !! k).isSome) {addrs : List GoString}
    (ha : addrs = keys.map fun k => ((epMap (epKvs go!"nm/svc" σ'.kvs) !! k).map (·.Addr')).getD []) :
    nmMatch ((nmLive (is.take (nmCut σ σ'.rev))).map NmAd.str) addrs := by
  subst ha
  have hm : ∀ k, k ∈ keys ↔ ∃ x ∈ nmLive (is.take (nmCut σ σ'.rev)), k = nmKey x := by
    intro k
    rw [hk k, Option.isSome_iff_exists]
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨x, hx, hk, -⟩ := (h.list h' k u).1 hu
      exact ⟨x, hx, hk⟩
    · rintro ⟨x, hx, hk⟩
      exact ⟨_, (h.list h' k _).2 ⟨x, hx, hk, rfl⟩⟩
  have hv : ∀ x ∈ nmLive (is.take (nmCut σ σ'.rev)),
      ((epMap (epKvs go!"nm/svc" σ'.kvs) !! nmKey x).map (·.Addr')).getD [] = x.str := by
    intro x hx
    rw [(h.list h' (nmKey x) _).2 ⟨x, hx, rfl, rfl⟩]
    rfl
  refine nmMatch_of_mem (h.live _) ?_ ?_
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.1 hnd)
    intro a b ha hb hab he
    obtain ⟨x, hx, rfl⟩ := (hm a).1 ha
    obtain ⟨y, hy, rfl⟩ := (hm b).1 hb
    rw [hv x hx, hv y hy] at he
    exact hab (by rw [NmAd.str_inj he])
  · intro a
    constructor
    · intro ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      exact List.mem_map.2 ⟨nmKey x, (hm _).2 ⟨x, hx, rfl⟩, hv x hx⟩
    · intro ha
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
      obtain ⟨x, hx, rfl⟩ := (hm k).1 hk
      show ((epMap (epKvs go!"nm/svc" σ'.kvs) !! nmKey x).map (·.Addr')).getD [] ∈ _
      rw [hv x hx]
      exact List.mem_map_of_mem hx

/-- The history up to `last`, and its states. -/
theorem NmNow.hist (h : NmNow ops σ is) {q m : Nat} (hq : is[q]? = some .last) (hm : m ≤ q) :
    (nmHist (is.take (q + 1)) (is.take (q + 1)).length)[m]? = some ((nmLive (is.take m)).map NmAd.str) := by
  have hlt := (List.getElem?_eq_some_iff.1 hq).1
  rw [nmHist_getElem _ _ _ (by simp only [List.length_take]; omega), List.take_take, Nat.min_eq_left (by omega)]

/-- A state without `last` is one of the first `q`. -/
theorem NmNow.before (h : NmNow ops σ is) {q m : Nat} (hq : is[q]? = some .last) (hl : NmId.last ∉ is.take m) : m ≤ q := by
  by_cases hm : m ≤ q
  · exact hm
  · exfalso; apply hl
    rw [List.mem_iff_getElem?]
    exact ⟨q, by rw [List.getElem?_take_of_lt (by omega), hq]⟩

/-- `last` has taken effect in a state exactly when its address is live. -/
theorem NmNow.last_live (h : NmNow ops σ is) (m : Nat) :
    go!"last" ∈ (nmLive (is.take m)).map NmAd.str ↔ NmId.last ∈ is.take m := by
  constructor
  · intro hm
    obtain ⟨x, hx, he⟩ := List.mem_map.1 hm
    have : x = .last := NmAd.str_inj he
    subst this
    exact ((mem_nmLive _ (h.run.seq.take m) _).1 hx).1
  · intro hm
    exact List.mem_map.2 ⟨.last, (mem_nmLive _ (h.run.seq.take m) _).2 ⟨hm, fun d hd => by simp [NmAd.deleter] at hd⟩, rfl⟩

theorem mem_last_ups {d : NmId} (h : nmAddUp .last ∈ d.ups) : d = .last := by
  have hk : (nmAddUp .last).del = false := rfl
  simp only [NmId.ups, List.mem_append, List.mem_map] at h
  rcases h with ⟨x, -, hx⟩ | ⟨x, hx, he⟩
  · rw [← hx] at hk; simp [nmDelUp] at hk
  · have : x = .last := nmKey_inj (congrArg EpUp.key he)
    subst this
    exact mem_adds.1 hx

/-- **What the workload collected from its watch channel**, up to the registration of `last`, is the first updates,
each whole. -/
theorem NmNow.collected (h : NmNow ops σ is) {g : List EpUp} {u : EpUp} {m : Nat}
    (hp : g ++ [u] <+: ((is.take m).map NmId.ups).flatten) (hu : u.key = nmKey .last) :
    ∃ q, is[q]? = some .last ∧ g ++ [u] = ((is.take (q + 1)).map NmId.ups).flatten := by
  have hmem : u ∈ ((is.take m).map NmId.ups).flatten := hp.subset (by simp)
  have hul : u = nmAddUp .last := by
    obtain ⟨l, hl, hm⟩ := List.mem_flatten.1 hmem
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 hl
    simp only [NmId.ups, List.mem_append, List.mem_map] at hm
    rcases hm with ⟨x, hx, rfl⟩ | ⟨x, -, rfl⟩
    · have : x = .last := nmKey_inj hu
      subst this
      have := mem_dels.1 hx
      simp [NmAd.deleter] at this
    · have : x = .last := nmKey_inj hu
      rw [this]
  subst hul
  refine nmLast_prefix h.run.seq.nodup (hp.trans ?_)
  conv => rhs; rw [← List.take_append_drop m is, List.map_append, List.flatten_append]
  exact List.prefix_append _ _

theorem NmNow.ups_past (h : NmNow ops σ is) {σ' : KVState} (h' : KVExt σ' σ) :
    (nmUps nmDir σ').flatten = ((is.take (nmCut σ σ'.rev)).map NmId.ups).flatten := by
  rw [← h.cut, ← (h.past h').2.2.2.1]
  unfold nmUps pfxChs
  rw [nmUps_flatten]; rfl

/-- A past state read before `last` was sent does not have it. -/
theorem NmNow.noLast (h : NmNow ops σ is) {σ' : KVState} (h' : KVExt σ' σ) (hl : NmId.last ∉ ops.map Prod.fst) :
    nmAddUp .last ∉ (nmUps nmDir σ').flatten := by
  rw [h.ups_past h']
  intro hm
  obtain ⟨l, hl', hm⟩ := List.mem_flatten.1 hm
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hl'
  rw [mem_last_ups hm] at hd
  exact hl (h.run.sent _ (List.mem_of_mem_take hd))

theorem NmNow.last_out (h : NmNow ops σ is) {σ' : KVState} (h' : KVExt σ' σ)
    (hl : nmAddUp .last ∉ (nmUps nmDir σ').flatten) : NmId.last ∉ is.take (nmCut σ σ'.rev) := by
  rw [h.ups_past h'] at hl
  intro hm
  exact hl (List.mem_flatten.2 ⟨_, List.mem_map_of_mem hm, by simp [NmId.ups, NmId.dels, NmId.adds]⟩)

/-- With no update sent, the service has none. -/
theorem NmNow.start (h : NmNow [] σ is) {σ' : KVState} (h' : KVExt σ' σ) : nmUps nmDir σ' = [] := by
  have hi : is = [] := by
    cases is with
    | nil => rfl
    | cons d l => have := h.run.sent d List.mem_cons_self; simp at this
  have hu := h.ups
  rw [hi] at hu
  have hp : nmUps nmDir σ' <+: nmUps nmDir σ := by
    obtain ⟨t, ht⟩ := h'.2.2
    unfold nmUps pfxChs
    rw [← ht, chsFrom_append, List.map_append, h'.1]
    exact List.prefix_append _ _
  rw [hu] at hp
  exact List.prefix_nil.1 hp

end pure

end etcd_dist_client
end EtcdGrove
end Perennial

end

/-
**A KV workload's revisions are small** (#81, the Watch reply bound's step W3, 2026-12-06; plan
`grpc/s14w/WATCH-PLAN.md` §3 (a)-(c)). Pure. Lean-first (no Rocq counterpart).

Every revision of the KV model of a committed log within the workload `w` (`kvWlOk`) has at most
`max 1 w.writesMax` changes (`kvModel_revsLe`), given the start log's revisions do and its puts carry no lease
(at a server's boot `log0 = [[], []]`: `kvModel_revsLe_boot`). A revision is one request's or one revocation's:
- a put makes one change (and `1 ≤ max 1 w.writesMax`: the plain put's `KVOp.inW` has no `1 ≤ writesMax`);
- a delete's changes are its range's keys in the state, at most one for a one-key delete (the state's keys being
  distinct) and at most `w.keys.length` otherwise (`rangeIn_writes_le`), which `KVOp.inW` bounds by `writesMax`;
- a transaction's changes are its taken branch's run, at most `TxnOps.writes` (`srvOps_writes`);
- a lease revocation deletes the state's keys attached to the lease, at most `w.keys.length`. The lease is live,
  so not `0` (`kvTable_ne0`); a key holds a lease other than `0` only if a put attached it, and every put attaching
  a lease asks `w.keys.length ≤ w.writesMax` (`KVOp.inW`, `TxnOp.inW`). The walk carries that as `LogLeasedW`: the
  bound holds, or no put of the log carries a lease (`mvcc.LogNoLease`), in which case a revocation deletes nothing
  and makes no revision.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.LogRevs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.etcd.server.v3.etcdserver

/-! ## `LogRevsLe` -/

namespace mvcc

theorem LogRevsLe.prefix {n : Nat} {l L : Log} (hp : l <+: L) (h : LogRevsLe n L) : LogRevsLe n l :=
  fun cs hcs => h cs (hp.subset hcs)

theorem LogRevsLe.snoc {n : Nat} {log : Log} {cs : List Change} (h : LogRevsLe n log) (hc : cs.length ≤ n) :
    LogRevsLe n (log ++ [cs]) := by
  intro c hcs
  rcases List.mem_append.1 hcs with hcs | hcs
  · exact h c hcs
  · rw [List.mem_singleton] at hcs; subst hcs; exact hc

theorem LogRevsLe.commit {n : Nat} {log : Log} {pend : List Change} (h : LogRevsLe n log)
    (hp : pend.length ≤ n) : LogRevsLe n (commitLog log pend) := by
  unfold commitLog
  split
  · exact h
  · exact h.snoc hp

end mvcc

/-! ## A revision's count -/

/-- A sorted state within the shape has at most `w.keys.length` key-values (its keys distinct). -/
theorem kvs_length_le_keys (w : KVWl) (s : List EtcdKv) (hs : s.Pairwise etcdKvLess)
    (hin : ∀ v ∈ s, mvcc.KvIn w.keys w.valMax v) : s.length ≤ w.keys.length := by
  have hnd := mvcc.sorted_keys_nodup _ hs
  have hsub : s.map EtcdKv.key ⊆ w.keys := by
    intro k hk
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hk
    exact (hin v hv).1
  have := List.Nodup.length_le_of_subset hnd hsub
  rwa [List.length_map] at this

/-- A sorted state has at most one key-value of a key. -/
theorem filter_key_length_le_one (s : List EtcdKv) (hs : s.Pairwise etcdKvLess) (k : GoString) :
    (s.filter (fun v => decide (v.key = k))).length ≤ 1 := by
  have hnd := mvcc.sorted_keys_nodup _ (hs.filter (fun v => decide (v.key = k)))
  have hsub : (s.filter (fun v => decide (v.key = k))).map EtcdKv.key ⊆ [k] := by
    intro k' hk
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hk
    have := (List.mem_filter.1 hv).2
    simp only [decide_eq_true_eq] at this
    simp [this]
  have := List.Nodup.length_le_of_subset hnd hsub
  rwa [List.length_map] at this

/-- **A delete's range in a sorted state within the shape**: at most one key-value for a one-key delete, at most
`w.keys.length` otherwise (`KVOp.writes`' count). -/
theorem rangeIn_writes_le (w : KVWl) (s : List EtcdKv) (hs : s.Pairwise etcdKvLess)
    (hin : ∀ v ∈ s, mvcc.KvIn w.keys w.valMax v) (o : OpFull) :
    (rangeIn s o).length ≤ (if o.oneKey then 1 else w.keys.length) := by
  split
  · rename_i h
    have he : rangeIn s o = s.filter (fun v => decide (v.key = o.key)) := by
      unfold rangeIn
      congr 1
      funext v
      simp [inRange, h.1]
    rw [he]
    exact filter_key_length_le_one s hs _
  · exact Nat.le_trans (List.length_filter_le _ _) (kvs_length_le_keys w s hs hin)

mutual
/-- **A server's run of operations within the shape makes at most `TxnOps.writes` changes** (at a sorted state
within the shape: `srvOps_in`'s walk). -/
theorem srvOps_writes {w : KVWl} (s0 : List EtcdKv) (r : w64) :
    ∀ (ops : List TxnOp) (s : List EtcdKv), s.Pairwise etcdKvLess →
      (∀ v ∈ s, mvcc.KvIn w.keys w.valMax v) → TxnOps.inW w ops →
      (txn.srvOps s0 r s ops).1.length ≤ TxnOps.writes w ops
  | [], s, _, _, _ => by simp [txn.srvOps_nil, TxnOps.writes]
  | op :: ops, s, hso, hs, hp => by
    rw [txn.srvOps_cons]
    have h1 := srvOp_in s0 r op s hs hp.1
    have hb1 := srvOp_writes s0 r op s hso hs hp.1
    have hb2 := srvOps_writes s0 r ops _ (mvcc.applyChanges_sorted r _ hso)
      (mvcc.applyChanges_in r _ h1 s hs) hp.2
    simp only [List.length_append, TxnOps.writes]
    omega

/-- One operation's count (`srvOps_writes`). -/
theorem srvOp_writes {w : KVWl} (s0 : List EtcdKv) (r : w64) :
    ∀ (op : TxnOp) (s : List EtcdKv), s.Pairwise etcdKvLess →
      (∀ v ∈ s, mvcc.KvIn w.keys w.valMax v) → TxnOp.inW w op →
      (txn.srvOp s0 r s op).1.length ≤ TxnOp.writes w op
  | .get o, s, _, _, _ => by simp [txn.srvOp, TxnOp.writes]
  | .put k v l, s, _, _, _ => by simp [txn.srvOp, TxnOp.writes]
  | .putKeep k v, s, _, _, _ => by simp [txn.srvOp, TxnOp.writes]
  | .putIgnVal k l, s, _, _, _ => by simp [txn.srvOp, TxnOp.writes]
  | .delete o, s, hso, hs, _ => by
    simp only [txn.srvOp, List.length_map, TxnOp.writes]
    exact rangeIn_writes_le w s hso hs o
  | .txn cs ts es, s, hso, hs, hp => by
    rw [txn.srvOp_txn]
    simp only [TxnOp.writes]
    split
    · exact Nat.le_trans (srvOps_writes s0 r ts s hso hs hp.1) (Nat.le_max_left _ _)
    · exact Nat.le_trans (srvOps_writes s0 r es s hso hs hp.2) (Nat.le_max_right _ _)
end

/-! ## Leases -/

/-- **No put of the changes carries a lease** (`mvcc.LogNoLease`'s, for one revision). -/
def ChNoLease (cs : List mvcc.Change) : Prop :=
  ∀ c ∈ cs, ∀ (k v : GoString) (l : w64), c = .put k v l → l = W64 0

theorem chNoLease_append {a b : List mvcc.Change} (ha : ChNoLease a) (hb : ChNoLease b) :
    ChNoLease (a ++ b) := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · exact ha c hc
  · exact hb c hc

theorem chNoLease_dels {α : Type} (xs : List α) (f : α → GoString) :
    ChNoLease (xs.map fun x => .del (f x)) := by
  intro c hc k v l he
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hc
  cases he

/-- A lease read from a state whose key-values carry no lease is `0` (`0` if absent). -/
theorem findKey_lease_zero {s : List EtcdKv} (hs : mvcc.LeaseZero s) (k : GoString) :
    ((mvcc.findKey k s).map EtcdKv.lease).getD (W64 0) = W64 0 := by
  cases h : mvcc.findKey k s with
  | none => rfl
  | some v => simpa using hs v (List.mem_of_find?_eq_some h)

mutual
/-- **Without `w.keys.length ≤ w.writesMax`, a server's run of operations within the shape attaches no lease**
(at a state whose key-values carry none). Named `…W`: `KVModelRestore.lean` declares `srvOps_noLease`, and the two
modules are imported together (W4, 2026-12-06). -/
theorem srvOps_noLeaseW {w : KVWl} (hb : ¬ w.keys.length ≤ w.writesMax) (s0 : List EtcdKv) (r : w64) :
    ∀ (ops : List TxnOp) (s : List EtcdKv), mvcc.LeaseZero s → TxnOps.inW w ops →
      ChNoLease (txn.srvOps s0 r s ops).1
  | [], s, _, _ => by simp [txn.srvOps_nil, ChNoLease]
  | op :: ops, s, hs, hp => by
    rw [txn.srvOps_cons]
    have h1 := srvOp_noLeaseW hb s0 r op s hs hp.1
    exact chNoLease_append h1 (srvOps_noLeaseW hb s0 r ops _ (hs.applyChanges r _ h1) hp.2)

/-- One operation's (`srvOps_noLeaseW`). -/
theorem srvOp_noLeaseW {w : KVWl} (hb : ¬ w.keys.length ≤ w.writesMax) (s0 : List EtcdKv) (r : w64) :
    ∀ (op : TxnOp) (s : List EtcdKv), mvcc.LeaseZero s → TxnOp.inW w op →
      ChNoLease (txn.srvOp s0 r s op).1
  | .get o, s, _, _ => by simp [txn.srvOp, ChNoLease]
  | .put k v l, s, _, hp => by
    simp only [TxnOp.inW] at hp
    simp only [txn.srvOp]
    intro c hc k' v' l' he
    rw [List.mem_singleton] at hc
    subst hc
    cases he
    exact hp.2.2.resolve_right hb
  | .putKeep k v, s, hs, _ => by
    simp only [txn.srvOp]
    intro c hc k' v' l' he
    rw [List.mem_singleton] at hc
    subst hc
    cases he
    exact findKey_lease_zero hs k
  | .putIgnVal k l, s, hs, hp => by
    simp only [TxnOp.inW] at hp
    simp only [txn.srvOp]
    intro c hc k' v' l' he
    rw [List.mem_singleton] at hc
    subst hc
    cases he
    rcases hp.2 with h | h | h
    · subst h; simpa using findKey_lease_zero hs k
    · subst h; rfl
    · exact absurd h hb
  | .delete o, s, _, _ => by
    simp only [txn.srvOp]
    exact chNoLease_dels _ _
  | .txn cs ts es, s, hs, hp => by
    rw [txn.srvOp_txn]
    split
    · exact srvOps_noLeaseW hb s0 r ts s hs hp.1
    · exact srvOps_noLeaseW hb s0 r es s hs hp.2
end

/-- **A log's leased puts within the shape**: `w.keys.length ≤ w.writesMax` (what every put attaching a lease
asks, `KVOp.inW`), or no put of the log carries a lease. -/
def LogLeasedW (w : KVWl) (L : mvcc.Log) : Prop := w.keys.length ≤ w.writesMax ∨ mvcc.LogNoLease L

theorem LogLeasedW.snoc {w : KVWl} {log : mvcc.Log} {cs : List mvcc.Change} (h : LogLeasedW w log)
    (hc : ¬ w.keys.length ≤ w.writesMax → ChNoLease cs) : LogLeasedW w (log ++ [cs]) := by
  by_cases hb : w.keys.length ≤ w.writesMax
  · exact Or.inl hb
  · refine Or.inr fun c hcs => ?_
    rcases List.mem_append.1 hcs with hcs | hcs
    · exact (h.resolve_left hb) c hcs
    · rw [List.mem_singleton] at hcs; subst hcs; exact hc hb

theorem LogLeasedW.commit {w : KVWl} {log : mvcc.Log} {pend : List mvcc.Change} (h : LogLeasedW w log)
    (hc : ¬ w.keys.length ≤ w.writesMax → ChNoLease pend) : LogLeasedW w (mvcc.commitLog log pend) := by
  unfold mvcc.commitLog
  split
  · exact h
  · exact h.snoc hc

/-! ## The walk -/

/-- **A request within the shape appends a revision of at most `max 1 w.writesMax` changes**, and keeps
`LogLeasedW` (`backendLog`; at a table without the id `0`). -/
theorem backendLog_revs (w : KVWl) (lt : LeaseTable) (rq : apply.IRRModel) (log : mvcc.Log)
    (hk : reqInW w rq) (hl : mvcc.LogIn w.keys w.valMax log) (h0 : W64 0 ∉ lt.ids)
    (hr : mvcc.LogRevsLe (max 1 w.writesMax) log) (hle : LogLeasedW w log) :
    mvcc.LogRevsLe (max 1 w.writesMax) (backendLog lt rq log) ∧ LogLeasedW w (backendLog lt rq log) := by
  have hsv := mvcc.stateAfter_in hl
  have hso := mvcc.stateAfter_sorted log
  have hlz : ¬ w.keys.length ≤ w.writesMax → mvcc.LeaseZero (mvcc.stateAfter log) := fun hb =>
    mvcc.stateAfter_leaseZero log (hle.resolve_left hb)
  unfold backendLog
  split
  · rename_i hd
    split
    · rename_i op hop
      have hin : KVOp.inW w (.put op) := hk _ (by simp [reqKVOp, hd, hop])
      split
      · exact ⟨hr, hle⟩
      split
      · exact ⟨hr, hle⟩
      · refine ⟨hr.snoc (by simp only [List.length_singleton]; exact Nat.le_max_left _ _), hle.snoc fun hb => ?_⟩
        intro c hc k v l he
        rw [List.mem_singleton] at hc
        subst hc
        unfold txn.putChangeOf at he
        cases he
        unfold txn.putLeaseOf
        split
        · exact findKey_lease_zero (hlz hb) _
        · exact hin.2.2.resolve_right hb
    · exact ⟨hr, hle⟩
  · rename_i hd
    split
    · rename_i op hop
      have hin : KVOp.inW w (.deleteRange op) := hk _ (by simp [reqKVOp, hd, hop])
      refine ⟨hr.commit ?_, hle.commit fun _ => by unfold txn.delChanges; exact chNoLease_dels _ _⟩
      unfold txn.delChanges
      rw [List.length_map]
      simp only [KVOp.inW, KVOp.writes] at hin
      exact Nat.le_trans (rangeIn_writes_le w _ hso hsv op) (Nat.le_trans hin (Nat.le_max_right _ _))
    · exact ⟨hr, hle⟩
  · rename_i hd
    split
    · rename_i t ht
      have hin : KVOp.inW w (.txn t) := hk _ (by simp [reqKVOp, hd, ht])
      simp only [KVOp.inW, KVOp.writes] at hin
      split
      · refine ⟨hr.commit ?_, hle.commit fun hb => ?_⟩
        · unfold txn.srvRunTxn TxnModel.branch
          split
          · exact Nat.le_trans (srvOps_writes _ _ _ _ hso hsv hin.1)
              (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans hin.2.2 (Nat.le_max_right _ _)))
          · exact Nat.le_trans (srvOps_writes _ _ _ _ hso hsv hin.2.1)
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans hin.2.2 (Nat.le_max_right _ _)))
        · unfold txn.srvRunTxn TxnModel.branch
          split
          · exact srvOps_noLeaseW hb _ _ _ _ (hlz hb) hin.1
          · exact srvOps_noLeaseW hb _ _ _ _ (hlz hb) hin.2.1
      · exact ⟨hr, hle⟩
    · exact ⟨hr, hle⟩
  · split
    · rename_i id _
      split
      · rename_i hmem
        have hid0 : id ≠ W64 0 := fun h => h0 (h ▸ hmem)
        by_cases hb : w.keys.length ≤ w.writesMax
        · refine ⟨hr.commit ?_, Or.inl hb⟩
          unfold revokeChanges
          rw [List.length_map]
          exact Nat.le_trans (List.length_filter_le _ _)
            (Nat.le_trans (kvs_length_le_keys w _ hso hsv) (Nat.le_trans hb (Nat.le_max_right _ _)))
        · have hnil : revokeChanges (mvcc.stateAfter log) id = [] := by
            unfold revokeChanges
            rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
            intro v hv he
            simp only [decide_eq_true_eq] at he
            exact hid0 (he.symm.trans (hlz hb v hv))
          have hc : mvcc.commitLog log [] = log := by simp [mvcc.commitLog]
          rw [hnil, hc]
          exact ⟨hr, hle⟩
      · exact ⟨hr, hle⟩
    · exact ⟨hr, hle⟩
  · exact ⟨hr, hle⟩

theorem chainLog_revs (w : KVWl) (rq : apply.IRRModel) (lt : LeaseTable) (log : mvcc.Log)
    (hk : reqInW w rq) (hl : mvcc.LogIn w.keys w.valMax log) (h0 : W64 0 ∉ lt.ids)
    (hr : mvcc.LogRevsLe (max 1 w.writesMax) log) (hle : LogLeasedW w log) :
    ∀ c : apply.Chain,
      mvcc.LogRevsLe (max 1 w.writesMax) (chainLog c rq lt log) ∧ LogLeasedW w (chainLog c rq lt log)
  | .backend => backendLog_revs w lt rq log hk hl h0 hr hle
  | .corrupt c => by
    simp only [chainLog]; split
    · exact ⟨hr, hle⟩
    · exact chainLog_revs w rq lt log hk hl h0 hr hle c
  | .capped c => by
    simp only [chainLog]; split
    · exact ⟨hr, hle⟩
    · exact chainLog_revs w rq lt log hk hl h0 hr hle c
  | .auth _ c => by simp only [chainLog]; exact chainLog_revs w rq lt log hk hl h0 hr hle c
  | .quota c => by simp only [chainLog]; exact chainLog_revs w rq lt log hk hl h0 hr hle c

/-- **An entry within the shape appends a revision of at most `max 1 w.writesMax` changes** (`kvEntry`). -/
theorem kvEntry_revs [GooseExts] (w : KVWl) (c₀ : w64) (ch : apply.Chain) (lt : LeaseTable) (log : mvcc.Log)
    (m : EntryModel) (hm : entryInW w m) (hl : mvcc.LogIn w.keys w.valMax log) (h0 : W64 0 ∉ lt.ids)
    (hr : mvcc.LogRevsLe (max 1 w.writesMax) log) (hle : LogLeasedW w log) :
    mvcc.LogRevsLe (max 1 w.writesMax) (kvEntry c₀ ch lt log m) ∧ LogLeasedW w (kvEntry c₀ ch lt log m) := by
  unfold kvEntry
  split
  · rename_i ht
    split
    · exact ⟨hr, hle⟩
    · rename_i hd
      split
      · rename_i rq hdec
        have hk := hm ht hd rq hdec
        unfold dispatchLog
        split
        · exact ⟨hr, hle⟩
        · split
          · exact chainLog_revs w rq lt log hk hl h0 hr hle ch
          · exact ⟨hr, hle⟩
      · exact ⟨hr, hle⟩
  · exact ⟨hr, hle⟩

/-- **The mode-`on` model's revisions, from a start whose revisions are small, are small** (`kvRaftOfOn_in`'s
walk, carrying the log within the shape, the table without `0` and `LogLeasedW`). -/
theorem kvRaftOfOn_revs [GooseExts] (w : KVWl) (c₀ : w64) (ch : apply.Chain) :
    ∀ (s₀ : OnState) (A : List EntryModel), (∀ m ∈ A, entryInW w m) →
      mvcc.LogIn w.keys w.valMax s₀.2.1 → W64 0 ∉ s₀.2.2.ids →
      mvcc.LogRevsLe (max 1 w.writesMax) s₀.2.1 → LogLeasedW w s₀.2.1 →
      mvcc.LogRevsLe (max 1 w.writesMax) (kvRaftOfOn c₀ ch s₀ A).2.1 ∧
        LogLeasedW w (kvRaftOfOn c₀ ch s₀ A).2.1
  | s₀, [], _, _, _, hr, hle => ⟨hr, hle⟩
  | s₀, m :: A, hA, hl, h0, hr, hle => by
    have hk : kvRaftOfOn c₀ ch s₀ (m :: A) = kvRaftOfOn c₀ ch (kvEntryOn c₀ ch s₀ m) A := rfl
    rw [hk]
    have hm := hA m (by simp)
    have hstep : mvcc.LogIn w.keys w.valMax (kvEntryOn c₀ ch s₀ m).2.1 ∧
        W64 0 ∉ (kvEntryOn c₀ ch s₀ m).2.2.ids ∧
        mvcc.LogRevsLe (max 1 w.writesMax) (kvEntryOn c₀ ch s₀ m).2.1 ∧
        LogLeasedW w (kvEntryOn c₀ ch s₀ m).2.1 := by
      have hE := kvEntry_revs w c₀ ch s₀.2.2 s₀.2.1 m hm hl h0 hr hle
      have hI := kvEntry_in w c₀ ch s₀.2.2 s₀.2.1 m hm hl
      have hT := kvTable_ne0 c₀ ch s₀.2.2 m h0
      unfold kvEntryOn
      split
      · split
        · split
          · exact ⟨hl, h0, hr, hle⟩
          · split
            · exact ⟨hl, h0, hr, hle⟩
            · split
              · exact ⟨hl, h0, hr, hle⟩
              · exact ⟨hI, hT, hE⟩
        · exact ⟨hl, h0, hr, hle⟩
      · exact ⟨hI, hT, hE⟩
    exact kvRaftOfOn_revs w c₀ ch _ A (fun m' h => hA m' (by simp [h])) hstep.1 hstep.2.1 hstep.2.2.1
      hstep.2.2.2

/-- **Every revision of the KV model of a log within the shape has at most `max 1 w.writesMax` changes**
(the Watch reply bound's step W3, #81), from a start log whose revisions do and whose puts carry no lease. -/
theorem kvModel_revsLe [GooseExts] (γk : KVNames) (L : List EntryModel) (w : KVWl)
    (h : kvWlOk (some w) γk.log0 L) (h0r : mvcc.LogRevsLe (max 1 w.writesMax) γk.log0)
    (h0l : mvcc.LogNoLease γk.log0) : mvcc.LogRevsLe (max 1 w.writesMax) (kvModel γk L) :=
  -- (the claim mask, lease timing S5 stage B) masked entries carry no data, so are within the shape
  (kvRaftOfOn_revs w γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) (claimMask γk.c0 L)
    (claimMaskFrom_forall (h w rfl).2 (fun m _ => entryInW_empty w _ rfl)) (h w rfl).1
    (by simp [LeaseTable.ids]) h0r (Or.inr h0l)).1

/-- **`kvModel_revsLe` at a server's boot log** (`log0 = [[], []]`, `NewServer.spec`'s premise). -/
theorem kvModel_revsLe_boot [GooseExts] (γk : KVNames) (L : List EntryModel) (w : KVWl)
    (h : kvWlOk (some w) γk.log0 L) (h0 : γk.log0 = [[], []]) :
    mvcc.LogRevsLe (max 1 w.writesMax) (kvModel γk L) :=
  kvModel_revsLe γk L w h (by rw [h0]; simp [mvcc.LogRevsLe]) (by rw [h0]; simp [mvcc.LogNoLease])

end EtcdGrove
end Perennial

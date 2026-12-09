/-
Lean-first (no Rocq counterpart).

# The KV steps that keep the lease-timing nodes' tie (#90, P3)

`notes/lease-timing-scw-proof.md`, "Phase 5". The nodes' invariant (`NodeInv.lean`) ties the base to the KV state
(`ltTie σ st`: every register key's value is the base's, with no lease; no lease of the table is `0`; every ownership
key present was created, `ownCr`). What keeps it across a KV step (`kvOpStep`), pure:

- `own_notMem_ltRegKeys`: no ownership key is a register key (first: the lemmas below use it);
- `ltTie_of_regs`: a step that keeps every register key's key-value and `ownCr`, and adds no lease `0`, keeps the tie;
- `ltTie_commit_other`: a commit of changes to keys that are not register keys, after which `ownCr` holds, keeps it;
- `ltTie_commit_put`: a commit of a put of `v` (at most 256 bytes) to `k` with no lease ties the base set at `k`
  (`setB st k v`: the guarded `Put`s of the writer and of the owner);
- `ltTie_revoke`: a revocation (the owner's `Revoke`, or the lessor's expiry, which revokes) keeps it: the register
  keys carry no lease, and the revoked lease is not `0`;
- `ltTie_grant`: a grant keeps it (`leaseGrantOk`: its id is not `0`);
- `srvOps_keys_other`: a run of gets and puts of other keys changes no register key;
- `kvOpStep_txn_put`: a transaction whose chosen branch is one put either changes nothing or commits that put.

Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.NodeInv
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.WinLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.LeaseItems

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open go_etcd_io.etcd.server.v3.etcdserver etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

section pure
variable [GooseExts]

/-- A commit's current key-values: its changes applied at the next revision. -/
theorem findKey_commit (σ : KVState) (cs : List mvcc.Change) (k : GoString) :
    mvcc.findKey k (σ.commit cs).kvs =
      mvcc.findKey k (mvcc.applyChanges (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs cs) := by
  by_cases h : cs = []
  · subst h; rw [KVState.commit_nil]; rfl
  · rw [KVState.commit_kvs σ cs h]

/-- A one-digit decimal: `FormatInt(n, 10)` of `n < 10` is its digit. -/
theorem fmtInt_digit (n : Nat) (hn : n < 10) : fmtInt (W64 (n : Int)) (W64 10) = [W8 (48 + (n : Int))] := by
  unfold fmtInt
  have hz : ¬ sint.Z (W64 (n : Int)) < 0 := by
    have : sint.Z (W64 (n : Int)) = n := by
      rw [sint.Z, BitVec.toInt_eq_toNat_of_lt (by simp; omega)]
      simp; omega
    omega
  rw [if_neg hz, internal.strconv.fmtUint_eq_of _ _ (by decide) [n] (by simp; omega) (by simp) (by simp)
    (by simp [internal.strconv.digitsVal]; omega)]
  simp [internal.strconv.digitChar, hn]

/-- **Every register key ends in a digit** (`lt/k0` .. `lt/k2`). -/
theorem ltRegKeys_last {k : GoString} (h : k ∈ ltRegKeys) : ∃ n : Nat, n < 3 ∧ k.getLast? = some (W8 (48 + (n : Int))) := by
  unfold ltRegKeys ltKeys at h
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 h
  have hn3 : n < 3 := by
    simp at hn
    have : sint.Z (3#64) = 3 := by decide
    omega
  refine ⟨n, hn3, ?_⟩
  rw [fmtInt_digit n (by omega)]
  simp

/-- **No ownership key is a register key** (`own(k)`, `k + "/own"`, ends in `n`). -/
theorem own_notMem_ltRegKeys (k : GoString) : k ++ go!"/own" ∉ ltRegKeys := by
  intro h
  obtain ⟨n, hn, hl⟩ := ltRegKeys_last h
  have hl' : (k ++ go!"/own").getLast? = some (W8 110) := by
    rw [List.getLast?_append]
    rfl
  rw [hl'] at hl
  have := congrArg (fun o => o.map BitVec.toNat) hl
  simp [W8] at this
  omega

/-- **A step that keeps every register key's key-value and adds no lease `0` keeps the tie.** -/
theorem ltTie_of_regs {σ σ' : KVState} {st : Base} (h : ltTie σ st)
    (hk : ∀ k ∈ ltRegKeys, kvAt σ' k = kvAt σ k) (hl : W64 0 ∉ σ'.leases.ids) (ho : ownCr σ') : ltTie σ' st :=
  ⟨hl, fun k hr => by rw [hk k hr]; exact h.2.1 k hr, ho⟩

/-- **A commit of changes to other keys keeps the tie.** -/
theorem ltTie_commit_other {σ : KVState} {st : Base} (h : ltTie σ st) (cs : List mvcc.Change)
    (hcs : ∀ c ∈ cs, c.key ∉ ltRegKeys) (ho : ownCr (σ.commit cs)) : ltTie (σ.commit cs) st := by
  refine ltTie_of_regs h (fun k hk => ?_) (by rw [KVState.commit_leases]; exact h.1) ho
  unfold kvAt
  rw [findKey_commit, txn.findKey_applyChanges_other _ k cs _ σ.kvs_sorted]
  intro hm
  obtain ⟨c, hc, hck⟩ := List.mem_map.1 hm
  exact hcs c hc (hck ▸ hk)

/-- **A commit of a put of `v` to `k` with no lease ties the base set at `k`.** -/
theorem ltTie_commit_put {σ : KVState} {st : Base} (h : ltTie σ st) (k v : GoString) (hv : v.length ≤ 256)
    (hk : k ∈ ltRegKeys) : ltTie (σ.commit [.put k v (W64 0)]) (setB st k v) := by
  have ho : ownCr (σ.commit [.put k v (W64 0)]) := by
    intro k' kv hkv
    have hne : k ≠ k' ++ go!"/own" := fun e => own_notMem_ltRegKeys k' (e ▸ hk)
    unfold kvAt at hkv
    rw [findKey_commit] at hkv
    simp only [mvcc.applyChanges, List.foldl_cons, List.foldl_nil, mvcc.applyChange] at hkv
    rw [mvcc.findKey_putKv_other σ.kvs_sorted _ (k' ++ go!"/own") k v _ hne] at hkv
    exact h.2.2 k' kv hkv
  refine ⟨by rw [KVState.commit_leases]; exact h.1, fun k' hk' => ?_, ho⟩
  unfold kvAt
  rw [findKey_commit]
  simp only [mvcc.applyChanges, List.foldl_cons, List.foldl_nil, mvcc.applyChange]
  by_cases hkk : k' = k
  · subst hkk
    rw [mvcc.findKey_putKv_self_eq σ.kvs_sorted, setB_at]
    refine ⟨?_, ?_, hv⟩
    · split <;> rfl
    · intro kv hkv
      split at hkv <;> (cases hkv; rfl)
  · rw [mvcc.findKey_putKv_other σ.kvs_sorted _ k' k v _ (Ne.symm hkk), setB_ne _ _ hkk]
    exact h.2.1 k' hk'

/-- **A revocation keeps the tie** (see the file header). -/
theorem ltTie_revoke {σ : KVState} {st : Base} (h : ltTie σ st) (id : w64) :
    ltTie (kvOpStep (.leaseRevoke id) σ) st := by
  simp only [kvOpStep]
  split
  · rename_i hid
    have hid0 : id ≠ W64 0 := fun e => h.1 (e ▸ hid)
    refine ltTie_of_regs h (fun k hk => ?_) ?_ ?_
    · show mvcc.findKey k (σ.commit (revokeChanges σ.kvs id)).kvs = mvcc.findKey k σ.kvs
      rw [findKey_commit]
      have hm : revokeChanges σ.kvs id = ((σ.kvs.filter (fun v => v.lease = id)).map EtcdKv.key).map .del := by
        unfold revokeChanges; rw [List.map_map]; rfl
      rw [hm]
      apply mvcc.findKey_applyChanges_dels
      intro hin
      obtain ⟨v, hv, hvk⟩ := List.mem_map.1 hin
      have hv' := List.mem_filter.1 hv
      have hf : mvcc.findKey k σ.kvs = some v := (mvcc.findKey_iff_sorted σ.kvs_sorted k v).2 ⟨hv'.1, hvk⟩
      have h0 := (h.2.1 k hk).2.1 v hf
      have hvl : v.lease = id := by simpa using hv'.2
      exact hid0 (hvl ▸ h0)
    · intro hm
      obtain ⟨p, hp, hp0⟩ := List.mem_map.1 hm
      exact h.1 (List.mem_map.2 ⟨p, (List.mem_filter.1 hp).1, hp0⟩)
    · intro k' kv hkv
      have hkv' : mvcc.findKey (k' ++ go!"/own") (σ.commit (revokeChanges σ.kvs id)).kvs = some kv := hkv
      rw [findKey_commit] at hkv'
      have hm : revokeChanges σ.kvs id = ((σ.kvs.filter (fun v => v.lease = id)).map EtcdKv.key).map .del := by
        unfold revokeChanges; rw [List.map_map]; rfl
      rw [hm] at hkv'
      by_cases hin : k' ++ go!"/own" ∈ (σ.kvs.filter (fun v => v.lease = id)).map EtcdKv.key
      · rw [txn.findKey_applyChanges_dels_mem _ _ _ _ hin] at hkv'; cases hkv'
      · rw [mvcc.findKey_applyChanges_dels _ _ _ _ hin] at hkv'
        exact h.2.2 k' kv hkv'
  · exact h

/-- **A grant keeps the tie.** -/
theorem ltTie_grant {σ : KVState} {st : Base} (h : ltTie σ st) (id ttl : w64) :
    ltTie (kvOpStep (.leaseGrant id ttl) σ) st := by
  simp only [kvOpStep]
  split
  · rename_i hok
    refine ltTie_of_regs h (fun k _ => rfl) ?_ h.2.2
    intro hm
    obtain ⟨p, hp, hp0⟩ := List.mem_map.1 hm
    rcases List.mem_append.1 hp with hp | hp
    · exact h.1 (List.mem_map.2 ⟨p, hp, hp0⟩)
    · rw [List.mem_singleton] at hp
      subst hp
      exact hok.1 hp0
  · exact h

/-- **A run of gets and puts of other keys changes no register key.** -/
theorem srvOps_keys_other (s0 : List EtcdKv) (r : w64) :
    ∀ (ops : List TxnOp) (s : List EtcdKv),
      (∀ op ∈ ops, (∃ o, op = .get o) ∨ (∃ k v l, op = .put k v l ∧ k ∉ ltRegKeys)) →
      ∀ c ∈ (txn.srvOps s0 r s ops).1, c.key ∉ ltRegKeys
  | [], s, _ => by simp [txn.srvOps_nil]
  | op :: ops, s, hops => by
    rw [txn.srvOps_cons]
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · rcases hops op (List.mem_cons_self ..) with ⟨o, rfl⟩ | ⟨k, v, l, rfl, hk⟩
      · simp [txn.srvOp] at hc
      · simp only [txn.srvOp, List.mem_singleton] at hc
        subst hc
        exact hk
    · exact srvOps_keys_other s0 r ops _ (fun op' h' => hops op' (List.mem_cons_of_mem _ h')) c hc

/-- **A transaction whose chosen branch is one put** changes nothing or commits that put. -/
theorem kvOpStep_txn_put (σ : KVState) (t : TxnModel) (k v : GoString) (l : w64)
    (hb : t.branch (txn.txnOk σ.kvs t) = [.put k v l]) :
    kvOpStep (.txn t) σ = σ ∨ kvOpStep (.txn t) σ = σ.commit [.put k v l] := by
  simp only [kvOpStep]
  split
  · right
    congr 1
    simp only [txn.srvRunTxn]
    rw [hb, txn.srvOps_cons, txn.srvOps_nil]
    simp [txn.srvOp]
  · left; rfl

/-- **A grant keeps every ownership branch** (R2): the keys stay, the table grows. -/
theorem ownAt_grant {σ : KVState} {st : Base} {L : w64} {k v : GoString} (h : ownAt σ st L k v) (id ttl : w64) :
    ownAt (kvOpStep (.leaseGrant id ttl) σ) st L k v := by
  simp only [kvOpStep]
  split
  · obtain ⟨hl, hk, hs⟩ := h
    refine ⟨?_, hk, hs⟩
    simp only [LeaseTable.ids, List.map_append, List.mem_append] at hl ⊢
    exact Or.inl hl
  · exact h

/-- **A revocation of another lease keeps an ownership branch** (R2): `L` stays in the table, and the revocation
deletes only the keys of the revoked lease. -/
theorem ownAt_revoke_other {σ : KVState} {st : Base} {L : w64} {k v : GoString} (id : w64) (hL : L ≠ id)
    (h : ownAt σ st L k v) : ownAt (kvOpStep (.leaseRevoke id) σ) st L k v := by
  obtain ⟨hl, ⟨kv, hkv, hkl, hc⟩, hs⟩ := h
  simp only [kvOpStep]
  split
  · refine ⟨?_, ⟨kv, ?_, hkl, hc⟩, hs⟩
    · simp only [LeaseTable.ids, List.mem_map, List.mem_filter] at hl ⊢
      obtain ⟨p, hp, hpL⟩ := hl
      exact ⟨p, ⟨hp, by simp [hpL, hL]⟩, hpL⟩
    · show mvcc.findKey (k ++ go!"/own") (σ.commit (revokeChanges σ.kvs id)).kvs = some kv
      rw [findKey_commit]
      have hm : revokeChanges σ.kvs id = ((σ.kvs.filter (fun v => v.lease = id)).map EtcdKv.key).map .del := by
        unfold revokeChanges; rw [List.map_map]; rfl
      rw [hm, mvcc.findKey_applyChanges_dels]
      · exact hkv
      · intro hin
        obtain ⟨w, hw, hwk⟩ := List.mem_map.1 hin
        have hw' := List.mem_filter.1 hw
        have hf : mvcc.findKey (k ++ go!"/own") σ.kvs = some w :=
          (mvcc.findKey_iff_sorted σ.kvs_sorted _ w).2 ⟨hw'.1, hwk⟩
        have hwl : w.lease = id := by simpa using hw'.2
        have : w = kv := by
          have := hkv; unfold kvAt at this; rw [hf] at this; exact Option.some.inj this
        subst this
        exact hL (hkl ▸ hwl)
  · exact ⟨hl, ⟨kv, hkv, hkl, hc⟩, hs⟩

end pure

end leasetiming
end EtcdGrove
end Perennial

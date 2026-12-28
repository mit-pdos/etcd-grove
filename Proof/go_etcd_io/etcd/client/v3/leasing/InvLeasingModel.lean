/-
The leasing protocol's vocabulary (Lean-first, no Rocq counterpart).

`client/v3/leasing` caches a key `k` at a client (the *holder*) while the holder's *lease key* `pfx ++ k` exists: a
reader acquires it (a transaction putting `pfx ++ k` with its session's lease if it does not exist), and every leasing
client modifies `k` in a transaction guarded by `CreateRevision(pfx ++ k) < g + 1`, where `g` is `0` unless the writer
is the holder (then `g` is its entry's revision, at least the lease key's create revision): a writer that is not the
holder first puts `"REVOKE"` into the lease key (`WithIgnoreLease`, keeping the holder's lease), waits until the holder
has evicted its entry and deleted the lease key, and retries.

**The protocol** is that only the holder changes `k` while `pfx ++ k` exists. Whether etcd's history obeys it is a fact
about every writer of the deployment, not about the code of one client. It is an invariant of the KV with its ghost
state (`InvLeaseLedger.lean`: `leaseHolder`, the right to make such a change; `leaseR`), and what a client learns
from it is a fact per key about the revisions etcd reached (`leaseQuiet`, `InvLeaseQuiet.lean`). Until 2026-12-24 it was
a hypothesis on a whole history (`LeasingProtocol`), states at every revision to come included, which no client of a
running etcd can have (`notes/decisions.md`, "Leasing: the protocol is an invariant").

**The lease-expiry window**: when the holder's session lease expires, etcd deletes the lease key (a step that changes no
data key), and writers may then change `k`, while the holder's cache still holds `k` until it notices. The laws say what
holds *while the lease key exists*, which the holder cannot observe locally (a cache answer is `k`'s record at a
revision at which the lease key existed, not a linearizable one).
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.InvEtcdTxn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.etcd.cache.v3 go_etcd_io.etcd.api.v3

/-! ## The keys and their records -/

/-- The record of the key `k` in the state `s` (`none`: absent). -/
def kvOf (s : List EtcdKv) (k : GoString) : Option EtcdKv := s.find? (fun v => decide (v.key = k))

/-- A data key of a leasing KV with lease prefix `pfx`: outside the prefix. A key under `pfx` is a
lease key (`pfx ++ k`) or not used: the leasing KV caches nothing under its own prefix. -/
def LeasingDataKey (pfx k : GoString) : Prop := ¬ pfx <+: k

/-- In a state with unique keys, a member is the record of its key. -/
theorem kvOf_of_mem (s : List EtcdKv) (v : EtcdKv) (hwf : EtcdStateWf [] s) (hv : v ∈ s) :
    kvOf s v.key = some v := by
  unfold kvOf
  obtain ⟨hpw, -⟩ := hwf
  induction s with
  | nil => simp at hv
  | cons x xs ih =>
    rw [List.map_cons, List.pairwise_cons] at hpw
    rcases List.mem_cons.1 hv with rfl | hv'
    · simp
    · have hne : x.key ≠ v.key := by
        intro he
        have := hpw.1 v.key (List.mem_map_of_mem hv')
        rw [he] at this
        exact go.goStringLt_irrefl _ this
      simp only [List.find?_cons, hne, decide_false]
      exact ih hv' hpw.2

/-- The record of a key is a member of the state, with that key. -/
theorem kvOf_mem {s : List EtcdKv} {k : GoString} {v : EtcdKv} (h : kvOf s k = some v) :
    v ∈ s ∧ v.key = k := by
  unfold kvOf at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

end EtcdGrove
end Perennial

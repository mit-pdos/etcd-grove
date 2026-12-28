/-
**The KV model writes each key at most once per revision** (#92 watchdist G1, 2026-12-10;
`notes/axiom-review/n3-watch-dist.md`, "A dependence on the fork's `checkIntervals` fix"): the KV
model of a committed raft log, from a start log with the property, has `txn.NoDupKeysPerRev`. Each
request kind's step appends at most one revision, whose keys are distinct:

* a put, one change;
* a delete, its range's keys in the (sorted) state, each once;
* a lease revocation (and so an expiry, which the lessor proposes as one), the keys attached to the
  lease in the state, each once;
* a transaction, the run of its chosen branch, whose keys are distinct by `txn.txnKeysNodup`: the
  KV invariant's request shape carries it (`apply.rqOk`'s transaction arm, at the empty log, which
  is small; `logPutsOk` gives the size clause's key bound). That is the fork's `checkIntervals` fix
  (`a86c6b486`, `v3rpc.txnKeysNodup_of_check`): upstream's check lets a transaction put and delete one
  key in two nested sibling transactions (`issues/etcd-txn-check-intervals-sibling.md`);
* anything else (a compaction, a grant, an admin request, a refused request, a conf change), no
  revision.

Lean-first (no Rocq counterpart); the structure of `KVKeys.lean`'s walk.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVAuthModel
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVKeys

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-- **A committed entry's transaction writes each key at most once**: a normal entry's non-empty
data, decoding to a transaction request, carry a transaction whose run's keys are distinct
(`txn.txnKeysNodup`). -/
def entryTxnNodup (m : EntryModel) : Prop :=
  m.typ = W32 0 → m.data ≠ [] → ∀ rq, apply.irrDecode m.data = some rq →
    apply.dispatchKind rq = .txn → ∀ t, rq.txn = some t → txn.txnKeysNodup t

/-- **The KV invariant's entry facts give `entryTxnNodup`**: an entry of a good shape (`entryShapeOn`:
the request's `rqShape`, whose premise `rqOk` holds at the empty log, small) with short keys
(`entryPutsOk`, the size clause's key bound); an admin request is no transaction. -/
theorem entryTxnNodup_of (lm : lease.Mode) (m : EntryModel) (hs : entryShapeOn lm m)
    (hp : entryPutsOk m) : entryTxnNodup m := by
  intro ht hd rq hdec hk t htx
  rcases hs.1 ht with h | ⟨rq', hdec', -, hsh⟩
  · exact absurd h hd
  rw [hdec] at hdec'
  cases hdec'
  rcases hsh with hsh | had | hq
  · have hsm : rqSmall [] rq := by
      unfold rqSmall
      simp only [hk]
      refine ⟨fun t' ht' => ?_, (entryPutsOk_fits hp ht hd hdec).2⟩
      refine ⟨?_, ((hp ht hd).2 rq hdec).2 t' ht'⟩
      unfold txn.txnSmall
      exact ⟨by simp, by simp [txn.LogSmall, txn.logChanges]⟩
    have hok := hsh.2 [] hsm
    unfold apply.rqOk at hok
    simp only [hk] at hok
    exact (hok.1 t htx).2.2.1
  · unfold apply.adminKindOk at had
    simp only [hk] at had
  · exact absurd (Or.inr (Or.inr (Or.inl hk))) (authQueryOk_other rq hq).1

/-- A commit of changes with distinct keys keeps `NoDupKeysPerRev`. -/
theorem commitLog_noDup {log : mvcc.Log} {pend : List mvcc.Change} (hl : txn.NoDupKeysPerRev log)
    (hp : (pend.map mvcc.Change.key).Nodup) : txn.NoDupKeysPerRev (mvcc.commitLog log pend) := by
  unfold mvcc.commitLog
  split
  · exact hl
  · exact (txn.NoDupKeysPerRev.snoc_iff log pend).2 ⟨hl, hp⟩

/-- Deleting key-values of a sorted state, each once, deletes each key once. -/
theorem dels_nodup (s xs : List EtcdKv) (hs : s.Pairwise etcdKvLess) (hx : xs.Sublist s) :
    ((xs.map fun v => mvcc.Change.del v.key).map mvcc.Change.key).Nodup := by
  rw [List.map_map]
  have hf : (mvcc.Change.key ∘ fun v : EtcdKv => mvcc.Change.del v.key) = EtcdKv.key := by
    funext v; rfl
  rw [hf]
  exact List.Nodup.sublist (hx.map _) (txn.keys_nodup_of_sorted s hs)

/-- **A request's step writes each key at most once** (`backendLog`): a put one change, a delete
and a revocation the state's keys each once, a transaction (`txnKeysNodup`) its run's distinct keys. -/
theorem backendLog_noDup (lt : LeaseTable) (rq : apply.IRRModel) (log : mvcc.Log)
    (ht : apply.dispatchKind rq = .txn → ∀ t, rq.txn = some t → txn.txnKeysNodup t)
    (hl : txn.NoDupKeysPerRev log) :
    txn.NoDupKeysPerRev (backendLog lt rq log) := by
  have hs := mvcc.stateAfter_sorted log
  unfold backendLog
  split
  · split
    · split
      · exact hl
      split
      · exact hl
      · exact (txn.NoDupKeysPerRev.snoc_iff _ _).2 ⟨hl, by simp⟩
    · exact hl
  · split
    · exact commitLog_noDup hl (dels_nodup _ _ hs List.filter_sublist)
    · exact hl
  · rename_i hkd
    split
    · rename_i t htx
      split
      · apply commitLog_noDup hl
        exact ht hkd t htx _ _ hs
      · exact hl
    · exact hl
  · split
    · split
      · apply commitLog_noDup hl
        unfold revokeChanges
        exact dels_nodup _ _ hs List.filter_sublist
      · exact hl
    · exact hl
  · exact hl

theorem chainLog_noDup (rq : apply.IRRModel) (lt : LeaseTable) (log : mvcc.Log)
    (ht : apply.dispatchKind rq = .txn → ∀ t, rq.txn = some t → txn.txnKeysNodup t)
    (hl : txn.NoDupKeysPerRev log) :
    ∀ c : apply.Chain, txn.NoDupKeysPerRev (chainLog c rq lt log)
  | .backend => backendLog_noDup lt rq log ht hl
  | .corrupt c => by
    simp only [chainLog]; split
    · exact hl
    · exact chainLog_noDup rq lt log ht hl c
  | .capped c => by
    simp only [chainLog]; split
    · exact hl
    · exact chainLog_noDup rq lt log ht hl c
  | .auth _ c => by simp only [chainLog]; exact chainLog_noDup rq lt log ht hl c
  | .quota c => by simp only [chainLog]; exact chainLog_noDup rq lt log ht hl c

/-- **An entry's step writes each key at most once** (`kvEntry`). -/
theorem kvEntry_noDup (c₀ : w64) (ch : apply.Chain) (lt : LeaseTable) (log : mvcc.Log)
    (m : EntryModel) (hm : entryTxnNodup m) (hl : txn.NoDupKeysPerRev log) :
    txn.NoDupKeysPerRev (kvEntry c₀ ch lt log m) := by
  unfold kvEntry
  split
  · rename_i ht
    split
    · exact hl
    · rename_i hd
      split
      · rename_i rq hdec
        unfold dispatchLog
        split
        · exact hl
        · split
          · exact chainLog_noDup rq lt log (hm ht hd rq hdec) hl ch
          · exact hl
      · exact hl
  · exact hl

/-- **The mode-`on` model of a log whose transactions write each key once, from a start log that
writes each key at most once a revision, does too** (`kvRaftOfOn_keys`'s walk: an admin step and a
refused request keep the log). -/
theorem kvRaftOfOn_noDup (c₀ : w64) (ch : apply.Chain) :
    ∀ (s₀ : OnState) (A : List EntryModel), (∀ m ∈ A, entryTxnNodup m) →
      txn.NoDupKeysPerRev s₀.2.1 → txn.NoDupKeysPerRev (kvRaftOfOn c₀ ch s₀ A).2.1
  | s₀, [], _, hl => hl
  | s₀, m :: A, hA, hl => by
    have hk : kvRaftOfOn c₀ ch s₀ (m :: A) = kvRaftOfOn c₀ ch (kvEntryOn c₀ ch s₀ m) A := rfl
    rw [hk]
    apply kvRaftOfOn_noDup c₀ ch _ A (fun m' h => hA m' (by simp [h]))
    have hm := hA m (by simp)
    unfold kvEntryOn
    split
    · split
      · split
        · exact hl
        · split
          · exact hl
          · split
            · exact hl
            · exact kvEntry_noDup c₀ ch s₀.2.2 s₀.2.1 m hm hl
      · exact hl
    · exact kvEntry_noDup c₀ ch s₀.2.2 s₀.2.1 m hm hl

/-- **The KV model of a log of the KV invariant's entries writes each key at most once a
revision**, given its start log does (`γk.log0`: `[[], []]` at every start of a deployment). -/
theorem kvRaftOfOn_noDup_shape (c₀ : w64) (ch : apply.Chain) (lm : lease.Mode) (s₀ : OnState)
    (A : List EntryModel) (hs : logShapeOn lm A) (hp : logPutsOk A)
    (hl : txn.NoDupKeysPerRev s₀.2.1) : txn.NoDupKeysPerRev (kvRaftOfOn c₀ ch s₀ A).2.1 :=
  kvRaftOfOn_noDup c₀ ch s₀ A (fun m hm => entryTxnNodup_of lm m (hs m hm) (hp m hm)) hl

/-- The start log `[[], []]` writes no key. -/
theorem noDupKeysPerRev_boot : txn.NoDupKeysPerRev ([[], []] : mvcc.Log) := by
  intro cs hcs
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hcs
  subst hcs; simp

end pure

end EtcdGrove
end Perennial

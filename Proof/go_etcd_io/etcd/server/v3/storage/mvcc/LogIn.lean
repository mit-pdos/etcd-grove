/-
**A log within a key set and a value bound** (#81, the FIT route's step 1, 2026-12-05; design
`grpc/s12f/FIT-A-DESIGN.md` §2.2). Lean-first (no Rocq counterpart). Pure.

`LogIn ks vm log`: every put of every revision of `log` names a key of `ks` and writes a value of at most `vm`
bytes (as `LogPutsLe`'s length bound, `LogLemmas.lean`). Then every state of the log, at any revision, holds only
keys of `ks` with values of at most `vm` bytes (`stateAt_in`), and at most `ks.length` key-values, its keys being
distinct (`stateAt_length_le`, from the state's order, `stateAfter_sorted`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.LogLemmas

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace mvcc

/-- **Every put of the changes names a key of `ks` and writes a value of at most `vm` bytes.** -/
def ChIn (ks : List GoString) (vm : Nat) (cs : List Change) : Prop :=
  ∀ (k v : GoString) (l : w64), Change.put k v l ∈ cs → k ∈ ks ∧ v.length ≤ vm

/-- **Every revision's puts name keys of `ks` and write values of at most `vm` bytes.** -/
def LogIn (ks : List GoString) (vm : Nat) (log : Log) : Prop := ∀ cs ∈ log, ChIn ks vm cs

theorem LogIn.prefix {ks : List GoString} {vm : Nat} {l L : Log} (hp : l <+: L) (h : LogIn ks vm L) :
    LogIn ks vm l :=
  fun cs hcs => h cs (hp.subset hcs)

theorem LogIn.take {ks : List GoString} {vm : Nat} {L : Log} (h : LogIn ks vm L) (k : Nat) :
    LogIn ks vm (L.take k) :=
  h.prefix (List.take_prefix k L)

/-- A key-value within (`ks`, `vm`). -/
def KvIn (ks : List GoString) (vm : Nat) (v : EtcdKv) : Prop := v.key ∈ ks ∧ v.value.length ≤ vm

/-- **The key-values of a state after changes**: the state's, or a put's. -/
theorem applyChanges_in {ks : List GoString} {vm : Nat} (r : w64) (cs : List Change) (hc : ChIn ks vm cs) :
    ∀ s : List EtcdKv, (∀ v ∈ s, KvIn ks vm v) → ∀ v ∈ applyChanges r s cs, KvIn ks vm v := by
  induction cs with
  | nil => intro s hs; exact hs
  | cons c cs ih =>
    intro s hs
    unfold applyChanges
    rw [List.foldl_cons]
    apply ih (fun k v l h => hc k v l (List.mem_cons_of_mem _ h))
    intro x hx
    cases c with
    | put k v l =>
      simp only [applyChange, putKv] at hx
      rcases btInsert_mem hx with rfl | h
      · have hk := hc k v l (List.mem_cons_self ..)
        split
        · rename_i y hy
          have := List.find?_some hy
          simp only [decide_eq_true_eq] at this
          exact ⟨this ▸ hk.1, hk.2⟩
        · exact ⟨hk.1, hk.2⟩
      · exact hs x h
    | del k => exact hs x (List.mem_filter.1 hx).1

/-- **A state of a log within (`ks`, `vm`) holds only key-values within them.** -/
theorem stateAfter_in {ks : List GoString} {vm : Nat} {log : Log} (h : LogIn ks vm log) :
    ∀ v ∈ stateAfter log, KvIn ks vm v := by
  unfold stateAfter
  have : ∀ (l : List (List Change × Nat)) (s : List EtcdKv), (∀ v ∈ s, KvIn ks vm v) →
      (∀ p ∈ l, ChIn ks vm p.1) →
      ∀ v ∈ l.foldl (fun s p => applyChanges (W64 p.2) s p.1) s, KvIn ks vm v := by
    intro l
    induction l with
    | nil => intro s hs _; exact hs
    | cons p l ih =>
      intro s hs hl
      rw [List.foldl_cons]
      exact ih _ (applyChanges_in _ _ (hl p (by simp)) s hs) (fun p' hp => hl p' (by simp [hp]))
  apply this _ [] (fun _ h => by cases h)
  intro p hp
  exact h p.1 (List.fst_mem_of_mem_zipIdx hp)

/-- **The state at any revision of a log within (`ks`, `vm`) holds only key-values within them.** -/
theorem stateAt_in {ks : List GoString} {vm : Nat} {log : Log} (h : LogIn ks vm log) (r : Nat) :
    ∀ v ∈ stateAt log r, KvIn ks vm v :=
  stateAfter_in (h.take (r + 1))

/-- A sorted state's keys are distinct. -/
theorem sorted_keys_nodup (s : List EtcdKv) (h : s.Pairwise etcdKvLess) : (s.map EtcdKv.key).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact h.imp (fun {a b} (hab : etcdKvLess a b) (he : a.key = b.key) =>
    go.goStringLt_irrefl a.key (by unfold etcdKvLess at hab; rw [← he] at hab; exact hab))

/-- **A state of a log within (`ks`, `vm`) has at most `ks.length` key-values** (its keys distinct, each in `ks`). -/
theorem stateAfter_length_le {ks : List GoString} {vm : Nat} {log : Log} (h : LogIn ks vm log) :
    (stateAfter log).length ≤ ks.length := by
  have hnd := sorted_keys_nodup _ (stateAfter_sorted log)
  have hsub : (stateAfter log).map EtcdKv.key ⊆ ks := by
    intro k hk
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hk
    exact (stateAfter_in h v hv).1
  have := List.Nodup.length_le_of_subset hnd hsub
  rwa [List.length_map] at this

/-- **The state at any revision of a log within (`ks`, `vm`) has at most `ks.length` key-values.** -/
theorem stateAt_length_le {ks : List GoString} {vm : Nat} {log : Log} (h : LogIn ks vm log) (r : Nat) :
    (stateAt log r).length ≤ ks.length :=
  stateAfter_length_le (h.take (r + 1))

end mvcc
end EtcdGrove
end Perennial

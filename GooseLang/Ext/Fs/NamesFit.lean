/-
**The tree's names fit** (`NamesFit`, `Impl.lean`; invariant I-F: a fresh boot's `wal.Create` removes
a leftover `dir.tmp`): what a logged operation adds fits (`OpNamesFit`), so every replay of logged
operations on a tree whose names fit is one whose names fit (`NamesFit.replay`); a path that fits has a
last component that fits (`pathFits_baseOf`, `pathFits_of_parent`), which is the name each step that
adds an entry logs. Untrusted.
-/
module

public import GooseLang.Ext.Fs.TreeLemmas

@[expose] public section

noncomputable section

namespace Perennial
namespace Fs

/-- **The name a metadata operation adds fits** (`PathFits`: at most 255 bytes) (invariant I-F: a
fresh boot's `wal.Create` removes a leftover `dir.tmp`). A removal adds none. -/
def OpNamesFit : MetaOp → Prop
  | .create _ b _ => PathFits b
  | .mkdir _ b _ => PathFits b
  | .remove _ _ _ => True
  | .rename _ _ _ b' _ _ => PathFits b'

/-- An infix of a path that fits fits. -/
theorem PathFits.infix {p q : GoString} (h : PathFits p) (hq : q <:+: p) : PathFits q :=
  ⟨Nat.lt_of_le_of_lt hq.length_le h.1, fun r hr hl => h.2 r (hr.trans hq) hl⟩

/-- `baseOf p` is a suffix of `p`. -/
theorem baseOf_suffix (p : GoString) : baseOf p <:+ p := by
  unfold baseOf
  rw [← List.reverse_prefix, List.reverse_reverse]
  exact List.takeWhile_prefix _

/-- The last component of a path that fits fits. -/
theorem pathFits_baseOf {p : GoString} (h : PathFits p) : PathFits (baseOf p) :=
  h.infix (baseOf_suffix p).isInfix

/-- The name `parent` gives of a path that fits fits. -/
theorem pathFits_of_parent {st : OsState} {p : GoString} {j : Ino} {b : GoString} (h : PathFits p)
    (hp : st.parent p = some (j, b)) : PathFits b := by
  unfold OsState.parent at hp
  split at hp
  · split at hp
    · cases hp; exact pathFits_baseOf h
    · cases hp
  · cases hp

theorem NamesFit.upd_insert {m : Tree} (hm : NamesFit m) (j : Ino) (b : GoString) (n : Node)
    (hb : PathFits b) : NamesFit (m.upd j (fun d => <[b := n]> d)) := by
  intro j' b' n' he
  rw [entry_upd] at he
  split at he
  · subst_vars
    by_cases hbb : b = b'
    · subst hbb; exact hb
    · rw [GMap.lookup_insert_ne _ _ hbb, getD_lookup] at he
      exact hm _ _ _ he
  · exact hm _ _ _ he

theorem NamesFit.upd_delete {m : Tree} (hm : NamesFit m) (j : Ino) (b : GoString) :
    NamesFit (m.upd j (fun d => GMap.delete b d)) := by
  intro j' b' n' he
  rw [entry_upd] at he
  split at he
  · subst_vars
    by_cases hbb : b = b'
    · subst hbb; simp at he
    · rw [GMap.lookup_delete_ne _ hbb, getD_lookup] at he
      exact hm _ _ _ he
  · exact hm _ _ _ he

theorem NamesFit.insert_empty {m : Tree} (hm : NamesFit m) (j : Ino) :
    NamesFit (<[j := (∅ : Dir)]> m) := by
  intro j' b' n' he
  unfold Tree.entry at he
  by_cases hj : j = j'
  · subst hj; simp at he
  · rw [GMap.lookup_insert_ne _ _ hj] at he
    exact hm _ _ _ he

/-- An operation whose added name fits keeps the names of a tree fitting. -/
theorem NamesFit.apply {m : Tree} (hm : NamesFit m) {o : MetaOp} (ho : OpNamesFit o) :
    NamesFit (o.apply m) := by
  cases o with
  | create j b i => exact hm.upd_insert j b _ ho
  | mkdir j b j' => exact (hm.upd_insert j b _ ho).insert_empty j'
  | remove j b n => exact hm.upd_delete j b
  | rename j b j' b' n old =>
    simp only [MetaOp.apply]
    split
    · exact (hm.upd_delete j b).upd_insert j' b' _ ho
    · exact hm

/-- **A replay of operations whose added names fit** on a tree whose names fit is one whose names
fit. -/
theorem NamesFit.replay {m : Tree} (hm : NamesFit m) {ops : List MetaOp}
    (ho : ∀ o ∈ ops, OpNamesFit o) : NamesFit (Fs.replay ops m) := by
  induction ops generalizing m with
  | nil => exact hm
  | cons o ops ih =>
    exact ih (hm.apply (ho o (List.mem_cons_self ..))) (fun o' h => ho o' (List.mem_cons_of_mem _ h))

/-- The operations a crash keeps are logged ones. -/
theorem mem_keptOps {log : List LogEntry} {S : Nat → Prop} {o : MetaOp} (h : o ∈ keptOps log S) :
    ∃ e ∈ log, e.op = o := by
  classical
  unfold keptOps at h
  obtain ⟨k, -, hk⟩ := List.mem_filterMap.1 h
  split at hk
  · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hk
    exact ⟨e, List.mem_of_getElem? he, rfl⟩
  · cases hk

end Fs
end Perennial

end

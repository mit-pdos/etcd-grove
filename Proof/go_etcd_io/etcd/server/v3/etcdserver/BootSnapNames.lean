/-
**The snapshot directory's canonical names and `bootstrapSnapshot`'s three cleanup predicates** (pure; bootstrap
restart S5, 2026-12-03). `bootstrapSnapshot` (`bootstrap.go:223-254`) removes the snapshot directory's names
that `strings.HasPrefix(name, "tmp")`, `strings.HasPrefix(strings.ToLower(name), "db.tmp")` or
`strings.HasSuffix(strings.ToLower(name), ".snap")` accept; none accepts a name of `snap.snapDirNames` (`db` and
every index's `<16 hex>.snap.db`), each of which is its own lower-case form (`strings.lowerWord`, so
`strings.ToLower` of it is itself: `lowersTo_self`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Defs
public import Proof.strings.Lower

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bootSnap

open WalFs

/-- An ASCII word with no upper-case letter lower-cases to itself. -/
theorem lowersTo_self : ∀ s : GoString, strings.lowerWord s → strings.lowersTo s s = true
  | [], _ => rfl
  | b :: s, h => by
    have ih := lowersTo_self s (fun c hc => h c (List.mem_cons_of_mem _ hc))
    simp [strings.lowersTo, strings.lowerAlts, List.isPrefixOf, ih]

theorem hexDigit_lower : ∀ k : Fin 16,
    hexDigit k.val < W8 128 ∧ ¬ (W8 65 ≤ hexDigit k.val ∧ hexDigit k.val ≤ W8 90) := by decide

theorem hexDigit_ne_t : ∀ k : Fin 16, hexDigit k.val ≠ (116 : w8) := by decide

theorem hexDigit_ne_dot : ∀ k : Fin 16, hexDigit k.val ≠ (46 : w8) := by decide

theorem hex16_three (n : Nat) : ∃ (k1 k2 k3 : Fin 16) (t : GoString),
    hex16 n = hexDigit k1.val :: hexDigit k2.val :: hexDigit k3.val :: t := by
  have hr : (List.range 16).reverse = 15 :: 14 :: 13 :: (List.range 13).reverse := by decide
  exact ⟨⟨_, Nat.mod_lt (n / 16 ^ 15) (by decide)⟩, ⟨_, Nat.mod_lt (n / 16 ^ 14) (by decide)⟩,
    ⟨_, Nat.mod_lt (n / 16 ^ 13) (by decide)⟩,
    (List.range 13).reverse.map (fun i => hexDigit (n / 16 ^ i % 16)),
    by simp only [hex16, hr, List.map_cons]⟩

theorem hex16_lower (n : Nat) : strings.lowerWord (hex16 n) := by
  intro c hc
  unfold hex16 at hc
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
  exact hexDigit_lower ⟨_, Nat.mod_lt _ (by decide)⟩

theorem snapDirNames_cases {s : GoString} (h : s ∈ snap.snapDirNames) :
    s = go!"db" ∨ ∃ n : Nat, s = hex16 n ++ go!".snap.db" := by
  unfold snap.snapDirNames at h
  rcases List.mem_cons.1 h with h | h
  · exact Or.inl h
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
    exact Or.inr ⟨_, rfl⟩

/-- Every canonical name of the snapshot directory is its own lower-case form. -/
theorem snapDirNames_lower {s : GoString} (h : s ∈ snap.snapDirNames) : strings.lowerWord s := by
  rcases snapDirNames_cases h with rfl | ⟨n, rfl⟩
  · decide
  · intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact hex16_lower n c hc
    · have hw : strings.lowerWord go!".snap.db" := by decide
      exact hw c hc

theorem snapDirNames_not_tmp {s : GoString} (h : s ∈ snap.snapDirNames) : ¬ go!"tmp" <+: s := by
  rcases snapDirNames_cases h with rfl | ⟨n, rfl⟩
  · decide
  · obtain ⟨k1, k2, k3, t, ht⟩ := hex16_three n
    rw [ht]
    intro hp
    simp only [List.cons_append, List.cons_prefix_cons] at hp
    exact hexDigit_ne_t k1 hp.1.symm

theorem snapDirNames_not_dbtmp {s : GoString} (h : s ∈ snap.snapDirNames) : ¬ go!"db.tmp" <+: s := by
  rcases snapDirNames_cases h with rfl | ⟨n, rfl⟩
  · decide
  · obtain ⟨k1, k2, k3, t, ht⟩ := hex16_three n
    rw [ht]
    intro hp
    simp only [List.cons_append, List.cons_prefix_cons] at hp
    exact hexDigit_ne_dot k3 hp.2.2.1.symm

theorem snapDirNames_not_snap {s : GoString} (h : s ∈ snap.snapDirNames) : ¬ go!".snap" <:+ s := by
  rcases snapDirNames_cases h with rfl | ⟨n, rfl⟩
  · decide
  · intro hp
    rw [← List.reverse_prefix, List.reverse_append] at hp
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.cons_prefix_cons] at hp
    exact absurd hp.1 (by decide)

end bootSnap
end EtcdGrove
end Perennial

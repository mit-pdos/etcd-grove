/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): pure lemmas for the proofs of `raft.go`'s
operators and of `state.go` (ops-b's): list searches and folds as the Go's loops compute them.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Tla.Raft

@[expose] public section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

/-- The first index satisfying `p` is `n` when `xs[n]` does and none before it does. -/
theorem pos_findIdx {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (n : Nat) (x : α), xs[n]? = some x → (xs.take n).all (fun y => !p y) = true →
      p x = true → xs.findIdx? p = some n
  | [], _, _, h, _, _ => by simp at h
  | y :: ys, 0, x, h, _, hx => by
    simp at h; subst h; simp [List.findIdx?_cons, hx]
  | y :: ys, n + 1, x, h, hall, hx => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.take_succ_cons, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hall
    rw [List.findIdx?_cons, hall.1]
    simp only [Bool.false_eq_true, ite_false]
    rw [pos_findIdx p ys n x h hall.2 hx]
    rfl

/-- No index satisfies `p` when no element does. -/
theorem pos_none {α : Type} (p : α → Bool) (xs : List α)
    (h : xs.all (fun y => !p y) = true) : xs.findIdx? p = none := by
  rw [List.findIdx?_eq_none_iff]
  intro y hy
  have := List.all_eq_true.1 h y hy
  simpa using this

/-- `setAdd` adds at most one element. -/
theorem setAdd_len (s : SSet) (x : Str) : (setAdd s x).length ≤ s.length + 1 := by
  unfold setAdd
  simp only
  split
  · omega
  · simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
    omega

/-- A fold that adds at most one element per step adds at most one per element. -/
theorem fold_len_le {α : Type} (f : SSet → α → SSet) (hf : ∀ o x, (f o x).length ≤ o.length + 1) :
    ∀ (l : List α) (init : SSet), (l.foldl f init).length ≤ init.length + l.length
  | [], _ => by simp
  | x :: l, init => by
    simp only [List.foldl_cons, List.length_cons]
    have h1 := fold_len_le f hf l (f init x)
    have h2 := hf init x
    omega

/-- A fold over a prefix one longer. -/
theorem fold_take_succ {α β : Type} (f : β → α → β) (b : β) (l : List α) (n : Nat) (y : α)
    (h : l[n]? = some y) : (l.take (n + 1)).foldl f b = f ((l.take n).foldl f b) y := by
  rw [List.take_add_one, h]
  simp

/-- A fold whose steps add an element only where `p` holds adds at most one per such element. -/
theorem fold_len_le_filter {α : Type} (f : SSet → α → SSet) (p : α → Bool)
    (hf : ∀ o x, (f o x).length ≤ o.length + (if p x then 1 else 0)) :
    ∀ (l : List α) (init : SSet), (l.foldl f init).length ≤ init.length + (l.filter p).length
  | [], _ => by simp
  | x :: l, init => by
    simp only [List.foldl_cons]
    have h1 := fold_len_le_filter f p hf l (f init x)
    have h2 := hf init x
    rw [List.filter_cons]
    split <;> simp_all <;> omega

/-- Leaving out an element of the list shortens the filtered list. -/
theorem filter_len_lt {α : Type} (p : α → Bool) :
    ∀ (l : List α) (x : α), x ∈ l → p x = false → (l.filter p).length + 1 ≤ l.length
  | [], _, h, _ => by simp at h
  | y :: l, x, h, hx => by
    rw [List.filter_cons]
    rcases List.mem_cons.1 h with h | h
    · subst h; rw [if_neg (by simp [hx])]
      have := List.length_filter_le p l
      simp; omega
    · have := filter_len_lt p l x h hx
      split <;> simp <;> omega

/-- `preGranted` has at most as many elements as there are servers. -/
theorem preGranted_len (s : State) (k : Nat) (hk : k < s.cfg.server.length) :
    (s.preGranted k).length ≤ s.cfg.server.length := by
  unfold State.preGranted
  simp only
  have h := fold_len_le_filter (fun out j =>
    if (j != s.name k && factsHas s.msgs { type := go!"pregrant", src := j, dst := s.name k, term := s.currentTerm[k]! + 1 }) = true
    then setAdd out j else out) (fun j => j != s.name k) (by
      intro o x
      split
      · rename_i hx
        simp only [Bool.and_eq_true] at hx
        rw [if_pos hx.1]; exact setAdd_len o x
      · split <;> omega) s.cfg.server [s.name k]
  have h2 := filter_len_lt (fun j => j != s.name k) s.cfg.server (s.name k)
    (by unfold State.name; rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem hk)
    (by simp)
  simp only [List.length_singleton] at h
  omega

/-- `HasFirst`'s indices `1..n`. -/
def hasFirstQs (n : Int) : List Int := (List.range n.toNat).map (fun (q : Nat) => (q : Int) + 1)

/-- The indices from `q` on, for `1 ≤ q ≤ n`: `q` and those after it. -/
theorem hasFirstQs_drop (n q : Int) (h1 : 1 ≤ q) (h2 : q ≤ n) :
    (hasFirstQs n).drop (q - 1).toNat = q :: (hasFirstQs n).drop (q + 1 - 1).toNat := by
  unfold hasFirstQs
  have hl : (q - 1).toNat < ((List.range n.toNat).map (fun (q : Nat) => (q : Int) + 1)).length := by
    simp; omega
  rw [List.drop_eq_getElem_cons hl]
  congr 1
  · simp; omega
  · congr 1; omega

/-- Past `n`, no index is left. -/
theorem hasFirstQs_drop_end (n q : Int) (h1 : 1 ≤ q) (h2 : n < q) (h3 : q ≤ max n 0 + 1) :
    (hasFirstQs n).drop (q - 1).toNat = [] := by
  unfold hasFirstQs
  apply List.drop_eq_nil_of_le
  simp; omega

theorem hasFirst_eq (s : State) (k : Nat) (m : Fact) (n : Int) :
    s.hasFirst k m n = s.hasFirstLoop k m ((hasFirstQs n).drop ((1 : Int) - 1).toNat) := by
  unfold State.hasFirst hasFirstQs; simp

/-- `subSeq`'s result is no longer than the sequence. -/
theorem subSeq_len {s r : List Entry} {m n : Int} (h : subSeq s m n = .ok r) : r.length ≤ s.length := by
  unfold subSeq at h
  split at h
  · cases h; simp
  split at h
  · cases h
  · cases h; simp; omega

end HraftCheck
end EtcdGrove
end Perennial

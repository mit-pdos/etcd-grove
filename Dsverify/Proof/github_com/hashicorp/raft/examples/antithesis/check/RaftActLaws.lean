/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): pure laws for the proofs of `raft.go`'s
node actions (ops-a): what a state within a budget below `numBound` gives their arithmetic.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.Parts
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws

@[expose] public section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

namespace State.Bounded
variable {s : State}

theorem ct {k : Nat} (h : s.Bounded) (hw : s.Wf) (hk : k < s.cfg.server.length) :
    -2 ^ 62 < s.currentTerm[k]! ∧ s.currentTerm[k]! < 2 ^ 62 := by
  obtain ⟨b, hb, hW⟩ := h
  exact numIn.lt hb (hW.currentTerm _ (getElem!_mem (by rw [hw.len_currentTerm]; exact hk)))

theorem msgs_len (h : s.Bounded) : (s.msgs.length : Int) + 1 < 2 ^ 63 := by
  obtain ⟨b, hb, hW⟩ := h
  have := hW.msgs_len; rw [numBound_eq] at hb; omega

theorem votes_len (h : s.Bounded) : (s.votes.length : Int) + 1 < 2 ^ 63 := by
  obtain ⟨b, hb, hW⟩ := h
  have := hW.votes_len; rw [numBound_eq] at hb; omega

theorem leaders_len (h : s.Bounded) : (s.leaders.length : Int) + 1 < 2 ^ 63 := by
  obtain ⟨b, hb, hW⟩ := h
  have := hW.leaders_len; rw [numBound_eq] at hb; omega

theorem ledLog_len (h : s.Bounded) : (s.ledLog.length : Int) + 1 < 2 ^ 63 := by
  obtain ⟨b, hb, hW⟩ := h
  have := hW.ledLog_len; rw [numBound_eq] at hb; omega

theorem log_len {k : Nat} (h : s.Bounded) (hw : s.Wf) (hk : k < s.cfg.server.length) :
    ((s.log[k]!).length : Int) < 2 ^ 61 := by
  obtain ⟨b, hb, hW⟩ := h
  have := (hW.log _ (getElem!_mem (by rw [hw.len_log]; exact hk))).1
  rw [numBound_eq] at hb; omega

theorem snap_len {k : Nat} (h : s.Bounded) (hw : s.Wf) (hk : k < s.cfg.server.length) :
    ((s.snap[k]!).length : Int) < 2 ^ 61 := by
  obtain ⟨b, hb, hW⟩ := h
  have := (hW.snap _ (getElem!_mem (by rw [hw.len_snap]; exact hk))).1
  rw [numBound_eq] at hb; omega

theorem cfg (h : s.Bounded) : Config.Bounded s.cfg := by
  obtain ⟨b, -, hW⟩ := h; exact hW.cfg

end State.Bounded

/-- `setAt` at an in-bounds position keeps the length. -/
theorem setAt_length {α : Type} (a : List α) (k : Int) (v : α) : (setAt a k v).length = a.length := by
  unfold setAt; split <;> simp

/-- `s \cup {x}` adds at most one element. -/
theorem raftAct_setAdd_length_le (s : SSet) (x : Str) : (setAdd s x).length ≤ s.length + 1 := by
  unfold setAdd
  dsimp only
  split
  · omega
  · simp; omega

/-- A fold that at each `j` keeps the set or adds `j`, and keeps it where `q j` fails, adds at
most the elements satisfying `q` (etcd's `foldl_condAdd_length_le`). -/
theorem raftAct_foldl_condAdd_length_le (q : Str → Bool) (f : SSet → Str → SSet)
    (hf : ∀ out j, (q j = false → f out j = out) ∧ (f out j = out ∨ f out j = setAdd out j)) (t s : List Str) :
    (t.foldl f s).length ≤ s.length + (t.filter q).length := by
  induction t generalizing s with
  | nil => simp
  | cons y t ih =>
    simp only [List.foldl_cons, List.filter_cons]
    cases hq : q y
    · rw [(hf s y).1 hq]; simpa using ih s
    · have := ih (f s y)
      have : (f s y).length ≤ s.length + 1 := by
        rcases (hf s y).2 with h | h <;> rw [h]
        · omega
        · exact raftAct_setAdd_length_le s y
      simp; omega

/-- `Granted(i)`: no larger than the server set (the fold skips `i` itself, added at most once). -/
theorem State.granted_length_le (s : State) {i : Nat} (hi : i < s.cfg.server.length) :
    (s.granted i).length ≤ s.cfg.server.length := by
  have hlt : (s.cfg.server.filter (fun j => j != s.cfg.server[i]!)).length < s.cfg.server.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨_, getElem!_mem hi, by simp⟩
  unfold State.granted State.name
  simp only
  split
  · refine Nat.le_trans (raftAct_setAdd_length_le _ _) (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt
      (raftAct_foldl_condAdd_length_le (fun j => j != s.cfg.server[i]!) _ ?_ _ []) (by simpa using hlt)))
    intro out j
    refine ⟨fun h => ?_, ?_⟩
    · simp only [h, Bool.false_and, Bool.false_eq_true, ite_false]
    · split <;> simp
  · refine Nat.le_trans (raftAct_foldl_condAdd_length_le (fun j => j != s.cfg.server[i]!) _ ?_ _ []) (by simp only [List.length_nil, Nat.zero_add]; exact Nat.le_of_lt hlt)
    intro out j
    refine ⟨fun h => ?_, ?_⟩
    · simp only [h, Bool.false_and, Bool.false_eq_true, ite_false]
    · split <;> simp

/-- A Go guard `if !(c) { return }` that does not fire. -/
theorem nd_false {p : Prop} [Decidable p] (h : p) : ¬ ((!decide p) = true) := by simp [h]

/-- A Go guard `if !(c) { return }` that fires. -/
theorem nd_true {p : Prop} [Decidable p] (h : ¬ p) : (!decide p) = true := by simp [h]

/-- `AdoptTerm`'s loop predicate: another server at `t` or above (M 182). -/
def adoptPred (s : State) (k : Nat) (t : Int) (j : Nat) : Bool := j != k && decide (s.currentTerm[j]! ≥ t)

theorem adoptTerm_some (s : State) (k : Nat) (t : Int) :
    (List.range s.cfg.server.length).any (fun j => j != k && decide (s.currentTerm[j]! ≥ t)) =
      (List.range s.cfg.server.length).any (adoptPred s k t) := rfl

theorem adoptPred_self (s : State) (k : Nat) (t : Int) : adoptPred s k t k = false := by
  unfold adoptPred; simp

theorem adoptPred_ge (s : State) {k j : Nat} {t : Int} (h : j ≠ k) (hge : t ≤ s.currentTerm[j]!) :
    adoptPred s k t j = true := by
  unfold adoptPred
  rw [show (j != k) = true from bne_iff_ne.2 h, decide_eq_true (show s.currentTerm[j]! ≥ t from hge)]

theorem adoptPred_lt (s : State) {k j : Nat} {t : Int} (hlt : s.currentTerm[j]! < t) :
    adoptPred s k t j = false := by
  unfold adoptPred
  have : ¬ (s.currentTerm[j]! ≥ t) := by omega
  rw [decide_eq_false this, Bool.and_false]

/-- `SubSeq`'s result is no longer than the sequence. -/
theorem subSeq_length_le {s r : List Entry} {m n : Int} (h : subSeq s m n = .ok r) : r.length ≤ s.length := by
  unfold subSeq at h
  split at h
  · cases h; simp
  · split at h
    · exact absurd h (evalError_ne_ok _ _)
    · cases h
      simp only [List.length_take, List.length_drop]; omega

end HraftCheck
end EtcdGrove
end Perennial

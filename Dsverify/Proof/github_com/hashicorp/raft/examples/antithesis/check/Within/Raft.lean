/-
Lean-first (no Rocq counterpart). #68 H1 P3 (2026-11-29): `raft.go`'s actions within budget (pure,
for the binding actions' budget laws): a node action keeps the state within `b`, or `b + 1` where it
adds a fact, a vote, a leader or a term of `ledLog` (`LeaderAppend`: `b + |es| + 1`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.Ops

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000

namespace Perennial
namespace EtcdGrove
namespace HraftCheck
namespace WOps

variable {b : Nat} {s : State}

/-! ## A state's elements within budget -/

theorem ct_in (hs : s.Within b) (k : Nat) : numIn b s.currentTerm[k]! :=
  getElem!_P k hs.currentTerm (numIn_zero b)
theorem vt_in (hs : s.Within b) (k : Nat) : numIn b s.voteTerm[k]! :=
  getElem!_P k hs.voteTerm (numIn_zero b)
theorem base_in (hs : s.Within b) (k : Nat) : numIn b s.base[k]! :=
  getElem!_P k hs.base (numIn_zero b)
theorem ci_in (hs : s.Within b) (k : Nat) : numIn b s.commitIndex[k]! :=
  getElem!_P k hs.commitIndex (numIn_zero b)
theorem la_in (hs : s.Within b) (k : Nat) : numIn b s.lastApplied[k]! :=
  getElem!_P k hs.lastApplied (numIn_zero b)
theorem junk_in (hs : s.Within b) (k : Nat) : numIn b s.junk[k]! :=
  getElem!_P k hs.junk (numIn_zero b)
theorem srvLen_in (hs : s.Within b) (k : Nat) : numIn b s.srvLen[k]! :=
  getElem!_P k hs.srvLen (numIn_zero b)
theorem log_in (hs : s.Within b) (k : Nat) : logWithin b s.log[k]! :=
  getElem!_P k hs.log (logWithin_nil b)
theorem snap_in (hs : s.Within b) (k : Nat) : logWithin b s.snap[k]! :=
  getElem!_P k hs.snap (logWithin_nil b)
theorem conf_in (hs : s.Within b) (k : Nat) :
    numIn b (s.confirmed[k]!).term ∧ numIn b (s.confirmed[k]!).index :=
  getElem!_P (P := fun c : Confirmed => numIn b c.term ∧ numIn b c.index) k hs.confirmed
    ⟨numIn_zero b, numIn_zero b⟩

theorem termAt_in {l : List Entry} (hl : logWithin b l) (k : Int) : numIn b (termAt l k) := by
  unfold termAt; split
  · exact getElem!_P (P := fun e : Entry => numIn b e.term) _ hl.2 (numIn_zero b)
  · exact numIn_zero b

theorem lastTerm_in (hs : s.Within b) (k : Nat) : numIn b (s.lastTerm k) :=
  termAt_in (log_in hs k) _

theorem length_in {l : List Entry} (hl : logWithin b l) : numIn b l.length := numIn_of_le hl.1

/-- A fact of a node's state without entries: within budget from its numbers. -/
theorem fact_within {f : Fact} (h1 : numIn b f.term) (h2 : numIn b f.lastLogIndex)
    (h3 : numIn b f.lastLogTerm) (h4 : f.prevLogIndex = 0) (h5 : f.prevLogTerm = 0) (h6 : f.entries = [])
    (h7 : f.commit = 0) (h8 : numIn b f.index) : f.Within b := by
  refine ⟨⟨h1, h2, h3, ?_, ?_, ?_, ?_, h8⟩, ?_⟩
  · rw [h4]; exact numIn_zero b
  · rw [h5]; exact numIn_zero b
  · rw [h6]; exact logWithin_nil b
  · rw [h7]; exact numIn_zero b
  · rw [h4, h6]; simp

/-! ## The node actions -/

theorem becomeCandidate_within (hs : s.Within b) (k : Nat) : (s.becomeCandidate k).Within b := by
  unfold State.becomeCandidate; within_parts hs

theorem becomeFollower_within (hs : s.Within b) (k : Nat) : (s.becomeFollower k).Within b := by
  unfold State.becomeFollower; within_parts hs

theorem restart_within (hs : s.Within b) (k : Nat) : (s.restart k).Within b := by
  unfold State.restart
  within_parts hs
  · exact setAt_P hs.commitIndex (numIn_zero b)
  · exact setAt_P hs.lastApplied (length_in (snap_in hs k))

theorem timeoutNow_within (hs : s.Within b) {k : Nat} {s' : State} (h : s.timeoutNow k = some s') :
    s'.Within b := by
  unfold State.timeoutNow at h
  dsimp only at h
  split at h
  · cases h
  · cases h; within_parts hs

theorem msgs_add_within (hs : s.Within b) {f : Fact} (hf : f.Within (b + 1)) :
    ∀ g ∈ factsAdd s.msgs f, g.Within (b + 1) :=
  factsAdd_P (fun g hg => (hs.msgs g hg).mono (by omega)) hf

theorem msgs_add_len (hs : s.Within b) (f : Fact) : (factsAdd s.msgs f).length ≤ 2 * (b + 1) := by
  have := factsAdd_length s.msgs f; have := hs.msgs_len; omega

theorem sendPreVote_within (hs : s.Within b) {k : Nat} {s' : State} (h : s.sendPreVote k = some s') :
    s'.Within (b + 1) := by
  unfold State.sendPreVote at h
  split at h
  · cases h
  split at h
  · cases h
  cases h
  have hs1 := hs.mono (Nat.le_succ b)
  within_parts hs1
  · exact msgs_add_len hs _
  · refine msgs_add_within hs ?_
    unfold State.preVoteRequest
    exact fact_within ((ct_in hs k).succ) ((length_in (log_in hs k)).mono (by omega))
      ((lastTerm_in hs k).mono (by omega)) rfl rfl rfl rfl (numIn_zero _)

theorem sendTimeoutNow_within (hs : s.Within b) {k : Nat} {j : Str} {s' : State}
    (h : s.sendTimeoutNow k j = some s') : s'.Within (b + 1) := by
  unfold State.sendTimeoutNow at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  cases h
  have hs1 := hs.mono (Nat.le_succ b)
  within_parts hs1
  · exact msgs_add_len hs _
  · exact msgs_add_within hs
      (fact_within (numIn_zero _) (numIn_zero _) (numIn_zero _) rfl rfl rfl rfl (numIn_zero _))

theorem startElection_within (hs : s.Within b) {k : Nat} {s' : State} (h : s.startElection k = some s') :
    s'.Within (b + 1) := by
  unfold State.startElection at h
  split at h
  · cases h
  split at h
  · cases h
  cases h
  have hs1 := hs.mono (Nat.le_succ b)
  within_parts hs1
  · exact setAt_P hs1.currentTerm (ct_in hs k).succ
  · exact msgs_add_len hs _
  · refine msgs_add_within hs ?_
    unfold State.voteRequest
    exact fact_within ((ct_in hs k).succ) ((length_in (log_in hs k)).mono (by omega))
      ((lastTerm_in hs k).mono (by omega)) rfl rfl rfl rfl (numIn_zero _)

theorem adoptTerm_within (hs : s.Within b) {k : Nat} {t : Int} {s' : State}
    (h : s.adoptTerm k t = some s') : s'.Within b := by
  unfold State.adoptTerm at h
  split at h
  · cases h
  rename_i hgt
  dsimp only at h
  split at h
  · cases h
  rename_i hsome
  cases h
  have hsome' : ((List.range s.cfg.server.length).any
      (fun j => j != k && decide (s.currentTerm[j]! ≥ t))) = true := by
    revert hsome; cases ((List.range s.cfg.server.length).any
      (fun j => j != k && decide (s.currentTerm[j]! ≥ t))) <;> simp
  obtain ⟨j, -, hj⟩ := List.any_eq_true.1 hsome'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
  have hgt' : t > s.currentTerm[k]! := by simpa using hgt
  have hj' : t ≤ s.currentTerm[j]! := by simpa using hj.2
  have ht : numIn b t := by
    have h1 := ct_in hs k; have h2 := ct_in hs j; unfold numIn at h1 h2 ⊢; omega
  within_parts hs
  exact setAt_P hs.currentTerm ht

theorem setVoteFor_within (hs : s.Within b) {k : Nat} {c : Str} {s' : State}
    (h : s.setVoteFor k c = some s') : s'.Within b := by
  unfold State.setVoteFor at h
  split at h
  · cases h
  split at h
  · cases h
  cases h; within_parts hs

theorem setVoteTerm_within (hs : s.Within b) {k : Nat} {s' : State}
    (h : s.setVoteTerm k = some s') : s'.Within (b + 1) := by
  unfold State.setVoteTerm at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  cases h
  have hs1 := hs.mono (Nat.le_succ b)
  within_parts hs1
  · exact setAt_P hs1.voteTerm ((ct_in hs k).mono (by omega))
  · have := votesAdd_length s.votes { voter := s.name k, term := s.currentTerm[k]!, cand := s.voteFor[k]! }
    have := hs.votes_len; omega
  · exact votesAdd_P hs1.votes ((ct_in hs k).mono (by omega))

theorem becomeLeader_within (hs : s.Within b) {k : Nat} {s' : State}
    (h : s.becomeLeader k = some s') : s'.Within (b + 1) := by
  unfold State.becomeLeader at h
  split at h
  · cases h
  split at h
  · cases h
  cases h
  have hs1 := hs.mono (Nat.le_succ b)
  within_parts hs1
  · have := leadersAdd_length s.leaders { server := s.name k, term := s.currentTerm[k]! }
    have := hs.leaders_len; omega
  · exact leadersAdd_P hs1.leaders ((ct_in hs k).mono (by omega))
  · have := TermFn.with_length s.ledLog (s.currentTerm[k]!) (s.log[k]!)
    have := hs.ledLog_len; omega
  · exact TermFn.with_P _ _ _ hs1.ledLog ⟨(ct_in hs k).mono (by omega), (log_in hs k).mono (by omega)⟩

theorem leaderAppend_within (hs : s.Within b) {k : Nat} {es : List Entry} {s' : State}
    (he : entriesOk es) (h : s.leaderAppend k es = some s') : s'.Within (b + es.length + 1) := by
  unfold State.leaderAppend at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  cases h
  have hs1 := hs.mono (show b ≤ b + es.length + 1 by omega)
  have hl : logWithin (b + es.length + 1) (concat (s.log[k]!) es) :=
    (logWithin_concat (log_in hs k) (entriesOk_logWithin he (Nat.le_refl _))).mono (by omega)
  within_parts hs1
  · exact setAt_P hs1.log hl
  · have := TermFn.with_length s.ledLog (s.currentTerm[k]!) (concat (s.log[k]!) es)
    have := hs.ledLog_len; omega
  · exact TermFn.with_P _ _ _ hs1.ledLog ⟨(ct_in hs k).mono (by omega), hl⟩

theorem compactLog_within (hs : s.Within b) {k : Nat} {b0 : Int} {s' : State}
    (h : s.compactLog k b0 = some s') : s'.Within b := by
  unfold State.compactLog at h
  split at h
  · cases h
  rename_i h1
  split at h
  · cases h
  rename_i h2
  cases h
  have h1' : b0 > s.base[k]! := by simpa using h1
  have h2' : b0 ≤ (s.snap[k]!).length := by simpa using h2
  have hb : numIn b b0 := by
    have := base_in hs k; have := (snap_in hs k).1; unfold numIn numBound at *; omega
  within_parts hs
  exact setAt_P hs.base hb

/-- A fact of `msgs` is within budget. -/
theorem msgs_fact (hs : s.Within b) {m : Fact} (h : factsHas s.msgs m = true) : m.Within b :=
  hs.msgs m (factsHas_mem h)

theorem installSnapshot_within (hs : s.Within b) {k : Nat} {m : Fact} {s' : State}
    (h : s.installSnapshot k m = .ok (some s')) : s'.Within b := by
  unfold State.installSnapshot at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hm
  have hmf : factsHas s.msgs m = true := by
    revert hm; cases factsHas s.msgs m <;> simp
  have hw := msgs_fact hs hmf
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨x, -, h⟩ := bind_ok h
  split at h
  · cases h
  cases h
  within_parts hs
  · exact setAt_P hs.lastApplied (length_in hw.1.2.2.2.2.2.1)
  · exact setAt_P hs.snap hw.1.2.2.2.2.2.1

end WOps
end HraftCheck
end EtcdGrove
end Perennial

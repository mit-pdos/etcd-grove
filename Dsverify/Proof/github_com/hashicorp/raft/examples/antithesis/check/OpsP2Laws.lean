/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): pure laws for the proofs of the
binding's writes and `Boot` (helper "ops").
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.RaftActLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.OpsLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Tla.Binding

@[expose] public section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

namespace State.Bounded
variable {s : State}

theorem junk {k : Nat} (h : s.Bounded) (hw : s.Wf) (hk : k < s.cfg.server.length) :
    -2 ^ 62 < s.junk[k]! ∧ s.junk[k]! < 2 ^ 62 := by
  obtain ⟨b, hb, hW⟩ := h
  exact numIn.lt hb (hW.junk _ (getElem!_mem (by rw [hw.len_junk]; exact hk)))

end State.Bounded

/-! ## The actions keep the configuration (`Remember`'s premise `ns.cfg = s.cfg`) -/


theorem State.startElection_cfg {s ns : State} {k : Nat} (h : s.startElection k = some ns) : ns.cfg = s.cfg := by
  unfold State.startElection at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h | (injection h with h; subst h; rfl)
theorem State.adoptTerm_cfg {s ns : State} {k : Nat} {t : Int} (h : s.adoptTerm k t = some ns) : ns.cfg = s.cfg := by
  unfold State.adoptTerm at h
  simp only at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h | (injection h with h; subst h; rfl)
theorem State.setVoteTerm_cfg {s ns : State} {k : Nat} (h : s.setVoteTerm k = some ns) : ns.cfg = s.cfg := by
  unfold State.setVoteTerm at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h | (injection h with h; subst h; rfl)
theorem State.setVoteFor_cfg {s ns : State} {k : Nat} {c : Str} (h : s.setVoteFor k c = some ns) : ns.cfg = s.cfg := by
  unfold State.setVoteFor at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h | (injection h with h; subst h; rfl)
theorem State.leaderAppend_cfg {s ns : State} {k : Nat} {es : List Entry} (h : s.leaderAppend k es = some ns) : ns.cfg = s.cfg := by
  unfold State.leaderAppend at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h | (injection h with h; subst h; rfl)
theorem State.compactLog_cfg {s ns : State} {k : Nat} {b : Int} (h : s.compactLog k b = some ns) : ns.cfg = s.cfg := by
  unfold State.compactLog at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h | (injection h with h; subst h; rfl)
theorem State.setVoteForValue_cfg {s ns : State} {k : Nat} {v : Scalar}
    (h : s.setVoteForValue k v = .ok (some ns)) : ns.cfg = s.cfg := by
  unfold State.setVoteForValue at h
  split at h
  · simp only [ok_bind, pure_ok] at h
    repeat' split at h
    all_goals first | cases h | simp [evalError, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at h
  · simp only [pure_ok, Except.ok.injEq] at h; exact State.setVoteFor_cfg h

theorem State.remember_cfg (s ns : State) (k : Nat) (u : Undo) : (s.remember ns k u).cfg = ns.cfg := rfl
theorem State.restart_cfg (s : State) (k : Nat) : (s.restart k).cfg = s.cfg := rfl
theorem State.restartAs_cfg (s : State) (k : Nat) (u : Undo) (l : List Entry) : (s.restartAs k u l).cfg = s.cfg := by
  unfold State.restartAs; split <;> rfl

end HraftCheck
end EtcdGrove
end Perennial

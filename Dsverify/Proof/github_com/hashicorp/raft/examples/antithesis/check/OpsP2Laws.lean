/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): pure laws for the proofs of the
binding's writes and `Boot` (helper "ops").
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.RaftActLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.OpsLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Tla.Binding
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.SpecVocab
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.Laws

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

/-! ## `Matching` -/

/-- `Matching`'s predicate at position `i` (0-based, Go's `k = i + 1`). -/
def matchP (a b : List Entry) (i : Nat) : Bool :=
  if (a[i]!).term == (b[i]!).term then
    a[i]! == b[i]! && !(i > 0 && (a[i - 1]!).term != (b[i - 1]!).term)
  else true

theorem matching_eq (a b : List Entry) : matching a b = (List.range (min a.length b.length)).all (matchP a b) := rfl

theorem range_all_succ (f : Nat → Bool) (i : Nat) :
    (List.range (i + 1)).all f = ((List.range i).all f && f i) := by
  rw [List.range_succ, List.all_append]; simp

theorem matching_false {a b : List Entry} {i : Nat} (hi : i < min a.length b.length) (h : matchP a b i = false) :
    matching a b = false := by
  rw [matching_eq, Bool.eq_false_iff]; intro hall
  rw [List.all_eq_true] at hall
  have := hall i (List.mem_range.2 hi); rw [h] at this; cases this

/-! ## `SnapFacts` -/

/-- `SnapFacts`' predicate (B 60-62), as `State.snapFacts` evaluates it. -/
def snapFactsPred (n src : Str) (q : Req) (m : Fact) : EvalM Bool :=
  andM (pure (installable m && m.src == src && m.dst == n)) <|
    andM (do pure (m.term == (← q.term_))) <|
    andM (do pure ((m.entries.length : Int) == (← q.index_)))
      (do pure (m.commit == (← q.index_)))

/-- `filterM`'s step. -/
def filterStep {α : Type} (f : α → EvalM Bool) (out : List α) (x : α) : EvalM (List α) := do
  if (← f x) then pure (out ++ [x]) else pure out

theorem snapFacts_eq (s : State) (n src : Str) (q : Req) :
    s.snapFacts n src q = s.msgs.foldlM (filterStep (snapFactsPred n src q)) [] := rfl

theorem foldlM_cons_ok {α β : Type} {f : β → α → EvalM β} {b : β} {x : α} {xs : List α} {r : β}
    (h : (x :: xs).foldlM f b = .ok r) : ∃ b', f b x = .ok b' ∧ xs.foldlM f b' = .ok r := by
  rw [List.foldlM_cons] at h; exact bind_ok h

theorem filterStep_ok {α : Type} {f : α → EvalM Bool} {pre pre' : List α} {x : α}
    (h : filterStep f pre x = .ok pre') : ∃ b, f x = .ok b ∧ pre' = if b then pre ++ [x] else pre := by
  unfold filterStep at h
  obtain ⟨b, hb, h⟩ := bind_ok h
  refine ⟨b, hb, ?_⟩
  cases b <;> simp at h <;> exact h.symm

theorem State.BoundedFor.nums {s : State} {ev : Event} (h : s.BoundedFor ev) : ev.NumsOk := by
  obtain ⟨_, _, he, _⟩ := h; exact he

theorem bigOk_of_numOk {x : Int} (h : numOk x) : bigOk x := by
  unfold numOk numBound at h; unfold bigOk; omega

open Iris Iris.BI Iris.ProofMode

section iris
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]



/-- A state's `CommitIndex` and its shape, from its fields. -/
theorem stateFields_commitIndex (g : G.State) (s : State) :
    stateFields (GF := GF) g s ⊢ intsRO g.CommitIndex' s.commitIndex ∗ ⌜s.Wf⌝ := by
  iintro #Hf
  iNamed Hf
  iframe HCommitIndex
  ipureintro; exact HWf

end iris

theorem State.seeCommit_cfg {s ns ns' : State} {k : Nat} {c : Int}
    (h : s.seeCommit ns k c = .ok (some ns')) : ns'.cfg = ns.cfg := by
  unfold State.seeCommit at h
  repeat' (first | split at h | (obtain ⟨_, _, h⟩ := bind_ok h))
  all_goals first | (cases h; rfl) | cases h | (injection h with h; injection h with h; subst h; rfl) | (simp at h) | skip


end HraftCheck
end EtcdGrove
end Perennial

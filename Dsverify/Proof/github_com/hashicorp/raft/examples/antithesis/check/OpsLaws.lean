/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): pure laws for the proofs of the
operations of `types.go`, `event.go` and `state.go` (helper "ops"): the Lean transcription's
operations against the Go's loops and comparisons.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Rep
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws

@[expose] public section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]

/-- Two Go entries holding `x`, `y` are equal field by field exactly when `x = y`. -/
theorem entryRel_fields_iff {e f : G.Entry} {x y : Entry} (hx : entryRel e x) (hy : entryRel f y) :
    x = y ↔ (e.Term' = f.Term' ∧ e.Type' = f.Type' ∧ e.Value' = f.Value') := by
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨k1, k2, k3⟩ := hy
  rw [sint_eq_iff]
  cases x; cases y
  simp only [Entry.mk.injEq] at *
  rw [h1, k1, h2, k2, h3, k3]

/-- `EntriesEqual`'s early `false`: the sequences differ at `n`. -/
theorem entriesEqual_false_of {a b : List Entry} {n : Nat} (hn : n < a.length) (hnb : n < b.length)
    (hne : a[n] ≠ b[n]) : entriesEqual a b = false := by
  unfold entriesEqual
  split
  · rfl
  · rw [Bool.eq_false_iff]
    intro h
    have : a = b := by simpa using h
    subst this
    exact hne rfl

/-- `EntriesEqual`'s `false` on lengths. -/
theorem entriesEqual_false_len {a b : List Entry} (h : a.length ≠ b.length) : entriesEqual a b = false := by
  unfold entriesEqual; rw [ite_eq_left_of_eq_true _ _ (eq_true h)]

/-- `EntriesEqual`'s `true`. -/
theorem entriesEqual_true {a b : List Entry} (h : a = b) : entriesEqual a b = true := by
  subst h; unfold entriesEqual; simp

/-- Related lists relate their elements at the same index. -/
theorem forall₂_get? {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ {i : Nat} {e : α} {x : β},
      l1[i]? = some e → l2[i]? = some x → R e x
  | _, _, .nil, _, _, _, h1, _ => by simp at h1
  | _, _, .cons hr ht, i, e, x, h1, h2 => by
    cases i with
    | zero => simp at h1 h2; subst h1; subst h2; exact hr
    | succ i => simp at h1 h2; exact forall₂_get? ht h1 h2

/-- One more element of equal prefixes. -/
theorem take_succ_eq {α : Type} {a b : List α} {n : Nat} (hn : n < a.length) (hnb : n < b.length)
    (ht : a.take n = b.take n) (he : a[n] = b[n]) : a.take (n + 1) = b.take (n + 1) := by
  rw [List.take_add_one, List.take_add_one, ht, List.getElem?_eq_getElem hn, List.getElem?_eq_getElem hnb, he]

/-- `votesHas` is `contains`. -/
theorem votesHas_eq (s : List VoteRec) (v : VoteRec) : votesHas s v = s.contains v := by
  unfold votesHas; induction s with
  | nil => rfl
  | cons a t ih =>
    simp only [List.any_cons, List.contains_cons, ih]
    rw [show (a == v) = (v == a) from Bool.eq_iff_iff.2 (by simp only [beq_iff_eq]; exact eq_comm)]

theorem votesAdd_eq (s : List VoteRec) (v : VoteRec) :
    votesAdd s v = if s.contains v then s else s ++ [v] := by
  unfold votesAdd; rw [votesHas_eq]

theorem votesMinus_eq (s t : List VoteRec) : votesMinus s t = s.filter (fun x => !t.contains x) := by
  unfold votesMinus; simp only [votesHas_eq]

theorem leadersHas_eq (s : List LeaderRec) (v : LeaderRec) : leadersHas s v = s.contains v := by
  unfold leadersHas; induction s with
  | nil => rfl
  | cons a t ih =>
    simp only [List.any_cons, List.contains_cons, ih]
    rw [show (a == v) = (v == a) from Bool.eq_iff_iff.2 (by simp only [beq_iff_eq]; exact eq_comm)]

theorem leadersAdd_eq (s : List LeaderRec) (v : LeaderRec) :
    leadersAdd s v = if s.contains v then s else s ++ [v] := by
  unfold leadersAdd; rw [leadersHas_eq]

/-- `compareEntries`' loop, one entry further. -/
theorem compareEntriesAux_drop (a b : List Entry) (n : Nat) (x y : Entry) (ha : a[n]? = some x)
    (hb : b[n]? = some y) :
    compareEntriesAux (a.drop n) (b.drop n) =
      (if cmpInt x.term y.term ≠ 0 then cmpInt x.term y.term else
       if cmpStr x.type y.type ≠ 0 then cmpStr x.type y.type else
       if cmpStr x.value y.value ≠ 0 then cmpStr x.value y.value else
       compareEntriesAux (a.drop (n + 1)) (b.drop (n + 1))) := by
  have ha' : n < a.length := (List.getElem?_eq_some_iff.1 ha).1
  have hb' : n < b.length := (List.getElem?_eq_some_iff.1 hb).1
  rw [List.drop_eq_getElem_cons ha', List.drop_eq_getElem_cons hb']
  rw [List.getElem?_eq_getElem ha'] at ha
  rw [List.getElem?_eq_getElem hb'] at hb
  cases ha; cases hb
  rfl

/-- `Fact.Equal`'s conjuncts, field by field on the Go facts holding `a`, `b`. -/
theorem Fact_equal_iff {ga gb : G.Fact} {a b : Fact} (ha : factRel ga a) (hb : factRel gb b) :
    a.equal b = true ↔ (ga.Type' = gb.Type' ∧ ga.Src' = gb.Src' ∧ ga.Dst' = gb.Dst' ∧
      ga.Term' = gb.Term' ∧ ga.LastLogIndex' = gb.LastLogIndex' ∧ ga.LastLogTerm' = gb.LastLogTerm' ∧
      ga.PrevLogIndex' = gb.PrevLogIndex' ∧ ga.PrevLogTerm' = gb.PrevLogTerm' ∧
      ga.Commit' = gb.Commit' ∧ ga.Index' = gb.Index' ∧ entriesEqual a.entries b.entries = true) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := hb
  simp only [sint_eq_iff ga.Term', sint_eq_iff ga.LastLogIndex', sint_eq_iff ga.LastLogTerm',
    sint_eq_iff ga.PrevLogIndex', sint_eq_iff ga.PrevLogTerm', sint_eq_iff ga.Commit', sint_eq_iff ga.Index',
    a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]
  unfold Fact.equal
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- `Bump` past items that do not match. -/
theorem bump_append_left (l r : List DoneItem) (m : Fact) (d : Int)
    (h : l.any (fun p => p.m.equal m) = false) : bump (l ++ r) m d = l ++ bump r m d := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    simp only [List.cons_append, bump, h.1, Bool.false_eq_true, ↓reduceIte, ih h.2]

/-- `Bump` at the first match. -/
theorem bump_cons_match (x : DoneItem) (r : List DoneItem) (m : Fact) (d : Int) (h : x.m.equal m = true) :
    bump (x :: r) m d = { m := x.m, c := x.c + d } :: r := by
  simp only [bump, h, ↓reduceIte]

end laws

end HraftCheck
end EtcdGrove
end Perennial

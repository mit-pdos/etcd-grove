/-
Lean-first (no Rocq counterpart). #68 H1 P3 (2026-11-29): how the transcription's list operations
move the budget (pure, namespace `WOps`, for the budget laws `Within/<Name>.lean`): what an element
of `setAt`, `factsAdd`, `factsMinus`, `TermFn.with`, `bump`, `subSeq`, ... is, and how much longer
the result is.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.Set
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Perennial
namespace EtcdGrove
namespace HraftCheck
namespace WOps

/-! ## Elements -/

/-- `l[k]!` has a property every element and the default have (no bound on `k` needed). -/
theorem getElem!_P {α : Type} [Inhabited α] {P : α → Prop} {l : List α} (k : Nat)
    (hl : ∀ y ∈ l, P y) (hd : P default) : P l[k]! := by
  by_cases hk : k < l.length
  · exact hl _ (getElem!_mem hk)
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact hd

theorem setAt_P {α : Type} {P : α → Prop} {l : List α} {k : Int} {v : α}
    (hl : ∀ y ∈ l, P y) (hv : P v) : ∀ y ∈ setAt l k v, P y := by
  unfold setAt; split
  · exact hl
  · exact forall_mem_set hl hv

theorem setAt_length {α : Type} (l : List α) (k : Int) (v : α) : (setAt l k v).length = l.length := by
  unfold setAt; split <;> simp

theorem numIn_zero (b : Nat) : numIn b 0 := by unfold numIn numBound; omega

theorem logWithin_nil (b : Nat) : logWithin b [] := ⟨by simp, by simp⟩

/-! ## Facts, votes, leaders -/

theorem entriesEqual_eq {a b : List Entry} (h : entriesEqual a b = true) : a = b := by
  unfold entriesEqual at h; split at h
  · cases h
  · simpa using h

theorem Fact.equal_eq {f g : Fact} (h : f.equal g = true) : f = g := by
  unfold Fact.equal at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  have := entriesEqual_eq h11
  cases f; cases g; simp_all

/-- A fact `factsHas` finds is one of the list's. -/
theorem factsHas_mem {s : List Fact} {f : Fact} (h : factsHas s f = true) : f ∈ s := by
  unfold factsHas at h
  obtain ⟨g, hg, he⟩ := List.any_eq_true.1 h
  exact Fact.equal_eq he ▸ hg

theorem factsAdd_P {P : Fact → Prop} {s : List Fact} {f : Fact} (hs : ∀ g ∈ s, P g) (hf : P f) :
    ∀ g ∈ factsAdd s f, P g := by
  unfold factsAdd; split
  · exact hs
  · intro g hg; simp at hg; rcases hg with hg | hg; exact hs g hg; exact hg ▸ hf

theorem factsAdd_length (s : List Fact) (f : Fact) : (factsAdd s f).length ≤ s.length + 1 := by
  unfold factsAdd; split <;> simp

theorem factsMinus_P {P : Fact → Prop} {s t : List Fact} (hs : ∀ g ∈ s, P g) :
    ∀ g ∈ factsMinus s t, P g := fun g hg => hs g ((List.mem_filter.1 hg).1)

theorem factsMinus_length (s t : List Fact) : (factsMinus s t).length ≤ s.length :=
  List.length_filter_le _ _

theorem votesAdd_P {P : VoteRec → Prop} {s : List VoteRec} {v : VoteRec} (hs : ∀ g ∈ s, P g) (hv : P v) :
    ∀ g ∈ votesAdd s v, P g := by
  unfold votesAdd; split
  · exact hs
  · intro g hg; simp at hg; rcases hg with hg | hg; exact hs g hg; exact hg ▸ hv

theorem votesAdd_length (s : List VoteRec) (v : VoteRec) : (votesAdd s v).length ≤ s.length + 1 := by
  unfold votesAdd; split <;> simp

theorem votesMinus_P {P : VoteRec → Prop} {s t : List VoteRec} (hs : ∀ g ∈ s, P g) :
    ∀ g ∈ votesMinus s t, P g := fun g hg => hs g ((List.mem_filter.1 hg).1)

theorem votesMinus_length (s t : List VoteRec) : (votesMinus s t).length ≤ s.length :=
  List.length_filter_le _ _

theorem leadersAdd_P {P : LeaderRec → Prop} {s : List LeaderRec} {v : LeaderRec} (hs : ∀ g ∈ s, P g)
    (hv : P v) : ∀ g ∈ leadersAdd s v, P g := by
  unfold leadersAdd; split
  · exact hs
  · intro g hg; simp at hg; rcases hg with hg | hg; exact hs g hg; exact hg ▸ hv

theorem leadersAdd_length (s : List LeaderRec) (v : LeaderRec) : (leadersAdd s v).length ≤ s.length + 1 := by
  unfold leadersAdd; split <;> simp

/-! ## Functions on terms, `done` -/

theorem TermFn.with_P {α : Type} {P : Int × α → Prop} (f : TermFn α) (t : Int) (v : α)
    (hf : ∀ p ∈ f, P p) (hv : P (t, v)) : ∀ p ∈ f.with t v, P p := by
  induction f with
  | nil => intro p hp; simp [TermFn.with] at hp; exact hp ▸ hv
  | cons q qs ih =>
    intro p hp
    simp only [TermFn.with] at hp
    split at hp
    · simp at hp; rcases hp with hp | hp
      · exact hp ▸ hv
      · split at hp
        · exact hf p (List.mem_cons_of_mem _ hp)
        · simp at hp; rcases hp with hp | hp
          · exact hp ▸ hf q List.mem_cons_self
          · exact hf p (List.mem_cons_of_mem _ hp)
    · simp at hp; rcases hp with hp | hp
      · exact hp ▸ hf q List.mem_cons_self
      · exact ih (fun p hp => hf p (List.mem_cons_of_mem _ hp)) p hp

theorem TermFn.with_length {α : Type} (f : TermFn α) (t : Int) (v : α) :
    (f.with t v).length ≤ f.length + 1 := by
  induction f with
  | nil => simp [TermFn.with]
  | cons q qs ih =>
    simp only [TermFn.with]; split
    · split <;> simp
    · simpa using ih

/-- The value `TermFn.get` returns is one of the function's. -/
theorem TermFn.get_mem {α : Type} {f : TermFn α} {t : Int} {v : α} (h : f.get t = .ok v) :
    ∃ p ∈ f, p.2 = v := by
  unfold TermFn.get at h
  split at h
  · rename_i p hp; cases h; exact ⟨p, List.mem_of_find?_eq_some hp, rfl⟩
  · simp [evalError] at h

theorem count_P {P : Int → Prop} {f : List DoneItem} {m : Fact} (hf : ∀ it ∈ f, P it.c) (h0 : P 0) :
    P (count f m) := by
  unfold count; split
  · rename_i p hp; exact hf p (List.mem_of_find?_eq_some hp)
  · exact h0

/-- `bump`'s points: `f`'s, a point of `f` with its count moved by `d`, or `(m, d)`. -/
theorem bump_P {P : DoneItem → Prop} (f : List DoneItem) (m : Fact) (d : Int)
    (hf : ∀ it ∈ f, P it) (hb : ∀ it ∈ f, P { m := it.m, c := it.c + d }) (hn : P { m := m, c := d }) :
    ∀ it ∈ bump f m d, P it := by
  induction f with
  | nil => intro it hit; simp [bump] at hit; exact hit ▸ hn
  | cons q qs ih =>
    intro it hit
    simp only [bump] at hit
    split at hit
    · simp at hit; rcases hit with hit | hit
      · exact hit ▸ hb q List.mem_cons_self
      · exact hf it (List.mem_cons_of_mem _ hit)
    · simp at hit; rcases hit with hit | hit
      · exact hit ▸ hf q List.mem_cons_self
      · exact ih (fun p hp => hf p (List.mem_cons_of_mem _ hp))
          (fun p hp => hb p (List.mem_cons_of_mem _ hp)) it hit

theorem bump_length (f : List DoneItem) (m : Fact) (d : Int) : (bump f m d).length ≤ f.length + 1 := by
  induction f with
  | nil => simp [bump]
  | cons q qs ih => simp only [bump]; split <;> simpa using ih

/-! ## Sets -/

theorem setAdd_length (s : SSet) (x : Str) : (setAdd s x).length ≤ s.length + 1 := by
  unfold setAdd; dsimp only; split
  · omega
  · simp; omega

theorem setRemove_length (s : SSet) (x : Str) : (setRemove s x).length ≤ s.length := by
  unfold setRemove; split
  · exact Nat.le_refl _
  · exact List.length_filter_le _ _

/-! ## Logs -/

theorem subSeq_sub {s r : List Entry} {m n : Int} (h : subSeq s m n = .ok r) :
    r.length ≤ s.length ∧ ∀ e ∈ r, e ∈ s := by
  unfold subSeq at h
  split at h
  · cases h; simp
  · split at h
    · simp [evalError] at h
    · cases h
      refine ⟨by simp only [List.length_take, List.length_drop]; omega, fun e he => ?_⟩
      exact List.mem_of_mem_drop (List.mem_of_mem_take he)

theorem logWithin_subSeq {b : Nat} {s r : List Entry} {m n : Int} (hs : logWithin b s)
    (h : subSeq s m n = .ok r) : logWithin b r :=
  ⟨Nat.le_trans (subSeq_sub h).1 hs.1, fun e he => hs.2 e ((subSeq_sub h).2 e he)⟩

/-- `subSeq s 1 n` holds at most `n` entries. -/
theorem subSeq_length_le {s r : List Entry} {m n : Int} (h : subSeq s m n = .ok r) :
    (r.length : Int) ≤ max 0 (n - m + 1) := by
  unfold subSeq at h
  split at h
  · cases h; simp only [List.length_nil]; omega
  · split at h
    · simp [evalError] at h
    · cases h; simp; omega

theorem logWithin_concat {b c : Nat} {l l' : List Entry} (h1 : logWithin b l) (h2 : logWithin c l')
    : logWithin (b + c) (concat l l') := by
  refine ⟨by simp [concat]; have := h1.1; have := h2.1; omega, fun e he => ?_⟩
  simp [concat] at he
  rcases he with he | he
  · exact (h1.2 e he).mono (by omega)
  · exact (h2.2 e he).mono (by omega)

theorem logWithin_of_le {b : Nat} {l : List Entry} (hl : l.length ≤ b) (he : ∀ e ∈ l, numIn b e.term) :
    logWithin b l := ⟨hl, he⟩

theorem effLog_P {P : List Entry → Prop} {l sn : List Entry} (b : Int) (h1 : P l) (h2 : P sn) :
    P (effLog l sn b) := by
  unfold effLog; split
  · exact h2
  · exact h1

/-- The stream's entries are within the state's budget after the report. -/
theorem entriesOk_logWithin {b : Nat} {es : List Entry} (h : entriesOk es) (hl : es.length ≤ b) :
    logWithin b es := ⟨hl, fun e he => numIn_of_numOk b (h e he)⟩

end WOps
end HraftCheck
end EtcdGrove
end Perennial

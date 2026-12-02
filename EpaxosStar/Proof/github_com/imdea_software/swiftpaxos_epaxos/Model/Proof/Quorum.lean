/-
Quorum counting (notes/epaxos-optimized-quorum-plan.md §11.4, rows `fastSeen`, `chosenSafe`,
`waitingExcludesFast`): two duplicate-free lists of replicas `< n` share at least
`|A| + |B| - n` members (`inter_count`), and the replicas a quorum argument counts are `< n`:
every event's replica and every message's sender (`ActInv`, only replicas `< n` step).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Valid

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

/-! ## Counting -/

theorem filter_len_split {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun a => !p a)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases h : p a <;> simp [h] <;> omega

theorem filter_len_mono {α : Type} {p q : α → Bool} (l : List α)
    (h : ∀ a ∈ l, p a = true → q a = true) : (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a t ih =>
    have ih' := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    cases hp : p a <;> cases hq : q a <;> simp [hp, hq] <;> try omega
    have := h a (List.mem_cons_self ..) hp
    rw [hq] at this; cases this

/-- **Quorum intersection**: two duplicate-free lists of numbers below `n` have at least
`|A| + |B| - n` members of `A` in `B`. -/
theorem inter_count {n : Nat} {A B : List Nat} (hA : A.Nodup) (hB : B.Nodup)
    (hAn : ∀ a ∈ A, a < n) (hBn : ∀ b ∈ B, b < n) :
    A.length + B.length ≤ (A.filter (fun a => decide (a ∈ B))).length + n := by
  have h1 := filter_len_split (fun a => decide (a ∈ B)) A
  have h2 : ((A.filter (fun a => !decide (a ∈ B))) ++ B).Nodup := by
    refine List.nodup_append.mpr ⟨(List.filter_sublist).nodup hA, hB, fun a ha b hb hab => ?_⟩
    subst hab
    simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at ha
    exact ha.2 hb
  have h3 : ((A.filter (fun a => !decide (a ∈ B))) ++ B) ⊆ List.range n := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact List.mem_range.mpr (hAn a (List.mem_filter.mp ha).1)
    · exact List.mem_range.mpr (hBn a ha)
  have h4 := h2.length_le_of_subset h3
  simp only [List.length_append, List.length_range] at h4
  omega

/-! ## Who acts: replicas below `n` -/

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

/-- Every event's replica and every message's sender is below `n`. -/
structure ActInv (S : Sys C) : Prop where
  ev : ∀ p e, (p, e) ∈ S.evs → p < nR
  sent : ∀ fr to m, (fr, to, m) ∈ S.sent → fr < nR

theorem ActInv.apply {S T : Sys C} (hI : ActInv S) (hT : T.sent = S.sent) (hTe : T.evs = S.evs)
    {i : Nat} (hi : i < nR) (σ : RState C) (os : List (Out C)) : ActInv (T.apply i σ os) := by
  refine ⟨fun p e h => ?_, fun fr to m h => ?_⟩
  · rcases mem_apply_evs.mp h with h | ⟨rfl, -⟩
    · rw [hTe] at h; exact hI.ev p e h
    · exact hi
  · rcases mem_apply_sent.mp h with h | ⟨rfl, -⟩
    · rw [hT] at h; exact hI.sent fr to m h
    · exact hi

theorem actInv_reachable : ∀ S : Sys C, Reachable S → ActInv S := by
  apply reachable_induction
  · intro t; exact ⟨fun _ _ h => by simp [Sys.init] at h, fun _ _ _ h => by simp [Sys.init] at h⟩
  · intro S S' _ hI hs
    cases hs with
    | propose i _ _ hi _ _ => exact hI.apply rfl rfl hi _ _
    | deliver fr to _ _ _ hto _ =>
      exact hI.apply (T := ({ S with net := upd S.net fr (upd (S.net fr) to _) } : Sys C))
        rfl rfl hto _ _
    | lose => exact ⟨hI.ev, hI.sent⟩
    | recover i _ _ hi _ _ => exact hI.apply rfl rfl hi _ _
    | beLeader => exact ⟨hI.ev, hI.sent⟩

/-- An event's replica is below `n`. -/
theorem ev_replica_lt {S : Sys C} (hR : Reachable S) {p : Nat} {e : Ev C} (h : (p, e) ∈ S.evs) :
    p < nR :=
  (actInv_reachable S hR).ev p e h

/-- A message's sender is below `n`. -/
theorem sender_lt {S : Sys C} (hR : Reachable S) {fr to : Nat} {m : Msg C}
    (h : (fr, to, m) ∈ S.sent) : fr < nR :=
  (actInv_reachable S hR).sent fr to m h

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

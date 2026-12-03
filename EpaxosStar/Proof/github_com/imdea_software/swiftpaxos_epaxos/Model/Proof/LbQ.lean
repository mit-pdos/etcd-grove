/-
A-lb past l. 57 (notes/epaxos-optimized-quorum-plan.md §11.2), the part that is not inductive: **no
value is slowChosen below the recovery ballot** of a quorum that reaches l. 57. With
`recQuorum S Q x β ∧ reaches57 Q x`, a slow quorum at `b < β` meets `Q`'s acceptors (`2(n - f) > n`,
every replica that logs or sends is `< n`: `LowInv`) at `q`, whose `accepted x b v` event before its
answer at `β` makes its reply decided with `b ≤ vballot` (A-rok 2); and a decided reply in `Q` makes
`decidedAtMax Q` true: it is at `Q`'s maximal `abal`, or a reply above it at `abal > 0` is decided
(A-rok 5), which l. 53-55 not firing (`reaches57`) excludes.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.LbCnt

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

namespace LbQ

/-! ## Only replicas below `n` log or send -/

/-- Every event's replica and every message's sender is below `n`. -/
def LowInv (S : Sys C) : Prop :=
  (∀ p e, (p, e) ∈ S.evs → p < nR) ∧ ∀ fr to m, (fr, to, m) ∈ S.sent → fr < nR

theorem LowInv.apply {S S1 : Sys C} (hI : LowInv S) (hevs : S1.evs = S.evs)
    (hsent : S1.sent = S.sent) (i : Nat) (hi : i < nR) (σ : RState C) (os : List (Out C)) :
    LowInv (S1.apply i σ os) := by
  refine ⟨fun p e h => ?_, fun fr to m h => ?_⟩
  · rcases mem_apply_evs.mp h with h | ⟨rfl, -⟩
    · rw [hevs] at h; exact hI.1 p e h
    · exact hi
  · rcases One.apply_sent_mem.mp h with h | ⟨rfl, -⟩
    · rw [hsent] at h; exact hI.2 fr to m h
    · exact hi

theorem lowInv_step {S S' : Sys C} (hI : LowInv S) (hs : Step S S') : LowInv S' := by
  cases hs with
  | propose i alive props hi _ _ => exact hI.apply rfl rfl i hi _ _
  | deliver fr to alive m rest hto _ =>
    exact LowInv.apply (S1 := { S with net := upd S.net fr (upd (S.net fr) to rest) }) hI rfl rfl
      to hto _ _
  | lose fr to m rest _ => exact hI
  | recover i alive x hi _ _ => exact hI.apply rfl rfl i hi _ _
  | beLeader i _ => exact hI

theorem lowInv_init (t : Bool) : LowInv (Sys.init (C := C) t) :=
  ⟨fun _ _ h => by simp [Sys.init] at h, fun _ _ _ h => by simp [Sys.init] at h⟩

theorem lowInv_reachable : ∀ S : Sys C, Reachable S → LowInv S :=
  reachable_induction _ lowInv_init (fun _ _ _ hI hs => lowInv_step hI hs)

/-! ## Quorum intersection -/

/-- Two duplicate-free lists of replicas below `n` with more than `n` members together meet. -/
theorem quorum_meet (A B : List Nat) (hA : A.Nodup) (hB : B.Nodup) (hAn : ∀ a ∈ A, a < nR)
    (hBn : ∀ b ∈ B, b < nR) (hlen : nR < A.length + B.length) : ∃ a ∈ A, a ∈ B := by
  refine Classical.byContradiction (fun hno => ?_)
  have hd : (A ++ B).Nodup := List.nodup_append.mpr ⟨hA, hB, fun a ha b hb hab => by
    subst hab; exact hno ⟨a, ha, hb⟩⟩
  have hsub : A ++ B ⊆ List.range nR := fun a ha => by
    rcases List.mem_append.mp ha with h | h
    · exact List.mem_range.mpr (hAn a h)
    · exact List.mem_range.mpr (hBn a h)
  have := hd.length_le_of_subset hsub
  rw [List.length_append, List.length_range] at this
  omega

/-! ## The maximal `abal` -/

theorem abal_nonneg (v : Int) : 0 ≤ abal v := by
  unfold abal; split <;> omega

theorem fmax_ge_init (Q : List (PrepareReply C)) (b0 : Int) :
    b0 ≤ Q.foldl (fun b e => max b (abal e.vballot)) b0 := by
  induction Q generalizing b0 with
  | nil => exact Int.le_refl _
  | cons a Q ih =>
    simp only [List.foldl_cons]
    have := ih (max b0 (abal a.vballot))
    omega

theorem fmax_ge {Q : List (PrepareReply C)} (b0 : Int) {e : PrepareReply C} (he : e ∈ Q) :
    abal e.vballot ≤ Q.foldl (fun b e => max b (abal e.vballot)) b0 := by
  induction Q generalizing b0 with
  | nil => cases he
  | cons a Q ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp he with rfl | he
    · have := fmax_ge_init Q (max b0 (abal e.vballot))
      omega
    · exact ih _ he

theorem fmax_cases (Q : List (PrepareReply C)) (b0 : Int) :
    Q.foldl (fun b e => max b (abal e.vballot)) b0 = b0 ∨
      ∃ e ∈ Q, abal e.vballot = Q.foldl (fun b e => max b (abal e.vballot)) b0 := by
  induction Q generalizing b0 with
  | nil => exact Or.inl rfl
  | cons a Q ih =>
    simp only [List.foldl_cons]
    rcases ih (max b0 (abal a.vballot)) with h | ⟨e, he, h⟩
    · rw [h]
      rcases Int.le_total b0 (abal a.vballot) with hle | hle
      · exact Or.inr ⟨a, List.mem_cons_self .., by omega⟩
      · exact Or.inl (by omega)
    · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, h⟩

/-- A reply of `Q` at status ≥ ACCEPTED and at `Q`'s maximal `abal` makes `decidedAtMax Q`. -/
theorem decidedAtMax_of {Q : List (PrepareReply C)} {e : PrepareReply C} (he : e ∈ Q)
    (hs : stACCEPTED ≤ e.status) (hm : abal e.vballot = bmaxOf Q) : decidedAtMax Q = true := by
  unfold decidedAtMax
  rw [List.any_eq_true]
  refine ⟨e, List.mem_filter.mpr ⟨he, by simp [hm]⟩, ?_⟩
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  unfold stACCEPTED at hs; unfold stCOMMITTED stACCEPTED; omega

/-- A reply of a recovery quorum at status ≥ ACCEPTED makes `decidedAtMax Q`. -/
theorem decided_in_quorum {S : Sys C} (hR : Reachable S) {Q : List (PrepareReply C)}
    (hQ : ∀ m ∈ Q, recReply S m) {e : PrepareReply C} (he : e ∈ Q)
    (hs : stACCEPTED ≤ e.status) : decidedAtMax Q = true := by
  have hle : abal e.vballot ≤ bmaxOf Q := fmax_ge 0 he
  have h0 := abal_nonneg e.vballot
  rcases fmax_cases Q 0 with h | ⟨e', he', heq⟩
  · exact decidedAtMax_of he hs (by unfold bmaxOf at hle ⊢; omega)
  · rcases Int.lt_or_le 0 (abal e'.vballot) with hp | hp
    · exact decidedAtMax_of he' (rok5_reachable S hR e' (hQ e' he') hp) heq
    · exact decidedAtMax_of he hs (by unfold bmaxOf at hle ⊢; omega)

end LbQ

open LbQ in
/-- **No value is slowChosen below a recovery ballot reaching l. 57** (§11.2, A-lb past l. 57): if a
recovery quorum `Q` for `x` at `β` reaches l. 57 (none of its replies decided at the maximal ballot,
the initial coordinator not in it), then no value is `slowChosen` for `x` at a ballot `b < β`. -/
theorem noSlowBelow_reachable (S : Sys C) (hR : Reachable S) (Q : List (PrepareReply C))
    (x : InstId) (β : Int) (hQ : recQuorum S Q x β) (h57 : reaches57 Q x) (b : Int) (v : Val C)
    (hb : b < β) : ¬ slowChosen S x b v := by
  rintro ⟨Q', hnd, hlen, hacc⟩
  have hLow := lowInv_reachable S hR
  have hRok := rokInv_reachable S hR
  obtain ⟨hQl, hQn, hQm⟩ := hQ
  have hidlow : ∀ a ∈ Q.map (·.acceptorId), a < nR := by
    intro a ha
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
    rcases (hQm m hm).1 with ⟨fr, to, hs⟩ | ⟨p, he⟩
    · rw [(hRok.rep fr m (Or.inl ⟨to, hs⟩)).2.1]; exact hLow.2 _ _ _ hs
    · rw [(hRok.rep p m (Or.inr he)).2.1]; exact hLow.1 _ _ he
  obtain ⟨q, hq1, hq2⟩ := quorum_meet (Q.map (·.acceptorId)) Q' hQn hnd hidlow
    (fun p hp => hLow.1 _ _ (hacc p hp))
    (by rw [List.length_map, hQl]; unfold slowQuorum at hlen ⊢; ep_n; omega)
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hq1
  obtain ⟨hrep, hmx, hmb⟩ := hQm m hm
  have hev : evAt S m.acceptorId (.accepted m.x b v) := by rw [hmx]; exact hacc _ hq2
  have h2 := rok2_reachable S hR m hrep b v (Or.inl hev) (by rw [hmb]; exact hb)
  have := decided_in_quorum hR (fun e he => (hQm e he).1) hm h2.1
  rw [h57.1] at this
  cases this

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

/-
**`fastSeen`** (Inv. 7; notes/epaxos-optimized-quorum-plan.md §11.4, row `fastSeen`): after a fast
commit of `v` for `x`, every recovery quorum `Q` that reaches line 57 has `|rset Q| ≥ |Q| - e`, and
every reply of `rset Q` carries `v`.

No induction: from A-fastQ (`fastQ_reachable`), A-rok 3-5 and `initUnique` of the same state.
- Every reply of `Q` is undecided (`q_undec`): a reply with `abal > 0` is decided (A-rok 5), so the
  maximal `abal` would be decided, which `decidedAtMax Q = false` excludes; so every `abal` is 0, the
  maximum, and no reply at it is decided.
- A reply of `Q` from a replica of the fast quorum `P` (`n - e - 1` of them, `≠ x.q`) was sent after
  that replica pre-accepted `x` with `v` and initial `(v.seq, v.deps)` (`initUnique`), so it reports
  them (A-rok 3, undecided): it is in `rset Q`.
- `Q`'s acceptors and `x.q :: P` are duplicate-free lists of replicas below `n`, `x.q ∉ Q` (line 56):
  they share at least `(n - f) + (n - e) - n` replicas (`inter_count`), all in `P`.
- Every reply of `rset Q` reports its sender's pre-accept (A-rok 4) with `seq = initSeq`,
  `deps = initDeps`: `initUnique` makes it `v`.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.FastQ
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Quorum

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

/-- The running maximum of a fold: above its start and every element, and equal to its start or
to an element. -/
theorem foldl_max_facts {α : Type} (f : α → Int) (L : List α) (b0 : Int) :
    b0 ≤ L.foldl (fun b e => max b (f e)) b0 ∧
    (∀ e ∈ L, f e ≤ L.foldl (fun b e => max b (f e)) b0) ∧
    (L.foldl (fun b e => max b (f e)) b0 = b0 ∨
      ∃ e ∈ L, f e = L.foldl (fun b e => max b (f e)) b0) := by
  induction L generalizing b0 with
  | nil => exact ⟨Int.le_refl _, (fun e h => by cases h), Or.inl rfl⟩
  | cons a t ih =>
    obtain ⟨h1, h2, h3⟩ := ih (max b0 (f a))
    simp only [List.foldl_cons]
    refine ⟨Int.le_trans (Int.le_max_left _ _) h1, fun e he => ?_, ?_⟩
    · rcases List.mem_cons.mp he with rfl | he
      · exact Int.le_trans (Int.le_max_right _ _) h1
      · exact h2 e he
    · rcases h3 with h3 | ⟨e, he, h3⟩
      · rcases Int.le_total b0 (f a) with h | h
        · exact Or.inr ⟨a, List.mem_cons_self .., by rw [h3, Int.max_eq_right h]⟩
        · exact Or.inl (by rw [h3, Int.max_eq_left h])
      · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, h3⟩

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

/-- A recovery quorum whose maximal-ballot replies are undecided has every reply undecided
(A-rok 5). -/
theorem q_undec {S : Sys C} (hR : Reachable S) {Q : List (PrepareReply C)}
    (hrep : ∀ m ∈ Q, recReply S m) (hd : decidedAtMax Q = false) :
    ∀ m ∈ Q, m.status < stACCEPTED := by
  have hall : ∀ e ∈ Q.filter (fun e => abal e.vballot = bmaxOf Q), e.status < stACCEPTED := by
    intro e he
    unfold decidedAtMax at hd
    have h := List.any_eq_false.mp hd e he
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at h
    obtain ⟨h1, h2⟩ := h
    simp only [stCOMMITTED, stACCEPTED] at h1 h2 ⊢
    omega
  obtain ⟨-, hle, hex⟩ := foldl_max_facts (fun e : PrepareReply C => abal e.vballot) Q 0
  have hB : bmaxOf Q = 0 := by
    unfold bmaxOf
    rcases hex with h | ⟨e, he, hfe⟩
    · exact h
    · rcases Int.lt_or_le 0 (abal e.vballot) with hpos | hnp
      · have hdec := rok5_reachable S hR e (hrep e he) hpos
        have hin : e ∈ Q.filter (fun e => abal e.vballot = bmaxOf Q) := by
          refine List.mem_filter.mpr ⟨he, ?_⟩
          unfold bmaxOf; simp only [decide_eq_true_eq]; exact hfe
        have := hall e hin
        omega
      · have := abal_nonneg e.vballot
        omega
  intro m hm
  refine hall m (List.mem_filter.mpr ⟨hm, ?_⟩)
  have h1 := hle m hm
  have h2 := abal_nonneg m.vballot
  simp only [decide_eq_true_eq]
  rw [hB]
  unfold bmaxOf at hB
  omega

/-- A RecoverOK's acceptor is a replica below `n`. -/
theorem rep_acceptor_lt {S : Sys C} (hR : Reachable S) {m : PrepareReply C} (hm : recReply S m) :
    m.acceptorId < nR := by
  rcases hm with ⟨fr, to, hs⟩ | ⟨p, he⟩
  · rw [((rokInv_reachable S hR).rep fr m (Or.inl ⟨to, hs⟩)).2.1]; exact sender_lt hR hs
  · rw [((rokInv_reachable S hR).rep p m (Or.inr he)).2.1]; exact ev_replica_lt hR he

/-- **Inv. 7** (`fastSeen`): every reachable system satisfies it. -/
theorem fastSeen_reachable (S : Sys C) (hR : Reachable S) : fastSeen S := by
  intro x v Q b hf hq h57
  obtain ⟨hown, P, hPn, hPl, hP⟩ := fastQ_reachable S hR x v hf
  obtain ⟨hQl, hQn, hQm⟩ := hq
  obtain ⟨hd, hxq⟩ := h57
  have hund := q_undec hR (fun m hm => (hQm m hm).1) hd
  have hU : ∀ p bb c s d w, (p, Ev.preAccepted x bb c s d w) ∈ S.evs →
      c = v.cmds ∧ s = v.seq ∧ d = v.deps := fun p bb c s d w he =>
    initUnique_reachable S hR p x.q x c v.cmds s v.seq d v.deps (Or.inl ⟨w, bb, he⟩)
      (Or.inl ⟨v, _, hown⟩)
  refine ⟨?_, fun m hm => ?_⟩
  · -- the count
    have hxP : x.q ∉ P := fun h => (hP _ h).1 rfl
    have hcnt := inter_count (n := nR) (A := Q.map (·.acceptorId)) (B := x.q :: P) hQn
      (List.nodup_cons.mpr ⟨hxP, hPn⟩)
      (fun a ha => by
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
        exact rep_acceptor_lt hR (hQm m hm).1)
      (fun a ha => by
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ev_replica_lt hR hown
        · obtain ⟨-, s, d, he⟩ := hP a ha
          exact ev_replica_lt hR he)
    rw [List.filter_map, List.length_map, List.length_map, List.length_cons] at hcnt
    have hmono := filter_len_mono Q (p := (fun a => decide (a ∈ x.q :: P)) ∘ (·.acceptorId))
      (q := fun e => isPreAccepted e.status && e.seq == e.initSeq && sameDeps e.deps e.initDeps)
      (fun m hm hin => by
        simp only [Function.comp, decide_eq_true_eq, List.mem_cons] at hin
        have hne : m.acceptorId ≠ x.q := fun h =>
          hxq (List.mem_map.mpr ⟨m, hm, h⟩)
        have hinP : m.acceptorId ∈ P := hin.resolve_left hne
        obtain ⟨-, s, d, he⟩ := hP _ hinP
        obtain ⟨-, rfl, rfl⟩ := hU _ _ _ _ _ _ he
        obtain ⟨hrep, hmx, -⟩ := hQm m hm
        have h3 := rok3_reachable S hR m hrep v.cmds v.seq v.deps v ⟨_, by rw [hmx]; exact he⟩
        obtain ⟨-, hs, hdp, his, hid⟩ := h3.2 (hund m hm)
        have hpa : isPreAccepted m.status = true := by
          refine pa_of_lt ?_ (hund m hm)
          have := h3.1
          simp only [stNONE, stPREACCEPTED] at this ⊢
          omega
        simp [hpa, hs, hdp, his, hid, sameDeps])
    have hr : (rset Q).length = (Q.filter (fun e => isPreAccepted e.status && e.seq == e.initSeq &&
        sameDeps e.deps e.initDeps)).length := rfl
    rw [hr]
    rw [hQl] at hcnt ⊢
    unfold slowQuorum at hcnt ⊢
    unfold fastQuorumReplies at hPl
    ep_n
    omega
  · -- the values
    simp only [rset, List.mem_filter, Bool.and_eq_true, beq_iff_eq, sameDeps] at hm
    obtain ⟨hmQ, ⟨hpa, hs⟩, hdp⟩ := hm
    obtain ⟨hrep, hmx, -⟩ := hQm m hmQ
    obtain ⟨bb, he⟩ := rok4_reachable S hR m hrep hpa
    rw [hmx] at he
    obtain ⟨e1, e2, e3⟩ := hU _ _ _ _ _ _ he
    exact ⟨e1, hs.trans e2, hdp.trans e3⟩

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

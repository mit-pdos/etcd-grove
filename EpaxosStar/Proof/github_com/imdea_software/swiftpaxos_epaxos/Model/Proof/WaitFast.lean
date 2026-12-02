/-
**Lemma 12** (`waitingExcludesFast`, an `Inv` conjunct; notes/epaxos-optimized-quorum-plan.md §11.4):
a Waiting(`x'`, `k`) with `k > n - f - e` excludes the fast path of an instance `x` whose payload
conflicts with `x'`'s, neither in the other's initial deps.

Not inductive: counting at one state. The wait stands on a recovery quorum `Q` of `x'` reaching
l. 57 with `k = |rset Q|` (`waitingQ_reachable`, LbQ2); the acceptors `R` of `rset Q` pre-accepted
`x'` reporting its initial deps `d'` (A-rok 4, `rset`'s filter, `initUnique`); the fast quorum
`x.q :: P` of `x` (A-fastQ) pre-accepted `x` reporting `d`; a replica in both contradicts Inv. 8
(`preAcceptsCover`). `x'.q` is in neither: not in `Q` (l. 56), and its own pre-accept of `x'` reports
`d'` (`OwnRep`: an owner's pre-accept of its own instance reports its initial attributes, since a
PreAccept's receiver is never the owner), so Inv. 8 again. Three disjoint duplicate-free sets of
replicas below `n`: `1 + k + (n - e) ≤ n`, so `k ≤ e - 1 ≤ n - f - e` (`2e + f ≤ n + 1`).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.LbQ2
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.FastSeen
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Cover

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

namespace WaitFast

/-! ## An owner's pre-accept of its own instance reports its initial attributes -/

/-- `x.q`'s pre-accepts of `x` report their initial attributes. -/
def OwnRep (S : Sys C) : Prop :=
  ∀ x b c s d v, (x.q, Ev.preAccepted x b c s d v) ∈ S.evs → v = ⟨c, s, d⟩

theorem hPropose_own (τ : RState C) (alive : Nat → Bool) (props : List (Proposal C))
    {x : InstId} {b : Int} {c : List C} {s : Int} {d : List Int} {v : Val C}
    (ho : Out.ev (.preAccepted x b c s d v) ∈ (hPropose τ alive props).2) : v = ⟨c, s, d⟩ := by
  unfold hPropose at ho
  split at ho
  · cases ho
  · unfold startPhase1 at ho
    dsimp only at ho
    rcases List.mem_append.mp ho with ho | ho
    · simp only [List.mem_singleton, Out.ev.injEq, Ev.preAccepted.injEq] at ho
      obtain ⟨-, -, rfl, rfl, rfl, rfl⟩ := ho
      rfl
    · obtain ⟨q, _, h⟩ := mem_sendAll.mp ho; cases h

theorem hPreAccept_ev {τ : RState C} {a : PreAccept C} {y : InstId} {b : Int} {c : List C}
    {s : Int} {d : List Int} {v : Val C}
    (h : Out.ev (Ev.preAccepted y b c s d v) ∈ (hPreAccept τ a).2) :
    y = a.x ∧ a.ballot = (a.x.q : Int) := by
  unfold hPreAccept at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hg
    have e := mem_ev_pair h
    simp only [Ev.preAccepted.injEq] at e
    obtain ⟨rfl, -⟩ := e
    refine ⟨rfl, ?_⟩
    simp only [not_or] at hg
    have := hg.1
    unfold isInitialBallot at this
    simpa using this

theorem msg_row_lt {S : Sys C} (hR : Reachable S) {fr to : Nat} {m : Msg C}
    (h : (fr, to, m) ∈ S.sent) : (Msg.inst m).q < nR := by
  have hn := (namesInv_reachable S hR).msg fr to m h
  simp only [okName, ownerCrt] at hn
  rcases Nat.lt_or_ge (Msg.inst m).q nR with hlt | hge
  · exact hlt
  · rw [rs_high_reachable S hR _ hge] at hn; omega

theorem ownRep_step {S S' : Sys C} (hR : Reachable S) (hI : OwnRep S) (hs : Step S S') :
    OwnRep S' := by
  have hN := namesInv_reachable S hR
  cases hs with
  | propose i alive props _ _ _ =>
    intro x b c s d v h
    rcases mem_apply_evs.mp h with h | ⟨-, ho⟩
    · exact hI x b c s d v h
    · exact hPropose_own _ alive props ho
  | deliver fr to alive m rest hto hnet =>
    have hmem : (fr, to, m) ∈ S.sent :=
      (ballotInv_reachable S hR).net fr to m (by rw [hnet]; exact List.mem_cons_self ..)
    intro x b c s d v h
    rcases mem_apply_evs' (T := { S with net := upd S.net fr (upd (S.net fr) to rest) }) rfl h
      with h | ⟨hto', ho⟩
    · exact hI x b c s d v h
    · cases m with
      | preAccept a =>
        obtain ⟨rfl, hb⟩ := hPreAccept_ev ho
        exfalso
        have h1 := (no_self_sends S hR fr to _ hmem).1
        have h2 := (ballots_owner S hR).1 fr to _ a.ballot hmem rfl
        have h3 : a.x.q < nR := msg_row_lt hR hmem
        rw [hb] at h2
        have h4 : (a.x.q : Int) % (nR : Int) = a.x.q := Int.emod_eq_of_lt (by omega) (by omega)
        omega
      | _ =>
        have := ((hMsg_nk (hN.st to) alive _ (hN.msg fr to _ hmem) (fun _ h => by cases h)).2 _ ho).2
        simp [Ev.isPA] at this
  | lose fr to m rest _ => exact hI
  | recover i alive x _ _ hx =>
    intro y b c s d v h
    rcases mem_apply_evs.mp h with h | ⟨-, ho⟩
    · exact hI y b c s d v h
    · have := ((hRecover_nk (hN.st i) alive x (Int.le_trans hx ((hN.st i).2 x.q))).2 _ ho).2
      simp [Ev.isPA] at this
  | beLeader i _ => exact hI

theorem ownRep_reachable : ∀ S : Sys C, Reachable S → OwnRep S :=
  reachable_induction _ (fun t x b c s d v h => by simp [Sys.init] at h)
    (fun S _ hR hI hs => ownRep_step hR hI hs)

end WaitFast

open WaitFast in
/-- **`waitingExcludesFast`** (Lemma 12, an `Inv` conjunct) holds of every reachable system. -/
theorem waitingExcludesFast_reachable [LawfulEpCmd C] (S : Sys C) (hR : Reachable S) :
    waitingExcludesFast S := by
  intro x x' c c' s s' d d' k p hxx hi hi' hcf hd hd' hw hk v hf
  have hU := initUnique_reachable S hR
  have hCov := preAcceptsCover_reachable S hR
  have hLow := LbQ.lowInv_reachable S hR
  obtain ⟨hown, P, hPn, hPl, hP⟩ := fastQ_reachable S hR x v hf
  obtain ⟨p0, v0, hpa0⟩ := hi
  obtain ⟨rfl, -, rfl⟩ := hU p0 x.q x c v.cmds s v.seq d v.deps (Or.inl ⟨v0, hpa0⟩)
    (Or.inl ⟨v, x.q, hown⟩)
  obtain ⟨p1, v1, hpa1⟩ := hi'
  obtain ⟨v2, hv2⟩ := ownInit_of S hR (Or.inl ⟨v1, hpa1⟩)
  have hv2e := ownRep_reachable S hR x' _ c' s' d' v2 hv2
  subst hv2e
  obtain ⟨Q, b, ⟨hQl, hQn, hQm⟩, h57, hkQ⟩ := waitingQ_reachable S hR p x' k hw
  -- a replica that pre-accepted `x` reporting `v` and `x'` reporting `d'` contradicts Inv. 8
  have hdisj : ∀ q, (∃ s1 d1, preAcc S q x v.cmds s1 d1 v) →
      (∃ s2 d2 sv, preAcc S q x' c' s2 d2 ⟨c', sv, d'⟩) → False := by
    rintro q ⟨s1, d1, h1⟩ ⟨s2, d2, sv, h2⟩
    rcases hCov q x x' v.cmds c' s1 s2 d1 d2 v ⟨c', sv, d'⟩ hxx h1 h2 hcf with h | h
    · rw [hd] at h; cases h
    · rw [hd'] at h; cases h
  -- the acceptors of `rset Q`
  have hR1 : ∀ m ∈ rset Q, m ∈ Q ∧ preAcc S m.acceptorId x' c' m.initSeq d' ⟨c', m.seq, d'⟩ := by
    intro m hm
    have hmq := (List.mem_filter.mp hm).1
    have hf2 := (List.mem_filter.mp hm).2
    simp only [Bool.and_eq_true, beq_iff_eq, sameDeps] at hf2
    obtain ⟨⟨hpa, -⟩, hdd⟩ := hf2
    obtain ⟨hrep, hmx, -⟩ := hQm m hmq
    have h4 := rok4_reachable S hR m hrep hpa
    rw [hmx] at h4
    obtain ⟨e1, -, e3⟩ := hU _ p1 x' _ c' _ s' _ d' (Or.inl ⟨_, h4⟩) (Or.inl ⟨v1, hpa1⟩)
    rw [hdd, e1, e3] at h4
    exact ⟨hmq, h4⟩
  let R := (rset Q).map (·.acceptorId)
  let F := x.q :: P
  have hRn : R.Nodup := ((List.filter_sublist (l := Q)).map _).nodup hQn
  have hFn : F.Nodup := List.nodup_cons.mpr ⟨fun h => (hP x.q h).1 rfl, hPn⟩
  have hFpa : ∀ q ∈ F, ∃ s1 d1, preAcc S q x v.cmds s1 d1 v := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨_, _, _, hown⟩
    · obtain ⟨-, s1, d1, h1⟩ := hP q hq
      exact ⟨s1, d1, _, h1⟩
  have hRpa : ∀ q ∈ R, ∃ s2 d2 sv, preAcc S q x' c' s2 d2 ⟨c', sv, d'⟩ := by
    intro q hq
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hq
    exact ⟨_, _, _, (hR1 m hm).2⟩
  have hRF : ∀ a ∈ R, ∀ b ∈ F, a ≠ b := by
    intro a ha b hb hab; subst hab
    exact hdisj a (hFpa a hb) (hRpa a ha)
  have hxR : x'.q ∉ R := by
    intro h
    obtain ⟨m, hm, he⟩ := List.mem_map.mp h
    exact h57.2 (List.mem_map.mpr ⟨m, (hR1 m hm).1, he⟩)
  have hxF : x'.q ∉ F := fun h => hdisj x'.q (hFpa x'.q h) ⟨_, _, _, _, hv2⟩
  have hL : (x'.q :: (R ++ F)).Nodup := List.nodup_cons.mpr
    ⟨fun h => (List.mem_append.mp h).elim hxR hxF, List.nodup_append.mpr ⟨hRn, hFn, hRF⟩⟩
  have hsub : x'.q :: (R ++ F) ⊆ List.range nR := by
    intro q hq
    apply List.mem_range.mpr
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hLow.1 _ _ hv2
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨_, _, _, _, h⟩ := hRpa q hq; exact hLow.1 _ _ h
    · obtain ⟨_, _, _, h⟩ := hFpa q hq; exact hLow.1 _ _ h
  have hcnt := hL.length_le_of_subset hsub
  simp only [List.length_cons, List.length_append, List.length_range] at hcnt
  have hF : F.length = P.length + 1 := rfl
  have hRl : R.length = (rset Q).length := List.length_map _
  rw [hkQ] at hk
  unfold slowQuorum at hk
  unfold fastQuorumReplies at hPl
  ep_n
  omega

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

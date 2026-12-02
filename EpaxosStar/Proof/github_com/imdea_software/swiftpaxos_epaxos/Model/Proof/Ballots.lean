/-
`ballotsOwned` (review watch item 6) proved for every reachable system, with its auxiliary
conjuncts (notes/epaxos-optimized-quorum-plan.md §11.2, A-own's ballots, and A-net's first item):
every bookkeeping's last tried ballot, every Accept sent and every acceptance is at an owned ballot
(the instance's initial one, or a recovery ballot in range), and the streams hold only messages sent.
The first conjunct of M2 proved through every step, by `LbKeep`'s provenance.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.LbKeep
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.InvDefs

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

/-- An owned ballot of `x`: its initial ballot, or a recovery ballot in range. -/
def ownedBal (x : InstId) (b : Int) : Prop := b = x.q ∨ ((nR : Int) ≤ b ∧ b < maxBallot + 1)

/-- The streams hold only messages sent (A-net's first item). -/
def netSent (S : Sys C) : Prop := ∀ fr to m, m ∈ S.net fr to → (fr, to, m) ∈ S.sent

/-- The ballots invariant. -/
structure BallotInv (S : Sys C) : Prop where
  lb : ∀ i x r lb, (S.rs i).inst x = some r → r.lb = some lb → ownedBal x lb.lastTriedBallot
  acc : ∀ fr to a, (fr, to, Msg.accept a) ∈ S.sent → ownedBal a.x a.ballot
  ev : ∀ p x b v, (p, Ev.accepted x b v) ∈ S.evs → ownedBal x b
  net : netSent S

/-! ## `nextBallot`'s range -/

theorem nextBallot_range {σ : RState C} {bal lt b : Int} (h : nextBallot σ bal lt = some b) :
    (nR : Int) ≤ b ∧ b < maxBallot + 1 := by
  unfold nextBallot at h
  have hn : (1 : Int) ≤ nR := by have := nR_ge_f; omega
  have hb0 : (0 : Int) ≤ max (max bal lt) 0 := by omega
  have hk : (0 : Int) ≤ max (max bal lt) 0 / nR := Int.ediv_nonneg hb0 (by omega)
  have hP : (0 : Int) ≤ (max (max bal lt) 0 / nR) * nR := Int.mul_nonneg hk (by omega)
  have hn0 : (nR : Int) ≤ (max (max bal lt) 0 / nR + 1) * nR + σ.id := by
    rw [Int.add_mul, Int.one_mul]; omega
  have key : ∀ n : Int, (nR : Int) ≤ n → (if n > maxBallot then none else some n) = some b →
      (nR : Int) ≤ b ∧ b < maxBallot + 1 := by
    intro n hn h
    split at h
    · cases h
    · simp only [Option.some.injEq] at h; omega
  refine key _ ?_ h
  split
  · have hq : (0 : Int) ≤ ((σ.maxRecvBallot - ((max (max bal lt) 0 / nR + 1) * nR + σ.id) + nR - 1)
        / nR) := Int.ediv_nonneg (by omega) (by omega)
    have := Int.mul_nonneg hq (show (0 : Int) ≤ nR by omega)
    omega
  · exact hn0

/-! ## Each step -/

theorem ownedBal_of_lbAt {S : Sys C} (hI : BallotInv S) {i : Nat} {x : InstId} {b : Int}
    (h : lbAt (S.rs i) x b) : ownedBal x b := by
  obtain ⟨r, lb, hr, hlb, rfl⟩ := h; exact hI.lb i x r lb hr hlb

/-- A step of replica `i` from `S` (its state `S.rs i`) to `(σ, os)`, whose new bookkeeping and
outputs are owned, keeps the invariant. -/
theorem BallotInv.apply {S : Sys C} (hI : BallotInv S) (i : Nat) (σ : RState C) (os : List (Out C))
    (hlb : ∀ x r lb, σ.inst x = some r → r.lb = some lb → ownedBal x lb.lastTriedBallot)
    (hos : ∀ o ∈ os, (∀ x b v, o = .ev (.accepted x b v) → ownedBal x b) ∧
      (∀ to a, o = .send to (.accept a) → ownedBal a.x a.ballot)) :
    BallotInv (S.apply i σ os) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j x r lb hr hl
    simp only [Sys.apply_rs, upd_apply] at hr
    split at hr
    · exact hlb x r lb hr hl
    · exact hI.lb j x r lb hr hl
  · intro fr to a h
    simp only [Sys.apply_sent, List.mem_append, List.mem_filterMap] at h
    rcases h with h | ⟨o, ho, h⟩
    · exact hI.acc fr to a h
    · cases o <;> simp [Out.sendOf] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact (hos _ ho).2 _ _ rfl
  · intro p x b v h
    simp only [Sys.apply_evs, List.mem_append, List.mem_filterMap] at h
    rcases h with h | ⟨o, ho, h⟩
    · exact hI.ev p x b v h
    · cases o <;> simp [Out.evOf] at h
      obtain ⟨rfl, rfl⟩ := h
      exact (hos _ ho).1 _ _ _ rfl
  · intro fr to m h
    simp only [Sys.apply_net] at h
    simp only [Sys.apply_sent, List.mem_append, List.mem_filterMap]
    by_cases hfi : fr = i
    · subst hfi
      simp only [ite_true, List.mem_append, List.mem_filterMap] at h
      rcases h with h | ⟨o, ho, h⟩
      · exact Or.inl (hI.net _ to m h)
      · refine Or.inr ⟨o, ho, ?_⟩
        cases o <;> simp_all [Out.sendTo, Out.sendOf]
    · simp only [hfi, ite_false, List.append_nil] at h
      exact Or.inl (hI.net fr to m h)

/-- The step's own obligations, from `KeepProv`. -/
theorem BallotInv.apply_keep {S : Sys C} (hI : BallotInv S) (i : Nat) {p : RState C × List (Out C)}
    (hk : KeepProv (S.rs i) p) : BallotInv (S.apply i p.1 p.2) := by
  refine hI.apply i p.1 p.2 (fun x r lb hr hl => ownedBal_of_lbAt hI (hk.1 x r lb hr hl)) ?_
  intro o ho
  have := hk.2 o ho
  refine ⟨fun x b v he => ?_, fun to a he => ?_⟩
  · subst he; exact ownedBal_of_lbAt hI this
  · subst he; exact ownedBal_of_lbAt hI this

/-! ## The handlers outside `KeepProv` -/

theorem hPreAccept_keep (τ : RState C) (m : PreAccept C) : KeepProv τ (hPreAccept τ m) := by
  unfold hPreAccept
  dsimp only
  have ⟨h1, h2⟩ := getOrDefault_keep ((τ.bumpRecv m.ballot).bumpCrt m.x.q m.x.i) m.x
  have h0 := (((LbKeep.refl τ).bumpRecv m.ballot).bumpCrt _ _).trans h1
  split
  · exact KeepProv.nil h0
  · exact ⟨(h0.setInst_lb h2 _ (by rfl)).updateConflicts _ _ _, by outs_split <;> trivial⟩

theorem hAccept_obl (τ : RState C) (m : Accept C) :
    LbKeep τ (hAccept τ m).1 ∧
      ∀ o ∈ (hAccept τ m).2, AccProv τ o ∨ ∃ v, o = .ev (.accepted m.x m.ballot v) := by
  unfold hAccept
  dsimp only
  have ⟨h1, h2⟩ := getOrDefault_keep ((τ.bumpRecv m.ballot).bumpCrt m.x.q m.x.i) m.x
  have h0 := (((LbKeep.refl τ).bumpRecv m.ballot).bumpCrt _ _).trans h1
  split
  · exact ⟨h0, fun _ h => by cases h⟩
  · split
    · refine ⟨h0, ?_⟩
      intro o ho
      simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho; exact Or.inl trivial
    · refine ⟨(h0.setInst_lb h2 _ (by rfl)).updateConflicts _ _ _, ?_⟩
      intro o ho
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at ho
      rcases ho with rfl | rfl
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inl trivial

theorem hRecover_obl (τ : RState C) (alive : Nat → Bool) (x : InstId) :
    (∀ x' r lb, (hRecover τ alive x).1.inst x' = some r → r.lb = some lb →
      lbAt τ x' lb.lastTriedBallot ∨ ((nR : Int) ≤ lb.lastTriedBallot ∧
        lb.lastTriedBallot < maxBallot + 1)) ∧
    ∀ o ∈ (hRecover τ alive x).2, AccProv τ o := by
  unfold hRecover
  have key : ∀ (τ0 : RState C) (r0 : InstRec C) (stop : Bool), LbKeep τ τ0 →
      (∀ x' r lb, (if stop = true then (τ0, ([] : List (Out C))) else
        match nextBallot τ0 r0.bal 0 with
        | none => (τ0, [])
        | some b =>
          (τ0.setInst x { r0 with bal := b, lb := some { (lbDefault : LbRec C) with
              clientProposals := r0.lb.bind (·.clientProposals), lastTriedBallot := b,
              prepareReplies := [recoverOK τ0 { r0 with bal := b } x], preparing := true } },
            [Out.ev (.selfReply (recoverOK τ0 { r0 with bal := b } x))] ++
              bcastPrepare τ0 alive x b)).1.inst x' = some r → r.lb = some lb →
        lbAt τ x' lb.lastTriedBallot ∨ ((nR : Int) ≤ lb.lastTriedBallot ∧
          lb.lastTriedBallot < maxBallot + 1)) ∧
      ∀ o ∈ (if stop = true then (τ0, ([] : List (Out C))) else
        match nextBallot τ0 r0.bal 0 with
        | none => (τ0, [])
        | some b =>
          (τ0.setInst x { r0 with bal := b, lb := some { (lbDefault : LbRec C) with
              clientProposals := r0.lb.bind (·.clientProposals), lastTriedBallot := b,
              prepareReplies := [recoverOK τ0 { r0 with bal := b } x], preparing := true } },
            [Out.ev (.selfReply (recoverOK τ0 { r0 with bal := b } x))] ++
              bcastPrepare τ0 alive x b)).2, AccProv τ o := by
    intro τ0 r0 stop hdef
    split
    · exact ⟨fun x' r lb hr hl => Or.inl (hdef x' r lb hr hl), fun _ h => by cases h⟩
    · split
      · exact ⟨fun x' r lb hr hl => Or.inl (hdef x' r lb hr hl), fun _ h => by cases h⟩
      · rename_i b hb
        refine ⟨?_, ?_⟩
        · intro x' r lb hr hl
          simp only [setInst_inst, upd_apply] at hr
          split at hr
          · simp only [Option.some.injEq] at hr; subst hr
            simp only [Option.some.injEq] at hl; subst hl
            exact Or.inr (nextBallot_range hb)
          · exact Or.inl (hdef x' r lb hr hl)
        · intro o ho
          simp only [List.cons_append, List.nil_append, List.mem_cons] at ho
          rcases ho with rfl | ho
          · trivial
          · unfold bcastPrepare at ho
            exact accProv_sendAll (fun _ h => by cases h) o ho
  rcases hx : τ.inst x with _ | r0
  · exact key _ _ _ ((LbKeep.refl _).setInst _ _ (fun lb' h' => by simp [newInstanceDefault] at h'))
  · exact key _ _ _ (LbKeep.refl _)

theorem hPropose_obl (τ : RState C) (alive : Nat → Bool) (props : List (Proposal C)) :
    (∀ x' r lb, (hPropose τ alive props).1.inst x' = some r → r.lb = some lb →
      lbAt τ x' lb.lastTriedBallot ∨ lb.lastTriedBallot = x'.q) ∧
    ∀ o ∈ (hPropose τ alive props).2, AccProv τ o := by
  unfold hPropose
  split
  · exact ⟨fun x' r lb hr hl => Or.inl ⟨r, lb, hr, hl, rfl⟩, fun _ h => by cases h⟩
  · unfold startPhase1
    dsimp only
    refine ⟨?_, ?_⟩
    · intro x' r lb hr hl
      simp only [updateConflicts_inst, setInst_inst, upd_apply] at hr
      split at hr
      · rename_i hx; subst hx
        simp only [Option.some.injEq] at hr; subst hr
        simp only [Option.some.injEq] at hl; subst hl
        exact Or.inr rfl
      · exact Or.inl ⟨r, lb, hr, hl, rfl⟩
    · intro o ho
      simp only [List.cons_append, List.nil_append, List.mem_cons] at ho
      rcases ho with rfl | ho
      · trivial
      · exact accProv_sendAll (fun _ h => by cases h) o ho

/-! ## The invariant -/

theorem hMsg_ballots {S : Sys C} (hI : BallotInv S) (i : Nat) (alive : Nat → Bool) (m : Msg C)
    (hm : ∀ a, m = .accept a → ownedBal a.x a.ballot) :
    BallotInv (S.apply i (hMsg (S.rs i) alive m).1 (hMsg (S.rs i) alive m).2) := by
  cases m with
  | prepare m => exact hI.apply_keep i (hPrepare_keep _ _)
  | prepareReply m => exact hI.apply_keep i (hPrepareReply_keep _ _ _)
  | preAccept m => exact hI.apply_keep i (hPreAccept_keep _ _)
  | preAcceptReply m => exact hI.apply_keep i (hPreAcceptReply_keep _ _ _)
  | acceptReply m => exact hI.apply_keep i (hAcceptReply_keep _ _ _)
  | commit m => exact hI.apply_keep i (hCommit_keep _ _ _)
  | validate m => exact hI.apply_keep i (hValidate_keep _ _)
  | validateOK m => exact hI.apply_keep i (hValidateOK_keep _ _ _)
  | waiting m => exact hI.apply_keep i (hWaiting_keep _ _ _)
  | accept a =>
    have ho := hAccept_obl (S.rs i) a
    refine hI.apply i _ _ (fun x r lb hr hl => ownedBal_of_lbAt hI (ho.1 x r lb hr hl)) ?_
    intro o hoo
    rcases ho.2 o hoo with hp | ⟨v, rfl⟩
    · refine ⟨fun x b v he => ?_, fun to a' he => ?_⟩
      · subst he; exact ownedBal_of_lbAt hI hp
      · subst he; exact ownedBal_of_lbAt hI hp
    · refine ⟨fun x b v' he => ?_, fun to a' he => by cases he⟩
      cases he; exact hm a rfl

theorem ballotInv_init (t : Bool) : BallotInv (Sys.init (C := C) t) :=
  ⟨fun i x r lb h => by simp [Sys.init, RState.init] at h, fun fr to a h => by simp [Sys.init] at h,
   fun p x b v h => by simp [Sys.init] at h, fun fr to m h => by simp [Sys.init] at h⟩

theorem ballotInv_step {S S' : Sys C} (hI : BallotInv S) (hs : Step S S') : BallotInv S' := by
  cases hs with
  | propose i alive props _ _ _ =>
    have ho := hPropose_obl (S.rs i) alive props
    refine hI.apply i _ _ (fun x r lb hr hl => ?_) (fun o hoo => ?_)
    · rcases ho.1 x r lb hr hl with h | h
      · exact ownedBal_of_lbAt hI h
      · exact Or.inl h
    · have hp := ho.2 o hoo
      refine ⟨fun x b v he => ?_, fun to a he => ?_⟩
      · subst he; exact ownedBal_of_lbAt hI hp
      · subst he; exact ownedBal_of_lbAt hI hp
  | deliver fr to alive m rest _ hnet =>
    have hI' : BallotInv { S with net := upd S.net fr (upd (S.net fr) to rest) } := by
      refine ⟨hI.lb, hI.acc, hI.ev, ?_⟩
      intro fr' to' m' h
      simp only [upd_apply] at h
      split at h
      · subst fr'; simp only [upd_apply] at h; split at h
        · subst to'; exact hI.net fr to m' (by rw [hnet]; exact List.mem_cons_of_mem _ h)
        · exact hI.net _ _ m' h
      · exact hI.net _ _ m' h
    exact hMsg_ballots hI' to alive m (fun a ha => by
      subst ha; exact hI.acc fr to a (hI.net fr to _ (by rw [hnet]; exact List.mem_cons_self ..)))
  | lose fr to m rest hnet =>
    refine ⟨hI.lb, hI.acc, hI.ev, ?_⟩
    intro fr' to' m' h
    simp only [upd_apply] at h
    split at h
    · subst fr'; simp only [upd_apply] at h; split at h
      · subst to'; exact hI.net fr to m' (by rw [hnet]; exact List.mem_cons_of_mem _ h)
      · exact hI.net _ _ m' h
    · exact hI.net _ _ m' h
  | recover i alive x _ _ _ =>
    have ho := hRecover_obl (S.rs i) alive x
    refine hI.apply i _ _ (fun x' r lb hr hl => ?_) (fun o hoo => ?_)
    · rcases ho.1 x' r lb hr hl with h | h
      · exact ownedBal_of_lbAt hI h
      · exact Or.inr h
    · have hp := ho.2 o hoo
      refine ⟨fun x b v he => ?_, fun to a he => ?_⟩
      · subst he; exact ownedBal_of_lbAt hI hp
      · subst he; exact ownedBal_of_lbAt hI hp
  | beLeader i _ =>
    refine ⟨fun j x r lb hr hl => ?_, hI.acc, hI.ev, hI.net⟩
    simp only [upd_apply] at hr
    split at hr
    · subst j; exact hI.lb i x r lb hr hl
    · exact hI.lb j x r lb hr hl

/-- Every reachable system satisfies the ballots invariant. -/
theorem ballotInv_reachable : ∀ S : Sys C, Reachable S → BallotInv S :=
  reachable_induction _ ballotInv_init (fun _ _ _ hI hs => ballotInv_step hI hs)

/-- **`ballotsOwned`** (an `Inv` conjunct) holds of every reachable system. -/
theorem ballotsOwned_reachable (S : Sys C) (h : Reachable S) : ballotsOwned S :=
  fun p x b v he => (ballotInv_reachable S h).ev p x b v he

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

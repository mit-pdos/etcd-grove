/-
**A-ack** and **`ackSound`** (notes/epaxos-optimized-quorum-plan.md §11.2, §11.4 row `ackSound`).

Only `hAccept` sends an AcceptOK. Either it accepts (an `accepted x m.ballot v` event in the same
outputs, the reply at `m.ballot`), or the instance is committed and it answers with its *old*
promise `r.bal`: then the replica logged `committed x r.vbal (valOf r)` (A-commitEv) and
`r.vbal ≤ r.bal` (A-bal). That is **`AckInv`** (A-ack's history part), proved alone.

`ackSound`'s second disjunct ("every Accept at `b` is `v`") is not a fact of the replier: it
committed at `b' ≤ b` and may have been promised `b` later, by a recovery whose quorum does not
contain it. It is Paxos safety: a committed value is fast-committed or slow-chosen at some
`b0 ≤ b'` (A-chosen), and `fastSafe`/`chosenSafe` then fix every Accept at `b ≥ b0`
(`CommitDom`). So `ackSound` is proved from `AckInv` and those conjuncts of the same state
(`ackSound_of_safe`).

Outputs: `NA` (no AcceptOK) for every block but `hAccept`, composed over `++` alone.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Recorded

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

/-- An AcceptOK. -/
def Msg.isAck : Msg C → Bool
  | .acceptReply _ => true
  | _ => false

def Out.isAck : Out C → Bool
  | .send _ m => m.isAck
  | _ => false

/-- No AcceptOK among the outputs. -/
def NA (os : List (Out C)) : Prop := ∀ o ∈ os, o.isAck = false

theorem NA.append {o1 o2 : List (Out C)} (h1 : NA o1) (h2 : NA o2) : NA (o1 ++ o2) :=
  fun o ho => (List.mem_append.mp ho).elim (h1 o) (h2 o)

theorem NA.nil : NA (C := C) [] := fun _ h => by cases h

theorem na_sendAll (to : List Nat) (m : Msg C) (hm : m.isAck = false) : NA (sendAll to m) := by
  intro o ho; obtain ⟨q, _, rfl⟩ := mem_sendAll.mp ho; exact hm

/-! ## The blocks without an AcceptOK -/

theorem committedHere_na (τ : RState C) (x : InstId) : NA (committedHere τ x).2 := by
  unfold committedHere
  repeat' split
  all_goals first
    | exact NA.nil
    | skip
  intro o ho
  simp only [List.mem_map] at ho
  obtain ⟨p, _, rfl⟩ := ho; rfl

theorem recoveryAccept_na (τ : RState C) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) (fv : Bool) :
    NA (recoveryAccept τ alive x cmds seq deps fv).2 := by
  unfold recoveryAccept
  split
  · split
    · dsimp only
      refine NA.append (NA.append (fun o ho => ?_) (fun o ho => ?_)) (na_sendAll _ _ (by rfl))
      · simp only [List.mem_singleton] at ho; subst ho; rfl
      · split at ho
        · simp only [List.mem_singleton] at ho; subst ho; rfl
        · cases ho
    · exact NA.nil
  · exact NA.nil

theorem recoveryCommit_na (τ : RState C) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) :
    NA (recoveryCommit τ alive x cmds seq deps).2 := by
  unfold recoveryCommit
  split
  · split
    · dsimp only
      refine NA.append (NA.append (fun o ho => ?_) (committedHere_na _ _)) (na_sendAll _ _ (by rfl))
      simp only [List.mem_singleton] at ho; subst ho; rfl
    · exact NA.nil
  · exact NA.nil

theorem endWait_na (τ : RState C) (alive : Nat → Bool) (x : InstId)
    {p : RState C × List (Out C)} (he : endWait τ alive x = some p) : NA p.2 := by
  unfold endWait at he
  dsimp only at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (injection he with he; subst he
       first | exact recoveryCommit_na τ alive x _ _ _ | exact recoveryAccept_na τ alive x _ _ _ _)

theorem checkWaitingPass_na (τ : RState C) (alive : Nat → Bool) :
    NA (checkWaitingPass τ alive).2.1 := by
  unfold checkWaitingPass
  dsimp only
  exact foldl_inv
    (fun acc : RState C × List (Out C) × List InstId × Bool => NA acc.2.1)
    (fun (acc : RState C × List (Out C) × List InstId × Bool) (iid : InstId) =>
      match acc with
      | (σ, outs, still, pr) =>
        match (σ.inst iid).bind (·.lb) with
        | none => (σ, outs, still, true)
        | some lb =>
          if !lb.waiting then (σ, outs, still, true) else
          match recoveryLB σ iid lb.lastTriedBallot with
          | (σ, none) => (σ, outs, still, true)
          | (σ, some _) => match endWait σ alive iid with
            | some (σ, o) => (modLb σ iid (fun lb => { lb with waiting := false }), outs ++ o,
                              still, true)
            | none => (σ, outs, still ++ [iid], pr))
    τ.waitingRecoveries (τ, [], [], false) NA.nil (by
      intro acc iid _ hacc
      rcases acc with ⟨σ1, outs, still, pr⟩
      dsimp only at hacc ⊢
      split
      · exact hacc
      · split
        · exact hacc
        · rcases hr : recoveryLB σ1 iid _ with ⟨σ2, _ | lb⟩
          · exact hacc
          · dsimp only
            rcases he : endWait σ2 alive iid with _ | ⟨σ3, o⟩
            · exact hacc
            · exact hacc.append (endWait_na σ2 alive iid he))

theorem checkWaitingN_na (alive : Nat → Bool) (k : Nat) (τ : RState C) :
    NA (checkWaitingN alive k τ).2 := by
  induction k generalizing τ with
  | zero => exact NA.nil
  | succ k ih =>
    unfold checkWaitingN
    dsimp only
    split
    · exact (checkWaitingPass_na τ alive).append (ih _)
    · exact checkWaitingPass_na τ alive

theorem checkWaiting_na (τ : RState C) (alive : Nat → Bool) : NA (checkWaiting τ alive).2 :=
  checkWaitingN_na alive _ τ

theorem hPrepare_na (τ : RState C) (m : Prepare) : NA (hPrepare τ m).2 := by
  unfold hPrepare
  dsimp only
  split
  · exact NA.nil
  · intro o ho; simp only [List.mem_singleton] at ho; subst ho; rfl

theorem hWaiting_na (τ : RState C) (alive : Nat → Bool) (m : Waiting) :
    NA (hWaiting τ alive m).2 := by
  unfold hWaiting
  dsimp only
  split
  · exact NA.nil
  · exact checkWaiting_na _ alive

theorem hCommit_na (τ : RState C) (alive : Nat → Bool) (m : Accept C) :
    NA (hCommit τ alive m).2 := by
  unfold hCommit
  dsimp only
  split
  · exact NA.nil
  · split
    · exact NA.nil
    · refine NA.append (NA.append (fun o ho => ?_) (committedHere_na _ _)) (checkWaiting_na _ _)
      simp only [List.mem_singleton] at ho; subst ho; rfl

theorem hAcceptReply_na (τ : RState C) (alive : Nat → Bool) (m : AcceptReply) :
    NA (hAcceptReply τ alive m).2 := by
  unfold hAcceptReply
  split
  · exact NA.nil
  · split
    · exact NA.nil
    · dsimp only
      split
      · exact NA.nil
      split
      · exact NA.nil
      split
      · exact NA.nil
      split
      · refine NA.append (NA.append (NA.append (fun o ho => ?_) (committedHere_na _ _))
          (na_sendAll _ _ (by rfl))) (checkWaiting_na _ _)
        simp only [List.mem_singleton] at ho; subst ho; rfl
      · exact NA.nil

theorem hPreAcceptReply_na (τ : RState C) (alive : Nat → Bool) (m : PreAcceptReply) :
    NA (hPreAcceptReply τ alive m).2 := by
  unfold hPreAcceptReply
  split
  · exact NA.nil
  · split
    · exact NA.nil
    · dsimp only
      split
      · exact NA.nil
      split
      · exact NA.nil
      split
      · exact NA.nil
      split
      · exact NA.nil
      split
      · exact NA.nil
      split
      · refine NA.append (NA.append (NA.append (fun o ho => ?_) (committedHere_na _ _))
          (checkWaiting_na _ _)) (na_sendAll _ _ (by rfl))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl <;> rfl
      split
      · refine NA.append (fun o ho => ?_) (na_sendAll _ _ (by rfl))
        simp only [List.mem_singleton] at ho; subst ho; rfl
      · exact NA.nil

theorem hValidateOK_na (τ : RState C) (alive : Nat → Bool) (m : ValidateOK) :
    NA (hValidateOK τ alive m).2 := by
  unfold hValidateOK
  dsimp only
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact NA.nil
  · dsimp only
    split
    · exact NA.nil
    split
    · exact NA.nil
    split
    · exact NA.nil
    split
    · exact recoveryAccept_na _ alive m.x _ _ _ _
    split
    · exact recoveryAccept_na _ alive m.x _ _ _ _
    refine NA.append (NA.append (fun o ho => ?_) (fun o ho => ?_)) (checkWaiting_na _ _)
    · simp only [List.mem_singleton] at ho; subst ho; rfl
    · simp only [List.mem_map] at ho; obtain ⟨q, _, rfl⟩ := ho; rfl

theorem hRecover_na (τ : RState C) (alive : Nat → Bool) (x : InstId) :
    NA (hRecover τ alive x).2 := by
  unfold hRecover
  have key : ∀ (τ0 : RState C) (r0 : InstRec C) (stop : Bool),
      NA (if stop = true then (τ0, ([] : List (Out C))) else
        match nextBallot τ0 r0.bal 0 with
        | none => (τ0, [])
        | some b =>
          (τ0.setInst x { r0 with bal := b, lb := some { (lbDefault : LbRec C) with
              clientProposals := r0.lb.bind (·.clientProposals), lastTriedBallot := b,
              prepareReplies := [recoverOK τ0 { r0 with bal := b } x], preparing := true } },
            [Out.ev (.selfReply (recoverOK τ0 { r0 with bal := b } x))] ++
              bcastPrepare τ0 alive x b)).2 := by
    intro τ0 r0 stop
    split
    · exact NA.nil
    · split
      · exact NA.nil
      · refine NA.append (fun o ho => ?_) (by unfold bcastPrepare; exact na_sendAll _ _ (by rfl))
        simp only [List.mem_singleton] at ho; subst ho; rfl
  rcases τ.inst x with _ | r0
  · exact key _ _ _
  · exact key _ _ _

theorem validateHere_na (τ : RState C) (x : InstId) (b : Int) (cmds : List C) (seq : Int)
    (deps : List Int) : NA (validateHere τ x b cmds seq deps).2.2 := by
  unfold validateHere
  dsimp only
  intro o ho
  simp only [List.mem_singleton] at ho; subst ho; rfl

theorem hValidate_na (τ : RState C) (m : Accept C) : NA (hValidate τ m).2 := by
  unfold hValidate
  dsimp only
  split
  · exact NA.nil
  · refine NA.append (validateHere_na _ _ _ _ _ _) (fun o ho => ?_)
    simp only [List.mem_singleton] at ho; subst ho; rfl

theorem hPreAccept_na (τ : RState C) (m : PreAccept C) : NA (hPreAccept τ m).2 := by
  unfold hPreAccept
  dsimp only
  split
  · exact NA.nil
  · intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> rfl

theorem hPropose_na (τ : RState C) (alive : Nat → Bool) (props : List (Proposal C)) :
    NA (hPropose τ alive props).2 := by
  unfold hPropose
  split
  · exact NA.nil
  · unfold startPhase1
    dsimp only
    intro o ho
    simp only [List.cons_append, List.nil_append, List.mem_cons] at ho
    rcases ho with rfl | ho
    · rfl
    · exact na_sendAll _ _ (by rfl) o ho

theorem recoverFromQuorum_na (τ : RState C) (alive : Nat → Bool) (x : InstId) :
    NA (recoverFromQuorum τ alive x).2 := by
  unfold recoverFromQuorum
  rcases hl : (τ.inst x).bind (·.lb) with _ | lb0
  · exact NA.nil
  dsimp only
  split
  · exact recoveryCommit_na τ alive x _ _ _
  split
  · exact recoveryAccept_na τ alive x _ _ _ _
  split
  · exact recoveryAccept_na τ alive x _ _ _ _
  split
  · exact recoveryAccept_na τ alive x _ _ _ _
  split
  · exact recoveryAccept_na τ alive x _ _ _ _
  refine NA.append (NA.append (validateHere_na _ _ _ _ _ _) (fun o ho => ?_))
    (hValidateOK_na _ alive _)
  simp only [List.mem_map] at ho
  obtain ⟨e, _, rfl⟩ := ho; rfl

theorem hPrepareReply_na (τ : RState C) (alive : Nat → Bool) (m : PrepareReply C) :
    NA (hPrepareReply τ alive m).2 := by
  unfold hPrepareReply
  dsimp only
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact NA.nil
  · dsimp only
    split
    · exact NA.nil
    split
    · exact NA.nil
    split
    · exact checkWaiting_na _ alive
    split
    · exact NA.nil
    exact NA.append (recoverFromQuorum_na _ alive m.x) (checkWaiting_na _ alive)

/-! ## `hAccept`, the one block with an AcceptOK -/

theorem getOrDefault_snd_cases (σ : RState C) (x : InstId) :
    σ.inst x = some (getOrDefault σ x).2 ∨ (getOrDefault σ x).2 = newInstanceDefault := by
  unfold getOrDefault; split <;> simp_all

/-- `hAccept`'s outputs: nothing; or, at a committed instance, the AcceptOK at its promise; or the
acceptance and the AcceptOK at the Accept's ballot. -/
theorem hAccept_cases (τ : RState C) (m : Accept C) :
    (hAccept τ m).2 = [] ∨
    (∃ r, τ.inst m.x = some r ∧ stCOMMITTED ≤ r.status ∧
      (hAccept τ m).2 = [.send m.leaderId (.acceptReply ⟨m.x, r.bal⟩)]) ∨
    (hAccept τ m).2 = [.ev (.accepted m.x m.ballot ⟨m.command, m.seq, m.deps⟩),
      .send m.leaderId (.acceptReply ⟨m.x, m.ballot⟩)] := by
  have hg := getOrDefault_snd_cases ((τ.bumpRecv m.ballot).bumpCrt m.x.q m.x.i) m.x
  simp only [bumpCrt_inst, bumpRecv_inst] at hg
  unfold hAccept
  dsimp only
  split
  · exact Or.inl rfl
  · split
    · rename_i hc
      rcases hg with hg | hg
      · exact Or.inr (Or.inl ⟨_, hg, hc, rfl⟩)
      · rw [hg] at hc; simp [newInstanceDefault, stNONE, stCOMMITTED] at hc
    · exact Or.inr (Or.inr rfl)

/-! ## The invariant -/

/-- A-ack's history part for an AcceptOK `a` sent by `fr`. -/
def AckW (S : Sys C) (fr : Nat) (a : AcceptReply) : Prop :=
  (∃ v, evAt S fr (.accepted a.x a.ballot v)) ∨
    ∃ b' v, b' ≤ a.ballot ∧ evAt S fr (.committed a.x b' v)

/-- **A-ack** (history part): every AcceptOK `(x, b)` sent by `fr` has `fr`'s acceptance at `b`,
or `fr`'s commit at a ballot `≤ b`. -/
def AckInv (S : Sys C) : Prop :=
  ∀ fr to a, (fr, to, Msg.acceptReply a) ∈ S.sent → AckW S fr a

/-- A replica step's AcceptOKs: each is backed by an acceptance among the outputs or by a commit
of the replica already logged in `S`. -/
def AckOuts (S : Sys C) (i : Nat) (os : List (Out C)) : Prop :=
  ∀ to a, Out.send to (.acceptReply a) ∈ os →
    (∃ v, Out.ev (.accepted a.x a.ballot v) ∈ os) ∨
      ∃ b' v, b' ≤ a.ballot ∧ evAt S i (.committed a.x b' v)

theorem AckOuts.of_na {S : Sys C} {i : Nat} {os : List (Out C)} (h : NA os) : AckOuts S i os :=
  fun to a ho => absurd (h _ ho) (by simp [Out.isAck, Msg.isAck])

theorem AckInv.apply {S T : Sys C} (hI : AckInv S) (hT : T.sent = S.sent) (hTe : T.evs = S.evs)
    (i : Nat) (σ : RState C) (os : List (Out C)) (hk : AckOuts S i os) :
    AckInv (T.apply i σ os) := by
  have lift : ∀ p e, evAt S p e → evAt (T.apply i σ os) p e := fun p e h =>
    mem_apply_evs.mpr (Or.inl (by rw [hTe]; exact h))
  intro fr to a h
  rcases mem_apply_sent.mp h with h0 | ⟨rfl, ho⟩
  · rw [hT] at h0
    rcases hI fr to a h0 with ⟨v, hv⟩ | ⟨b', v, hle, hv⟩
    · exact Or.inl ⟨v, lift _ _ hv⟩
    · exact Or.inr ⟨b', v, hle, lift _ _ hv⟩
  · rcases hk to a ho with ⟨v, hv⟩ | ⟨b', v, hle, hv⟩
    · exact Or.inl ⟨v, mem_apply_evs.mpr (Or.inr ⟨rfl, hv⟩)⟩
    · exact Or.inr ⟨b', v, hle, lift _ _ hv⟩

theorem hAccept_ackOuts {S : Sys C} (hR : Reachable S) (i : Nat) (m : Accept C) :
    AckOuts S i (hAccept (S.rs i) m).2 := by
  intro to a ho
  rcases hAccept_cases (S.rs i) m with h | ⟨r, hr, hc, h⟩ | h
  · rw [h] at ho; cases ho
  · rw [h] at ho
    simp only [List.mem_singleton, Out.send.injEq, Msg.acceptReply.injEq] at ho
    obtain ⟨-, rfl⟩ := ho
    exact Or.inr ⟨r.vbal, valOf r, (promises_rise S hR).2.2 i m.x r hr,
      ((commitEv_reachable S hR) i m.x r hr).2 hc⟩
  · rw [h] at ho ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
      Out.send.injEq, Msg.acceptReply.injEq] at ho
    obtain ⟨-, rfl⟩ := ho
    exact Or.inl ⟨⟨m.command, m.seq, m.deps⟩, List.mem_cons_self ..⟩

theorem ackInv_step {S S' : Sys C} (hR : Reachable S) (hI : AckInv S) (hs : Step S S') :
    AckInv S' := by
  cases hs with
  | propose i alive props _ _ _ =>
    exact hI.apply rfl rfl i _ _ (AckOuts.of_na (hPropose_na (S.rs i) alive props))
  | deliver fr to alive m rest _ _ =>
    refine hI.apply (T := ({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C))
      rfl rfl to _ _ ?_
    show AckOuts S to (hMsg (S.rs to) alive m).2
    cases m with
    | prepare pm => exact AckOuts.of_na (hPrepare_na _ pm)
    | prepareReply pm => exact AckOuts.of_na (hPrepareReply_na _ alive pm)
    | preAccept pm => exact AckOuts.of_na (hPreAccept_na _ pm)
    | preAcceptReply pm => exact AckOuts.of_na (hPreAcceptReply_na _ alive pm)
    | accept am => exact hAccept_ackOuts hR to am
    | acceptReply am => exact AckOuts.of_na (hAcceptReply_na _ alive am)
    | commit am => exact AckOuts.of_na (hCommit_na _ alive am)
    | validate am => exact AckOuts.of_na (hValidate_na _ am)
    | validateOK vm => exact AckOuts.of_na (hValidateOK_na _ alive vm)
    | waiting w => exact AckOuts.of_na (hWaiting_na _ alive w)
  | lose fr to m rest _ => exact hI
  | recover i alive x _ _ _ =>
    exact hI.apply rfl rfl i _ _ (AckOuts.of_na (hRecover_na (S.rs i) alive x))
  | beLeader i _ => exact hI

theorem ackInv_init (t : Bool) : AckInv (Sys.init (C := C) t) :=
  fun fr to a h => by simp [Sys.init] at h

theorem ackInv_reachable : ∀ S : Sys C, Reachable S → AckInv S :=
  reachable_induction _ ackInv_init (fun _ _ hR hI hs => ackInv_step hR hI hs)

/-- **A-ack**, history part (plan §11.2): an AcceptOK `(x, b)` sent by `fr` ⇒ `fr` accepted `x` at
`b`, or `fr` committed `x` at some `b' ≤ b`. -/
theorem ackWeak_reachable (S : Sys C) (hR : Reachable S) :
    ∀ fr to x b, (fr, to, Msg.acceptReply ⟨x, b⟩) ∈ S.sent →
      (∃ v, evAt S fr (.accepted x b v)) ∨ ∃ b' v, b' ≤ b ∧ evAt S fr (.committed x b' v) :=
  fun fr to x b h => ackInv_reachable S hR fr to ⟨x, b⟩ h

/-! ## `ackSound` from Paxos safety -/

/-- A commit at `b'` fixes every Accept at `b ≥ b'`. -/
def CommitDom (S : Sys C) : Prop :=
  ∀ x b' b v v', commitIssued S x b' v → b' ≤ b → acceptIssued S x b v' → v' = v

/-- **A-chosen** (plan §11.2), as a hypothesis: a committed value was fast-committed, or
slow-chosen at a ballot at most the commit's. -/
def AChosen (S : Sys C) : Prop :=
  ∀ x b v, commitIssued S x b v → fastCommitted S x v ∨ ∃ b0, b0 ≤ b ∧ slowChosen S x b0 v

theorem commitDom_of {S : Sys C} (hc : chosenSafe S) (hf : fastSafe S) (ha : AChosen S) :
    CommitDom S := by
  intro x b' b v v' hci hle hai
  rcases ha x b' v hci with hfc | ⟨b0, hb0, hsc⟩
  · exact (hf x v hfc).1 b v' hai
  · exact (hc x b0 v hsc).1 b v' (Int.le_trans hb0 hle) hai

theorem ackSound_of {S : Sys C} (hA : AckInv S) (hD : CommitDom S) : ackSound S := by
  intro fr to x b h
  rcases hA fr to ⟨x, b⟩ h with ⟨v, hv⟩ | ⟨b', v, hle, hv⟩
  · exact Or.inl ⟨v, hv⟩
  · exact Or.inr ⟨b', v, hv, fun v' hai => hD x b' b v v' (Or.inr ⟨fr, hv⟩) hle hai⟩

/-- **`ackSound`** (the `Inv` conjunct) of a reachable system satisfying `chosenSafe`, `fastSafe`
and A-chosen (the final induction proves those of the post-state first; §11.4's agreement case
reads `ackSound` of the pre-state only). -/
theorem ackSound_of_safe (S : Sys C) (hR : Reachable S) (hc : chosenSafe S) (hf : fastSafe S)
    (ha : AChosen S) : ackSound S :=
  ackSound_of (ackInv_reachable S hR) (commitDom_of hc hf ha)

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

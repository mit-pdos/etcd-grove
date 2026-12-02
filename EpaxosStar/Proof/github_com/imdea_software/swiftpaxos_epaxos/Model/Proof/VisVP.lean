/-
**VP** (ValidateOK provenance), for `visibility` (Inv. 2; h135's design,
/shared/tmp/zeldovich-proving-3/i76/h135/design.md): every ValidateOK sent carries the `inv` of its
acceptor's validation of `x` at its ballot. Only `hValidate` sends one: `validateHere`'s reply
`⟨σ.id, x, b, inv⟩` beside its event `validated x b cmds seq deps inv`, and `σ.id` is the replica
(A-id). Every other block sends none (`NVK`, Ack.lean's `NA` blocks for the kind `validateOK`).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Ack

@[expose] public section

set_option linter.unusedSectionVars false


namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

/-- A ValidateOK. -/
def Msg.isVok : Msg C → Bool
  | .validateOK _ => true
  | _ => false

def Out.isVok : Out C → Bool
  | .send _ m => m.isVok
  | _ => false

/-- No ValidateOK among the outputs. -/
def NVK (os : List (Out C)) : Prop := ∀ o ∈ os, o.isVok = false

theorem NVK.append {o1 o2 : List (Out C)} (h1 : NVK o1) (h2 : NVK o2) : NVK (o1 ++ o2) :=
  fun o ho => (List.mem_append.mp ho).elim (h1 o) (h2 o)

theorem NVK.nil : NVK (C := C) [] := fun _ h => by cases h

theorem nvk_sendAll (to : List Nat) (m : Msg C) (hm : m.isVok = false) : NVK (sendAll to m) := by
  intro o ho; obtain ⟨q, _, rfl⟩ := mem_sendAll.mp ho; exact hm

/-! ## The blocks without a ValidateOK -/

theorem committedHere_nvk (τ : RState C) (x : InstId) : NVK (committedHere τ x).2 := by
  unfold committedHere
  repeat' split
  all_goals first
    | exact NVK.nil
    | skip
  intro o ho
  simp only [List.mem_map] at ho
  obtain ⟨p, _, rfl⟩ := ho; rfl

theorem recoveryAccept_nvk (τ : RState C) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) (fv : Bool) :
    NVK (recoveryAccept τ alive x cmds seq deps fv).2 := by
  unfold recoveryAccept
  split
  · split
    · dsimp only
      refine NVK.append (NVK.append (fun o ho => ?_) (fun o ho => ?_)) (nvk_sendAll _ _ (by rfl))
      · simp only [List.mem_singleton] at ho; subst ho; rfl
      · split at ho
        · simp only [List.mem_singleton] at ho; subst ho; rfl
        · cases ho
    · exact NVK.nil
  · exact NVK.nil

theorem recoveryCommit_nvk (τ : RState C) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) :
    NVK (recoveryCommit τ alive x cmds seq deps).2 := by
  unfold recoveryCommit
  split
  · split
    · dsimp only
      refine NVK.append (NVK.append (fun o ho => ?_) (committedHere_nvk _ _)) (nvk_sendAll _ _ (by rfl))
      simp only [List.mem_singleton] at ho; subst ho; rfl
    · exact NVK.nil
  · exact NVK.nil

theorem endWait_nvk (τ : RState C) (alive : Nat → Bool) (x : InstId)
    {p : RState C × List (Out C)} (he : endWait τ alive x = some p) : NVK p.2 := by
  unfold endWait at he
  dsimp only at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (injection he with he; subst he
       first | exact recoveryCommit_nvk τ alive x _ _ _ | exact recoveryAccept_nvk τ alive x _ _ _ _)

theorem checkWaitingPass_nvk (τ : RState C) (alive : Nat → Bool) :
    NVK (checkWaitingPass τ alive).2.1 := by
  unfold checkWaitingPass
  dsimp only
  exact foldl_inv
    (fun acc : RState C × List (Out C) × List InstId × Bool => NVK acc.2.1)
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
    τ.waitingRecoveries (τ, [], [], false) NVK.nil (by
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
            · exact hacc.append (endWait_nvk σ2 alive iid he))

theorem checkWaitingN_nvk (alive : Nat → Bool) (k : Nat) (τ : RState C) :
    NVK (checkWaitingN alive k τ).2 := by
  induction k generalizing τ with
  | zero => exact NVK.nil
  | succ k ih =>
    unfold checkWaitingN
    dsimp only
    split
    · exact (checkWaitingPass_nvk τ alive).append (ih _)
    · exact checkWaitingPass_nvk τ alive

theorem checkWaiting_nvk (τ : RState C) (alive : Nat → Bool) : NVK (checkWaiting τ alive).2 :=
  checkWaitingN_nvk alive _ τ

theorem hPrepare_nvk (τ : RState C) (m : Prepare) : NVK (hPrepare τ m).2 := by
  unfold hPrepare
  dsimp only
  split
  · exact NVK.nil
  · intro o ho; simp only [List.mem_singleton] at ho; subst ho; rfl

theorem hWaiting_nvk (τ : RState C) (alive : Nat → Bool) (m : Waiting) :
    NVK (hWaiting τ alive m).2 := by
  unfold hWaiting
  dsimp only
  split
  · exact NVK.nil
  · exact checkWaiting_nvk _ alive

theorem hCommit_nvk (τ : RState C) (alive : Nat → Bool) (m : Accept C) :
    NVK (hCommit τ alive m).2 := by
  unfold hCommit
  dsimp only
  split
  · exact NVK.nil
  · split
    · exact NVK.nil
    · refine NVK.append (NVK.append (fun o ho => ?_) (committedHere_nvk _ _)) (checkWaiting_nvk _ _)
      simp only [List.mem_singleton] at ho; subst ho; rfl

theorem hAcceptReply_nvk (τ : RState C) (alive : Nat → Bool) (m : AcceptReply) :
    NVK (hAcceptReply τ alive m).2 := by
  unfold hAcceptReply
  split
  · exact NVK.nil
  · split
    · exact NVK.nil
    · dsimp only
      split
      · exact NVK.nil
      split
      · exact NVK.nil
      split
      · exact NVK.nil
      split
      · refine NVK.append (NVK.append (NVK.append (fun o ho => ?_) (committedHere_nvk _ _))
          (nvk_sendAll _ _ (by rfl))) (checkWaiting_nvk _ _)
        simp only [List.mem_singleton] at ho; subst ho; rfl
      · exact NVK.nil

theorem hPreAcceptReply_nvk (τ : RState C) (alive : Nat → Bool) (m : PreAcceptReply) :
    NVK (hPreAcceptReply τ alive m).2 := by
  unfold hPreAcceptReply
  split
  · exact NVK.nil
  · split
    · exact NVK.nil
    · dsimp only
      split
      · exact NVK.nil
      split
      · exact NVK.nil
      split
      · exact NVK.nil
      split
      · exact NVK.nil
      split
      · exact NVK.nil
      split
      · refine NVK.append (NVK.append (NVK.append (fun o ho => ?_) (committedHere_nvk _ _))
          (checkWaiting_nvk _ _)) (nvk_sendAll _ _ (by rfl))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl <;> rfl
      split
      · refine NVK.append (fun o ho => ?_) (nvk_sendAll _ _ (by rfl))
        simp only [List.mem_singleton] at ho; subst ho; rfl
      · exact NVK.nil

theorem hValidateOK_nvk (τ : RState C) (alive : Nat → Bool) (m : ValidateOK) :
    NVK (hValidateOK τ alive m).2 := by
  unfold hValidateOK
  dsimp only
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact NVK.nil
  · dsimp only
    split
    · exact NVK.nil
    split
    · exact NVK.nil
    split
    · exact NVK.nil
    split
    · exact recoveryAccept_nvk _ alive m.x _ _ _ _
    split
    · exact recoveryAccept_nvk _ alive m.x _ _ _ _
    refine NVK.append (NVK.append (fun o ho => ?_) (fun o ho => ?_)) (checkWaiting_nvk _ _)
    · simp only [List.mem_singleton] at ho; subst ho; rfl
    · simp only [List.mem_map] at ho; obtain ⟨q, _, rfl⟩ := ho; rfl

theorem hRecover_nvk (τ : RState C) (alive : Nat → Bool) (x : InstId) :
    NVK (hRecover τ alive x).2 := by
  unfold hRecover
  have key : ∀ (τ0 : RState C) (r0 : InstRec C) (stop : Bool),
      NVK (if stop = true then (τ0, ([] : List (Out C))) else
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
    · exact NVK.nil
    · split
      · exact NVK.nil
      · refine NVK.append (fun o ho => ?_) (by unfold bcastPrepare; exact nvk_sendAll _ _ (by rfl))
        simp only [List.mem_singleton] at ho; subst ho; rfl
  rcases τ.inst x with _ | r0
  · exact key _ _ _
  · exact key _ _ _

theorem validateHere_nvk (τ : RState C) (x : InstId) (b : Int) (cmds : List C) (seq : Int)
    (deps : List Int) : NVK (validateHere τ x b cmds seq deps).2.2 := by
  unfold validateHere
  dsimp only
  intro o ho
  simp only [List.mem_singleton] at ho; subst ho; rfl

theorem hPreAccept_nvk (τ : RState C) (m : PreAccept C) : NVK (hPreAccept τ m).2 := by
  unfold hPreAccept
  dsimp only
  split
  · exact NVK.nil
  · intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> rfl

theorem hPropose_nvk (τ : RState C) (alive : Nat → Bool) (props : List (Proposal C)) :
    NVK (hPropose τ alive props).2 := by
  unfold hPropose
  split
  · exact NVK.nil
  · unfold startPhase1
    dsimp only
    intro o ho
    simp only [List.cons_append, List.nil_append, List.mem_cons] at ho
    rcases ho with rfl | ho
    · rfl
    · exact nvk_sendAll _ _ (by rfl) o ho

theorem recoverFromQuorum_nvk (τ : RState C) (alive : Nat → Bool) (x : InstId) :
    NVK (recoverFromQuorum τ alive x).2 := by
  unfold recoverFromQuorum
  rcases hl : (τ.inst x).bind (·.lb) with _ | lb0
  · exact NVK.nil
  dsimp only
  split
  · exact recoveryCommit_nvk τ alive x _ _ _
  split
  · exact recoveryAccept_nvk τ alive x _ _ _ _
  split
  · exact recoveryAccept_nvk τ alive x _ _ _ _
  split
  · exact recoveryAccept_nvk τ alive x _ _ _ _
  split
  · exact recoveryAccept_nvk τ alive x _ _ _ _
  refine NVK.append (NVK.append (validateHere_nvk _ _ _ _ _ _) (fun o ho => ?_))
    (hValidateOK_nvk _ alive _)
  simp only [List.mem_map] at ho
  obtain ⟨e, _, rfl⟩ := ho; rfl

theorem hPrepareReply_nvk (τ : RState C) (alive : Nat → Bool) (m : PrepareReply C) :
    NVK (hPrepareReply τ alive m).2 := by
  unfold hPrepareReply
  dsimp only
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact NVK.nil
  · dsimp only
    split
    · exact NVK.nil
    split
    · exact NVK.nil
    split
    · exact checkWaiting_nvk _ alive
    split
    · exact NVK.nil
    exact NVK.append (recoverFromQuorum_nvk _ alive m.x) (checkWaiting_nvk _ alive)

/-! ## `hAccept`, the one block with an AcceptOK -/

theorem hAccept_nvk (τ : RState C) (m : Accept C) : NVK (hAccept τ m).2 := by
  unfold hAccept
  dsimp only
  split
  · exact NVK.nil
  · intro o ho
    simp only [List.mem_append, List.mem_singleton] at ho
    rcases ho with ho | rfl
    · revert ho; split
      · intro h; cases h
      · intro h; simp only [List.mem_singleton] at h; subst h; rfl
    · rfl

/-! ## `hValidate`, the one block with a ValidateOK -/

/-- Every ValidateOK among the outputs is the replica `i`'s, beside its validation event. -/
def VokOut (i : Nat) (os : List (Out C)) : Prop :=
  ∀ to (m : ValidateOK), Out.send to (.validateOK m) ∈ os →
    m.acceptorId = i ∧ ∃ c s d, Out.ev (.validated m.x m.ballot c s d m.inv) ∈ os

theorem VokOut.of_nvk {i : Nat} {os : List (Out C)} (h : NVK os) : VokOut i os :=
  fun to m ho => absurd (h _ ho) (by simp [Out.isVok, Msg.isVok])

theorem hValidate_vok (τ : RState C) (m : Accept C) : VokOut τ.id (hValidate τ m).2 := by
  unfold hValidate validateHere
  dsimp only
  split
  · intro to m' ho; cases ho
  · intro to m' ho
    rcases List.mem_append.mp ho with ho | ho
    · simp at ho
    · simp only [List.mem_singleton, Out.send.injEq, Msg.validateOK.injEq] at ho
      obtain ⟨-, rfl⟩ := ho
      exact ⟨by simp [getOrDefault_id], _, _, _, List.mem_append_left _ (List.mem_singleton_self _)⟩

/-! ## The invariant -/

/-- **VP**: a ValidateOK sent carries its acceptor's validation `inv` of `x` at its ballot. -/
def VPInv (S : Sys C) : Prop :=
  ∀ fr to (m : ValidateOK), (fr, to, Msg.validateOK m) ∈ S.sent →
    ∃ c s d, evAt S m.acceptorId (.validated m.x m.ballot c s d m.inv)

theorem VPInv.apply {S T : Sys C} (hI : VPInv S) (hT : T.sent = S.sent) (hTe : T.evs = S.evs)
    (i : Nat) (σ : RState C) (os : List (Out C)) (hk : VokOut i os) :
    VPInv (T.apply i σ os) := by
  intro fr to m h
  rcases mem_apply_sent.mp h with h0 | ⟨rfl, ho⟩
  · rw [hT] at h0
    obtain ⟨c, s, d, hv⟩ := hI fr to m h0
    exact ⟨c, s, d, mem_apply_evs.mpr (Or.inl (by rw [hTe]; exact hv))⟩
  · obtain ⟨hid, c, s, d, hv⟩ := hk to m ho
    rw [hid]
    exact ⟨c, s, d, mem_apply_evs.mpr (Or.inr ⟨rfl, hv⟩)⟩

theorem vpInv_step {S S' : Sys C} (hR : Reachable S) (hI : VPInv S) (hs : Step S S') :
    VPInv S' := by
  have hid := (namesInv_reachable S hR).id
  cases hs with
  | propose i alive props _ _ _ =>
    exact hI.apply rfl rfl i _ _ (VokOut.of_nvk (hPropose_nvk (S.rs i) alive props))
  | deliver fr to alive m rest _ _ =>
    refine hI.apply (T := ({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C))
      rfl rfl to _ _ ?_
    show VokOut to (hMsg (S.rs to) alive m).2
    cases m with
    | prepare pm => exact VokOut.of_nvk (hPrepare_nvk _ pm)
    | prepareReply pm => exact VokOut.of_nvk (hPrepareReply_nvk _ alive pm)
    | preAccept pm => exact VokOut.of_nvk (hPreAccept_nvk _ pm)
    | preAcceptReply pm => exact VokOut.of_nvk (hPreAcceptReply_nvk _ alive pm)
    | accept am => exact VokOut.of_nvk (hAccept_nvk _ am)
    | acceptReply am => exact VokOut.of_nvk (hAcceptReply_nvk _ alive am)
    | commit am => exact VokOut.of_nvk (hCommit_nvk _ alive am)
    | validate am =>
      have := hValidate_vok (S.rs to) am
      rw [hid to] at this
      exact this
    | validateOK vm => exact VokOut.of_nvk (hValidateOK_nvk _ alive vm)
    | waiting w => exact VokOut.of_nvk (hWaiting_nvk _ alive w)
  | lose fr to m rest _ => exact hI
  | recover i alive x _ _ _ =>
    exact hI.apply rfl rfl i _ _ (VokOut.of_nvk (hRecover_nvk (S.rs i) alive x))
  | beLeader i _ => exact hI

theorem vpInv_init (t : Bool) : VPInv (Sys.init (C := C) t) :=
  fun fr to a h => by simp [Sys.init] at h

theorem vpInv_reachable : ∀ S : Sys C, Reachable S → VPInv S :=
  reachable_induction _ vpInv_init (fun _ _ hR hI hs => vpInv_step hR hI hs)

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

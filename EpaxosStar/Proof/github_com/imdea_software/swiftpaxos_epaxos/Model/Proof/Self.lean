/-
No self-sends (notes/epaxos-optimized-quorum-plan.md §11.5, item 2's VU prerequisites): every
message a replica sends goes to another replica, and every message carrying a `leaderId` (and
every RecoverOK's `acceptorId`) names its sender. The broadcasts go to the first `n - 1` of `PreferredPeerOrder` (or the cyclic order
after `id`, `bcastPrepare`), which excludes `id`; the Validates and Waitings filter `id` out; a reply
goes to the request's `leaderId`, its sender, which is another replica.

Proved in the style of `Own.lean`, with `Mono` for the intermediate states (the outputs read only
the replica's `id` and `peerOrder`, which `Mono` keeps).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Own

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

/-- The sender a message names: the `leaderId` of a coordinator's message, the `acceptorId` of a
RecoverOK. -/
def Msg.leader : Msg C → Option Nat
  | .prepare m => some m.leaderId
  | .prepareReply m => some m.acceptorId
  | .preAccept m => some m.leaderId
  | .accept m => some m.leaderId
  | .commit m => some m.leaderId
  | .validate m => some m.leaderId
  | _ => none

/-- A replica whose broadcasts exclude itself. -/
def SelfSt (σ : RState C) : Prop := σ.id < nR ∧ ∀ q ∈ σ.peerOrder.take (nR - 1), q ≠ σ.id

/-- An output of replica `i` sends to another replica, naming `i` as its leader if any. -/
def SelfOut (i : Nat) (o : Out C) : Prop :=
  ∀ q m, o = .send q m → q ≠ i ∧ ∀ l, Msg.leader m = some l → l = i

/-- Every output of a list is `SelfOut` of `τ`'s id. -/
def SO (τ : RState C) (os : List (Out C)) : Prop := ∀ o ∈ os, SelfOut τ.id o

theorem SelfSt.mono {τ σ : RState C} (h : SelfSt τ) (hm : Mono τ σ) : SelfSt σ := by
  refine ⟨hm.id ▸ h.1, fun q hq => ?_⟩
  rw [hm.peerOrder] at hq; rw [hm.id]; exact h.2 q hq

namespace SO

variable {τ σ : RState C}

theorem of_mono (hm : Mono τ σ) {os : List (Out C)} (h : SO σ os) : SO τ os :=
  fun o ho => hm.id ▸ h o ho

theorem nil : SO τ [] := fun _ h => by cases h

theorem append {a b : List (Out C)} (ha : SO τ a) (hb : SO τ b) : SO τ (a ++ b) :=
  fun o ho => (List.mem_append.mp ho).elim (ha o) (hb o)

theorem ev (e : Ev C) : SO τ [.ev e] := fun o ho => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; subst ho; intro _ _ h; cases h

theorem evs {os : List (Out C)} (h : ∀ o ∈ os, ∃ e, o = .ev e) : SO τ os := fun o ho => by
  obtain ⟨e, rfl⟩ := h o ho; intro _ _ h; cases h

theorem reps (ps : List (Proposal C)) : SO τ (ps.map .repropose) := fun o ho => by
  simp only [List.mem_map] at ho; obtain ⟨p, _, rfl⟩ := ho; intro _ _ h; cases h

theorem reply {q : Nat} {m : Msg C} (hq : q ≠ τ.id) (hm : Msg.leader m = none) :
    SO τ [.send q m] := fun o ho => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; subst ho
  intro q' m' h; cases h; exact ⟨hq, fun l hl => by rw [hm] at hl; cases hl⟩

theorem sendAll {to : List Nat} {m : Msg C} (hto : ∀ q ∈ to, q ≠ τ.id)
    (hm : ∀ l, Msg.leader m = some l → l = τ.id) : SO τ (model.sendAll to m) := fun o ho => by
  obtain ⟨q, hq, rfl⟩ := mem_sendAll.mp ho
  intro q' m' h; cases h; exact ⟨hto q hq, hm⟩

end SO

theorem cyc_ne {i j : Nat} (hi : i < nR) (hj : j < nR - 1) : (i + 1 + j) % nR ≠ i := by
  by_cases h : i + 1 + j < nR
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem cyc_take_ne {i : Nat} (hi : i < nR) :
    ∀ q ∈ ((List.range nR).map (fun j => (i + 1 + j) % nR)).take (nR - 1), q ≠ i := by
  intro q hq
  rw [List.mem_iff_getElem] at hq
  obtain ⟨k, hk, rfl⟩ := hq
  simp only [List.length_take, List.length_map, List.length_range] at hk
  simp only [List.getElem_take, List.getElem_map, List.getElem_range]
  exact cyc_ne hi (by omega)

theorem bcastTo_ne {σ : RState C} (h : SelfSt σ) {alive : Nat → Bool} {k : Nat} :
    ∀ q ∈ bcastTo σ alive k, q ≠ σ.id := by
  intro q hq
  unfold bcastTo at hq
  exact h.2 q (List.mem_filter.mp (List.mem_of_mem_take hq)).1

theorem bcastAcceptOf_so {τ σ : RState C} (h : SelfSt τ) (hm : Mono τ σ) (alive : Nat → Bool)
    (x : InstId) (lb : LbRec C) : SO τ (bcastAcceptOf σ alive x lb) := by
  unfold bcastAcceptOf
  exact SO.of_mono hm (SO.sendAll (bcastTo_ne (h.mono hm))
    (fun l hl => by simp only [Msg.leader, Option.some.injEq] at hl; exact hl.symm))

theorem bcastCommitOf_so {τ σ : RState C} (h : SelfSt τ) (hm : Mono τ σ) (alive : Nat → Bool)
    (x : InstId) (lb : LbRec C) : SO τ (bcastCommitOf σ alive x lb) := by
  unfold bcastCommitOf
  exact SO.of_mono hm (SO.sendAll (bcastTo_ne (h.mono hm))
    (fun l hl => by simp only [Msg.leader, Option.some.injEq] at hl; exact hl.symm))

theorem bcastPrepare_so {τ : RState C} (h : SelfSt τ) (alive : Nat → Bool) (x : InstId)
    (b : Int) : SO τ (bcastPrepare τ alive x b) := by
  unfold bcastPrepare
  refine SO.sendAll (fun q hq => ?_)
    (fun l hl => by simp only [Msg.leader, Option.some.injEq] at hl; exact hl.symm)
  obtain ⟨hq, -⟩ := List.mem_filter.mp hq
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  exact cyc_ne h.1 (List.mem_range.mp hj)

/-! ## The building blocks -/

theorem committedHere_so {τ : RState C} (x : InstId) : SO τ (committedHere τ x).2 := by
  unfold committedHere
  repeat' split
  all_goals first
    | exact SO.nil
    | exact SO.reps _

theorem recoveryAccept_so {τ : RState C} (h : SelfSt τ) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) (fv : Bool) :
    SO τ (recoveryAccept τ alive x cmds seq deps fv).2 := by
  unfold recoveryAccept
  split
  · split
    · dsimp only
      refine SO.append (SO.append (SO.ev _) ?_) (bcastAcceptOf_so h
        (((Mono.refl τ).setInst _ _).bumpCrt _ _ |>.updateConflicts _ _ _) alive x _)
      split
      · exact SO.ev _
      · exact SO.nil
    · exact SO.nil
  · exact SO.nil

theorem rc_tail_so {τ σ1 : RState C} (h : SelfSt τ) (hm : Mono τ σ1) (x : InstId)
    (alive : Nat → Bool) (e : Ev C) (lb : LbRec C) :
    SO τ ([.ev e] ++ (committedHere σ1 x).2 ++ bcastCommitOf (committedHere σ1 x).1 alive x lb) :=
  SO.append (SO.append (SO.ev _) (SO.of_mono hm (committedHere_so x)))
    (bcastCommitOf_so h (hm.committedHere x) alive x _)

theorem recoveryCommit_so {τ : RState C} (h : SelfSt τ) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) :
    SO τ (recoveryCommit τ alive x cmds seq deps).2 := by
  unfold recoveryCommit
  split
  · split
    · dsimp only
      exact rc_tail_so h ((((Mono.refl τ).setInst _ _).bumpCrt _ _).updateConflicts _ _ _) x alive _ _
    · exact SO.nil
  · exact SO.nil

theorem endWait_so {τ : RState C} (h : SelfSt τ) (alive : Nat → Bool) (x : InstId)
    {p : RState C × List (Out C)} (he : endWait τ alive x = some p) : SO τ p.2 := by
  unfold endWait at he
  dsimp only at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (injection he with he; subst he
       first | exact recoveryCommit_so h alive x _ _ _ | exact recoveryAccept_so h alive x _ _ _ _)

theorem checkWaitingPass_so {τ : RState C} (h : SelfSt τ) (alive : Nat → Bool) :
    SO τ (checkWaitingPass τ alive).2.1 := by
  unfold checkWaitingPass
  dsimp only
  have key := foldl_inv
    (fun acc : RState C × List (Out C) × List InstId × Bool => Mono τ acc.1 ∧ SO τ acc.2.1)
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
    τ.waitingRecoveries (τ, [], [], false) ⟨Mono.refl τ, SO.nil⟩ ?_
  · exact key.2
  · intro acc iid _ hacc
    rcases acc with ⟨σ1, outs, still, pr⟩
    dsimp only at hacc ⊢
    split
    · exact hacc
    · split
      · exact hacc
      · rcases hr : recoveryLB σ1 iid _ with ⟨σ2, _ | lb⟩
        · dsimp only
          exact ⟨hacc.1.recoveryLB_of hr, hacc.2⟩
        · dsimp only
          have he2 := (recoveryLB_some hr).1
          subst he2
          rcases he : endWait σ2 alive iid with _ | ⟨σ3, o⟩
          · exact hacc
          · dsimp only
            refine ⟨(hacc.1.endWait alive iid he).modLb _ _, SO.append hacc.2 ?_⟩
            exact SO.of_mono hacc.1 (endWait_so (h.mono hacc.1) alive iid he)

theorem checkWaitingN_so (alive : Nat → Bool) (k : Nat) {τ : RState C} (h : SelfSt τ) :
    SO τ (checkWaitingN alive k τ).2 := by
  induction k generalizing τ with
  | zero => exact SO.nil
  | succ k ih =>
    unfold checkWaitingN
    dsimp only
    split
    · have hm := (Mono.refl τ).checkWaitingPass alive
      exact SO.append (checkWaitingPass_so h alive) (SO.of_mono hm (ih (h.mono hm)))
    · exact checkWaitingPass_so h alive

theorem checkWaiting_so {τ : RState C} (h : SelfSt τ) (alive : Nat → Bool) :
    SO τ (checkWaiting τ alive).2 :=
  checkWaitingN_so alive _ h

/-- `committedHere` then `checkWaiting`, from a later state `σ1`. -/
theorem commit_chain_so {τ σ1 : RState C} (h : SelfSt τ) (hm : Mono τ σ1) (x : InstId)
    (alive : Nat → Bool) :
    SO τ (committedHere σ1 x).2 ∧ SO τ (checkWaiting (committedHere σ1 x).1 alive).2 :=
  ⟨SO.of_mono hm (committedHere_so x),
   SO.of_mono (hm.committedHere x) (checkWaiting_so (h.mono (hm.committedHere x)) alive)⟩

theorem cc_tail_so {τ σ1 : RState C} (h : SelfSt τ) (hm : Mono τ σ1) (x : InstId)
    (alive : Nat → Bool) (e : Ev C) :
    SO τ ([.ev e] ++ (committedHere σ1 x).2 ++ (checkWaiting (committedHere σ1 x).1 alive).2) :=
  have hc := commit_chain_so h hm x alive
  SO.append (SO.append (SO.ev _) hc.1) hc.2

theorem acr_tail_so {τ σ1 : RState C} (h : SelfSt τ) (hm : Mono τ σ1) (x : InstId)
    (alive : Nat → Bool) (e : Ev C) (lb : LbRec C) :
    SO τ ([.ev e] ++ (committedHere σ1 x).2 ++ bcastCommitOf (committedHere σ1 x).1 alive x lb ++
      (checkWaiting (committedHere σ1 x).1 alive).2) :=
  have hc := commit_chain_so h hm x alive
  SO.append (SO.append (SO.append (SO.ev _) hc.1) (bcastCommitOf_so h (hm.committedHere x) alive x _)) hc.2

theorem par_tail_so {τ σ1 : RState C} (h : SelfSt τ) (hm : Mono τ σ1) (x : InstId)
    (alive : Nat → Bool) (e1 e2 : Ev C) (lb : LbRec C) :
    SO τ ([.ev e1, .ev e2] ++ (committedHere σ1 x).2 ++
      (checkWaiting (committedHere σ1 x).1 alive).2 ++
      bcastCommitOf (checkWaiting (committedHere σ1 x).1 alive).1 alive x lb) := by
  have hc := commit_chain_so h hm x alive
  refine SO.append (SO.append (SO.append ?_ hc.1) hc.2)
    (bcastCommitOf_so h ((hm.committedHere x).checkWaiting alive) alive x _)
  exact SO.append (SO.ev e1) (SO.ev e2)

/-! ## The handlers -/

/-- The request's leader is another replica. -/
def LeadOther (τ : RState C) (m : Msg C) : Prop := ∀ l, Msg.leader m = some l → l ≠ τ.id

theorem hPrepare_so {τ : RState C} (m : Prepare) (hin : m.leaderId ≠ τ.id) :
    SO τ (hPrepare τ m).2 := by
  unfold hPrepare
  dsimp only
  split
  · exact SO.nil
  · rename_i hb
    intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; subst ho
    intro q' m' h; cases h
    refine ⟨hin, fun l hl => ?_⟩
    simp only [Msg.leader, recoverOK, Option.some.injEq] at hl
    rw [← hl, getOrDefault_id, bumpRecv_id]

theorem validateHere_so {τ σ : RState C} (x : InstId) (b : Int) (cmds : List C) (seq : Int)
    (deps : List Int) : SO τ (validateHere σ x b cmds seq deps).2.2 := by
  unfold validateHere
  exact SO.ev _

theorem hValidate_so {τ : RState C} (m : Accept C) (hin : m.leaderId ≠ τ.id) :
    SO τ (hValidate τ m).2 := by
  unfold hValidate
  dsimp only
  split
  · exact SO.nil
  · exact SO.append (validateHere_so _ _ _ _ _) (SO.reply hin rfl)

theorem hWaiting_so {τ : RState C} (h : SelfSt τ) (alive : Nat → Bool) (m : Waiting) :
    SO τ (hWaiting τ alive m).2 := by
  unfold hWaiting
  dsimp only
  split
  · exact SO.nil
  · have h1 := (Mono.refl τ).getOrDefault m.x
    have h3 : Mono τ (if m.k > (getOrDefault τ m.x).2.waitingK then
        (getOrDefault τ m.x).1.setInst m.x { (getOrDefault τ m.x).2 with waitingK := m.k }
        else (getOrDefault τ m.x).1) := by
      split
      · exact h1.setInst _ _
      · exact h1
    exact SO.of_mono h3 (checkWaiting_so (h.mono h3) alive)

theorem hCommit_so {τ : RState C} (h : SelfSt τ) (alive : Nat → Bool) (m : Accept C) :
    SO τ (hCommit τ alive m).2 := by
  unfold hCommit
  dsimp only
  split
  · exact SO.nil
  · split
    · exact SO.nil
    · exact cc_tail_so h ((((((Mono.refl τ).bumpCrt m.x.q m.x.i).bumpRecv m.ballot).getOrDefault
        m.x).setInst m.x _).updateConflicts _ _ _) m.x alive _

theorem hAccept_so {τ : RState C} (m : Accept C) (hin : m.leaderId ≠ τ.id) :
    SO τ (hAccept τ m).2 := by
  unfold hAccept
  dsimp only
  split
  · exact SO.nil
  · split
    · exact SO.append SO.nil (SO.reply hin rfl)
    · exact SO.append (SO.ev _) (SO.reply hin rfl)

theorem hAcceptReply_so {τ : RState C} (h : SelfSt τ) (alive : Nat → Bool) (m : AcceptReply) :
    SO τ (hAcceptReply τ alive m).2 := by
  unfold hAcceptReply
  split
  · exact SO.nil
  · split
    · exact SO.nil
    · dsimp only
      split
      · exact SO.nil
      split
      · exact SO.nil
      split
      · exact SO.nil
      split
      · exact acr_tail_so h (((Mono.refl τ).bumpRecv m.ballot).setInst m.x _) m.x alive _ _
      · exact SO.nil

theorem hPreAcceptReply_so {τ : RState C} (h : SelfSt τ) (alive : Nat → Bool)
    (m : PreAcceptReply) : SO τ (hPreAcceptReply τ alive m).2 := by
  unfold hPreAcceptReply
  split
  · exact SO.nil
  · split
    · exact SO.nil
    · dsimp only
      split
      · exact SO.nil
      split
      · exact SO.nil
      split
      · exact SO.nil
      split
      · exact SO.nil
      split
      · exact SO.nil
      split
      · exact par_tail_so h (((Mono.refl τ).bumpRecv m.ballot).setInst m.x _) m.x alive _ _ _
      split
      · exact SO.append (SO.ev _)
          (bcastAcceptOf_so h (((Mono.refl τ).bumpRecv m.ballot).setInst m.x _) alive m.x _)
      · exact SO.nil

/-- `hValidateOK`'s `waitingK` update (l. 68). -/
def wK (σ : RState C) (x : InstId) (k : Int) : RState C :=
  match σ.inst x with
  | some r => if k > r.waitingK then σ.setInst x { r with waitingK := k } else σ
  | none => σ

theorem waitingK_mono {τ σ : RState C} (h : Mono τ σ) (x : InstId) (k : Int) :
    Mono τ (wK σ x k) := by
  unfold wK
  split
  · split
    · exact h.setInst _ _
    · exact h
  · exact h

/-- `hValidateOK`'s wait (l. 67-68): the Waitings go to every other replica. -/
theorem wait_tail_so {τ σ : RState C} (h : SelfSt τ) (hm : Mono τ σ) (x : InstId) (k : Int)
    (alive : Nat → Bool) (e : Ev C) :
    SO τ ([.ev e] ++ ((List.range nR).filter (· ≠ (wK σ x k).id)).map
        (fun q => Out.send q (.waiting ⟨x, k⟩)) ++
      (checkWaiting { wK σ x k with waitingRecoveries := (wK σ x k).waitingRecoveries ++ [x] }
        alive).2) := by
  have hm4 := waitingK_mono hm x k
  have hm5 := hm4.waitingRecoveries ((wK σ x k).waitingRecoveries ++ [x])
  refine SO.append (SO.append (SO.ev _) ?_) (SO.of_mono hm5 (checkWaiting_so (h.mono hm5) alive))
  intro o ho
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at ho
  obtain ⟨q, ⟨_, hq⟩, rfl⟩ := ho
  intro q' m' he
  cases he
  exact ⟨fun e => hq (e.trans hm4.id.symm), fun l hl => by simp [Msg.leader] at hl⟩

theorem hValidateOK_so {τ : RState C} (h : SelfSt τ) (alive : Nat → Bool) (m : ValidateOK) :
    SO τ (hValidateOK τ alive m).2 := by
  unfold hValidateOK
  dsimp only
  have h0 := (Mono.refl τ).bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact SO.nil
  · have he := (recoveryLB_some hr).1
    subst he
    dsimp only
    have hm := h0.modLb m.x (fun _ => { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv })
    split
    · exact SO.nil
    split
    · exact SO.nil
    split
    · exact SO.nil
    have hm2 := hm.modLb m.x (fun lb => { lb with validating := false })
    split
    · exact SO.of_mono hm2 (recoveryAccept_so (h.mono hm2) alive m.x _ _ _ _)
    split
    · exact SO.of_mono hm2 (recoveryAccept_so (h.mono hm2) alive m.x _ _ _ _)
    have hm3 := hm2.modLb m.x (fun lb => { lb with waiting := true })
    exact wait_tail_so h hm3 m.x _ alive _

theorem rfq_val_core_so {τ σa : RState C} (h : SelfSt τ) (hS : Mono τ σa) (alive : Nat → Bool)
    (x : InstId) (b : Int) (cmd : List C) (seq : Int) (deps : List Int) (sends : List (Out C))
    (hs : ∀ o ∈ sends, ∃ q a, o = .send q (.validate a) ∧
      q ≠ (validateHere σa x b cmd seq deps).1.id ∧ a.leaderId = (validateHere σa x b cmd seq deps).1.id) :
    SO τ ((validateHere σa x b cmd seq deps).2.2 ++ sends ++
        (hValidateOK (validateHere σa x b cmd seq deps).1 alive
          (validateHere σa x b cmd seq deps).2.1).2) := by
  have hv := hS.validateHere x b cmd seq deps
  refine SO.append (SO.append (validateHere_so _ _ _ _ _) ?_)
    (SO.of_mono hv (hValidateOK_so (h.mono hv) alive _))
  intro o ho
  obtain ⟨q, a, rfl, hq, ha⟩ := hs o ho
  intro q' m' heq
  cases heq
  refine ⟨fun e => hq (e.trans hv.id.symm), fun l hl => ?_⟩
  simp only [Msg.leader, Option.some.injEq] at hl
  rw [← hl, ha, hv.id]

theorem recoverFromQuorum_so {τ : RState C} (h : SelfSt τ) (alive : Nat → Bool) (x : InstId) :
    SO τ (recoverFromQuorum τ alive x).2 := by
  unfold recoverFromQuorum
  split
  · exact SO.nil
  · dsimp only
    split
    · exact recoveryCommit_so h alive x _ _ _
    split
    · exact recoveryAccept_so h alive x _ _ _ _
    split
    · exact recoveryAccept_so h alive x _ _ _ _
    split
    · exact recoveryAccept_so h alive x _ _ _ _
    split
    · exact recoveryAccept_so h alive x _ _ _ _
    refine rfq_val_core_so h ((Mono.refl τ).modLb x _) alive x _ _ _ _ _ ?_
    intro o ho
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at ho
    obtain ⟨e, ⟨_, he⟩, rfl⟩ := ho
    exact ⟨_, _, rfl, he, rfl⟩

theorem hPrepareReply_so {τ : RState C} (h : SelfSt τ) (alive : Nat → Bool)
    (m : PrepareReply C) : SO τ (hPrepareReply τ alive m).2 := by
  unfold hPrepareReply
  dsimp only
  have h0 := (Mono.refl τ).bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact SO.nil
  · have he := (recoveryLB_some hr).1
    subst he
    dsimp only
    have hm := h0.modLb m.x (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] })
    split
    · exact SO.nil
    split
    · exact SO.nil
    split
    · exact SO.of_mono hm (checkWaiting_so (h.mono hm) alive)
    split
    · exact SO.nil
    have hm2 := hm.modLb m.x (fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length })
    have hq := hm2.recoverFromQuorum alive m.x
    exact SO.append (SO.of_mono hm2 (recoverFromQuorum_so (h.mono hm2) alive m.x))
      (SO.of_mono hq (checkWaiting_so (h.mono hq) alive))

theorem hRecover_so {τ : RState C} (h : SelfSt τ) (alive : Nat → Bool) (x : InstId) :
    SO τ (hRecover τ alive x).2 := by
  unfold hRecover
  have key : ∀ (τ0 : RState C) (r0 : InstRec C) (stop : Bool), Mono τ τ0 →
      SO τ (if stop = true then (τ0, ([] : List (Out C))) else
        match nextBallot τ0 r0.bal 0 with
        | none => (τ0, [])
        | some b =>
          (τ0.setInst x { r0 with bal := b, lb := some { (lbDefault : LbRec C) with
              clientProposals := r0.lb.bind (·.clientProposals), lastTriedBallot := b,
              prepareReplies := [recoverOK τ0 { r0 with bal := b } x], preparing := true } },
            [Out.ev (.selfReply (recoverOK τ0 { r0 with bal := b } x))] ++
              bcastPrepare τ0 alive x b)).2 := by
    intro τ0 r0 stop h0
    split
    · exact SO.nil
    · split
      · exact SO.nil
      · exact SO.append (SO.ev _) (SO.of_mono h0 (bcastPrepare_so (h.mono h0) alive x _))
  rcases hh : τ.inst x with _ | r0
  · exact key _ newInstanceDefault false ((Mono.refl τ).setInst _ _)
  · exact key _ _ _ (Mono.refl τ)

theorem hPreAccept_so {τ : RState C} (m : PreAccept C) (hin : m.leaderId ≠ τ.id) :
    SO τ (hPreAccept τ m).2 := by
  unfold hPreAccept
  dsimp only
  split
  · exact SO.nil
  · exact SO.append (SO.ev _) (SO.reply hin rfl)

theorem hPropose_so {τ : RState C} (h : SelfSt τ) (alive : Nat → Bool) (props : List (Proposal C)) :
    SO τ (hPropose τ alive props).2 := by
  unfold hPropose
  split
  · exact SO.nil
  · unfold startPhase1
    dsimp only
    have hm : Mono τ { τ with crtInstance := upd τ.crtInstance τ.id (τ.crtInstance τ.id + 1) } :=
      (Mono.refl τ).crtSet _ _ (by omega)
    refine SO.append (SO.ev _) (SO.of_mono hm (SO.sendAll (bcastTo_ne (h.mono hm)) ?_))
    intro l hl
    simp only [Msg.leader, Option.some.injEq] at hl
    rw [← hl]; rfl

theorem hMsg_so {τ : RState C} (h : SelfSt τ) (alive : Nat → Bool) (m : Msg C)
    (hin : LeadOther τ m) : SO τ (hMsg τ alive m).2 := by
  cases m with
  | prepare m => exact hPrepare_so m (hin _ rfl)
  | prepareReply m => exact hPrepareReply_so h alive m
  | preAccept m => exact hPreAccept_so m (hin _ rfl)
  | preAcceptReply m => exact hPreAcceptReply_so h alive m
  | accept m => exact hAccept_so m (hin _ rfl)
  | acceptReply m => exact hAcceptReply_so h alive m
  | commit m => exact hCommit_so h alive m
  | validate m => exact hValidate_so m (hin _ rfl)
  | validateOK m => exact hValidateOK_so h alive m
  | waiting m => exact hWaiting_so h alive m

/-! ## The system invariant -/

/-- **No self-sends**: every replica below `n` broadcasts to others, and every message sent goes to
another replica and names its sender as its leader. -/
structure SelfInv (S : Sys C) : Prop where
  st : ∀ i, i < nR → SelfSt (S.rs i)
  msg : ∀ fr to m, (fr, to, m) ∈ S.sent → fr ≠ to ∧ ∀ l, Msg.leader m = some l → l = fr

theorem SelfInv.apply {S : Sys C} (hI : SelfInv S) (i : Nat) (hi : i < nR) (hid : (S.rs i).id = i)
    (σ : RState C) (os : List (Out C)) (hm : Mono (S.rs i) σ) (hk : SO (S.rs i) os) :
    SelfInv (S.apply i σ os) := by
  refine ⟨fun j hj => ?_, fun fr to m h => ?_⟩
  · simp only [Sys.apply_rs, upd_apply]; split
    · rename_i hji; subst hji; exact (hI.st j hj).mono hm
    · exact hI.st j hj
  · simp only [Sys.apply_sent, List.mem_append, List.mem_filterMap] at h
    rcases h with h | ⟨o, ho, h⟩
    · exact hI.msg fr to m h
    · cases o <;> simp [Out.sendOf] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have := hk _ ho _ _ rfl
      rw [hid] at this
      exact ⟨fun e => this.1 e.symm, this.2⟩

theorem SelfInv.of_rs {S S' : Sys C} (hI : SelfInv S)
    (hrs : ∀ j, (S'.rs j).id = (S.rs j).id ∧ (S'.rs j).peerOrder = (S.rs j).peerOrder)
    (hsent : S'.sent = S.sent) : SelfInv S' := by
  refine ⟨fun j hj => ?_, fun fr to m h => ?_⟩
  · have := hI.st j hj
    exact ⟨(hrs j).1 ▸ this.1, fun q hq => by rw [(hrs j).2] at hq; rw [(hrs j).1]; exact this.2 q hq⟩
  · rw [hsent] at h; exact hI.msg fr to m h

theorem selfInv_step {S S' : Sys C} (hN : NamesInv S) (hB : BallotInv S) (hI : SelfInv S)
    (hs : Step S S') : SelfInv S' := by
  cases hs with
  | propose i alive props hi _ _ =>
    exact hI.apply i hi (hN.id i) _ _ ((Mono.refl _).hPropose alive props)
      (hPropose_so (hI.st i hi) alive props)
  | deliver fr to alive m rest hto hnet =>
    have hI' : SelfInv { S with net := upd S.net fr (upd (S.net fr) to rest) } :=
      hI.of_rs (fun _ => ⟨rfl, rfl⟩) rfl
    have hsent := hB.net fr to m (by rw [hnet]; exact List.mem_cons_self ..)
    have hm := hI.msg fr to m hsent
    refine hI'.apply to hto (hN.id to) _ _ ((Mono.refl _).hMsg alive m)
      (hMsg_so (hI.st to hto) alive m (fun l hl => ?_))
    show l ≠ (S.rs to).id
    rw [hN.id to, hm.2 l hl]; exact hm.1
  | lose fr to m rest hnet => exact hI.of_rs (fun _ => ⟨rfl, rfl⟩) rfl
  | recover i alive x hi _ _ =>
    exact hI.apply i hi (hN.id i) _ _ ((Mono.refl _).hRecover alive x)
      (hRecover_so (hI.st i hi) alive x)
  | beLeader i _ =>
    refine hI.of_rs (fun j => ?_) rfl
    by_cases h : j = i
    · subst h; simp
    · simp [upd_other _ _ _ _ h]

theorem selfInv_init (t : Bool) : SelfInv (Sys.init (C := C) t) := by
  refine ⟨fun i hi => ⟨hi, ?_⟩, fun fr to m h => by simp [Sys.init] at h⟩
  exact cyc_take_ne hi

/-- Every reachable system satisfies no-self-sends. -/
theorem selfInv_reachable : ∀ S : Sys C, Reachable S → SelfInv S :=
  reachable_induction _ selfInv_init (fun S _ hR hI hs =>
    selfInv_step (namesInv_reachable S hR) (ballotInv_reachable S hR) hI hs)

/-- **No self-sends** (plan §11.5 item 2): every message is sent to another replica, and a
coordinator's message names its sender as `leaderId`. -/
theorem no_self_sends (S : Sys C) (hR : Reachable S) :
    ∀ fr to m, (fr, to, m) ∈ S.sent → fr ≠ to ∧ ∀ l, Msg.leader m = some l → l = fr :=
  (selfInv_reachable S hR).msg

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

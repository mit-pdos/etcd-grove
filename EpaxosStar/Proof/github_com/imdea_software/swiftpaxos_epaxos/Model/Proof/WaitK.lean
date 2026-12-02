/-
**A-waitK** (notes/epaxos-optimized-quorum-plan.md §11.2): a replica's instance with
`waitingK > 0` has a `waitingSent x k` event (of some replica) with `k ≥ waitingK`.

`waitingK` is written by `startPhase1` and `newInstanceDefault` (0), by `hValidateOK` (l. 68: the
`rmax` it sends, with its `waitingSent` event in the same outputs) and by `hWaiting` (l. 69: the
`k` of a delivered Waiting, which its sender logged as `waitingSent`); every other write is
`{ r with … }` of the record held there. **`WInv`**: per replica `WSt W` (`W` the system's
`waitingSent` events), and every Waiting sent is backed by its sender's `waitingSent`.

Per block: `WSt W τ → WSt W σ` for every `W` (the blocks that keep `waitingK`); `WB` (the same,
given the block's own `waitingSent` events in `W`) for `hValidateOK` and its callers; `hWaiting`
given its message's event. Outputs: `NW` (no Waiting sent) and `WOut` (each Waiting sent has its
`waitingSent` among the outputs).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Recorded

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

/-! ## Outputs: Waiting sends -/

def Msg.isWait : Msg C → Bool
  | .waiting _ => true
  | _ => false

def Out.isWait : Out C → Bool
  | .send _ m => m.isWait
  | _ => false

/-- No Waiting among the outputs. -/
def NW (os : List (Out C)) : Prop := ∀ o ∈ os, o.isWait = false

theorem NW.append {o1 o2 : List (Out C)} (h1 : NW o1) (h2 : NW o2) : NW (o1 ++ o2) :=
  fun o ho => (List.mem_append.mp ho).elim (h1 o) (h2 o)

theorem NW.nil : NW (C := C) [] := fun _ h => by cases h

theorem nw_sendAll (to : List Nat) (m : Msg C) (hm : m.isWait = false) : NW (sendAll to m) := by
  intro o ho; obtain ⟨q, _, rfl⟩ := mem_sendAll.mp ho; exact hm

/-! ## The blocks without an Waiting send -/

theorem committedHere_nw (τ : RState C) (x : InstId) : NW (committedHere τ x).2 := by
  unfold committedHere
  repeat' split
  all_goals first
    | exact NW.nil
    | skip
  intro o ho
  simp only [List.mem_map] at ho
  obtain ⟨p, _, rfl⟩ := ho; rfl

theorem recoveryAccept_nw (τ : RState C) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) (fv : Bool) :
    NW (recoveryAccept τ alive x cmds seq deps fv).2 := by
  unfold recoveryAccept
  split
  · split
    · dsimp only
      refine NW.append (NW.append (fun o ho => ?_) (fun o ho => ?_)) (nw_sendAll _ _ (by rfl))
      · simp only [List.mem_singleton] at ho; subst ho; rfl
      · split at ho
        · simp only [List.mem_singleton] at ho; subst ho; rfl
        · cases ho
    · exact NW.nil
  · exact NW.nil

theorem recoveryCommit_nw (τ : RState C) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) :
    NW (recoveryCommit τ alive x cmds seq deps).2 := by
  unfold recoveryCommit
  split
  · split
    · dsimp only
      refine NW.append (NW.append (fun o ho => ?_) (committedHere_nw _ _)) (nw_sendAll _ _ (by rfl))
      simp only [List.mem_singleton] at ho; subst ho; rfl
    · exact NW.nil
  · exact NW.nil

theorem endWait_nw (τ : RState C) (alive : Nat → Bool) (x : InstId)
    {p : RState C × List (Out C)} (he : endWait τ alive x = some p) : NW p.2 := by
  unfold endWait at he
  dsimp only at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (injection he with he; subst he
       first | exact recoveryCommit_nw τ alive x _ _ _ | exact recoveryAccept_nw τ alive x _ _ _ _)

theorem checkWaitingPass_nw (τ : RState C) (alive : Nat → Bool) :
    NW (checkWaitingPass τ alive).2.1 := by
  unfold checkWaitingPass
  dsimp only
  exact foldl_inv
    (fun acc : RState C × List (Out C) × List InstId × Bool => NW acc.2.1)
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
    τ.waitingRecoveries (τ, [], [], false) NW.nil (by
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
            · exact hacc.append (endWait_nw σ2 alive iid he))

theorem checkWaitingN_nw (alive : Nat → Bool) (k : Nat) (τ : RState C) :
    NW (checkWaitingN alive k τ).2 := by
  induction k generalizing τ with
  | zero => exact NW.nil
  | succ k ih =>
    unfold checkWaitingN
    dsimp only
    split
    · exact (checkWaitingPass_nw τ alive).append (ih _)
    · exact checkWaitingPass_nw τ alive

theorem checkWaiting_nw (τ : RState C) (alive : Nat → Bool) : NW (checkWaiting τ alive).2 :=
  checkWaitingN_nw alive _ τ

theorem hPrepare_nw (τ : RState C) (m : Prepare) : NW (hPrepare τ m).2 := by
  unfold hPrepare
  dsimp only
  split
  · exact NW.nil
  · intro o ho; simp only [List.mem_singleton] at ho; subst ho; rfl

theorem hWaiting_nw (τ : RState C) (alive : Nat → Bool) (m : Waiting) :
    NW (hWaiting τ alive m).2 := by
  unfold hWaiting
  dsimp only
  split
  · exact NW.nil
  · exact checkWaiting_nw _ alive

theorem hCommit_nw (τ : RState C) (alive : Nat → Bool) (m : Accept C) :
    NW (hCommit τ alive m).2 := by
  unfold hCommit
  dsimp only
  split
  · exact NW.nil
  · split
    · exact NW.nil
    · refine NW.append (NW.append (fun o ho => ?_) (committedHere_nw _ _)) (checkWaiting_nw _ _)
      simp only [List.mem_singleton] at ho; subst ho; rfl

theorem hAcceptReply_nw (τ : RState C) (alive : Nat → Bool) (m : AcceptReply) :
    NW (hAcceptReply τ alive m).2 := by
  unfold hAcceptReply
  split
  · exact NW.nil
  · split
    · exact NW.nil
    · dsimp only
      split
      · exact NW.nil
      split
      · exact NW.nil
      split
      · exact NW.nil
      split
      · refine NW.append (NW.append (NW.append (fun o ho => ?_) (committedHere_nw _ _))
          (nw_sendAll _ _ (by rfl))) (checkWaiting_nw _ _)
        simp only [List.mem_singleton] at ho; subst ho; rfl
      · exact NW.nil

theorem hPreAcceptReply_nw (τ : RState C) (alive : Nat → Bool) (m : PreAcceptReply) :
    NW (hPreAcceptReply τ alive m).2 := by
  unfold hPreAcceptReply
  split
  · exact NW.nil
  · split
    · exact NW.nil
    · dsimp only
      split
      · exact NW.nil
      split
      · exact NW.nil
      split
      · exact NW.nil
      split
      · exact NW.nil
      split
      · exact NW.nil
      split
      · refine NW.append (NW.append (NW.append (fun o ho => ?_) (committedHere_nw _ _))
          (checkWaiting_nw _ _)) (nw_sendAll _ _ (by rfl))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl <;> rfl
      split
      · refine NW.append (fun o ho => ?_) (nw_sendAll _ _ (by rfl))
        simp only [List.mem_singleton] at ho; subst ho; rfl
      · exact NW.nil

theorem hRecover_nw (τ : RState C) (alive : Nat → Bool) (x : InstId) :
    NW (hRecover τ alive x).2 := by
  unfold hRecover
  have key : ∀ (τ0 : RState C) (r0 : InstRec C) (stop : Bool),
      NW (if stop = true then (τ0, ([] : List (Out C))) else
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
    · exact NW.nil
    · split
      · exact NW.nil
      · refine NW.append (fun o ho => ?_) (by unfold bcastPrepare; exact nw_sendAll _ _ (by rfl))
        simp only [List.mem_singleton] at ho; subst ho; rfl
  rcases τ.inst x with _ | r0
  · exact key _ _ _
  · exact key _ _ _

theorem validateHere_nw (τ : RState C) (x : InstId) (b : Int) (cmds : List C) (seq : Int)
    (deps : List Int) : NW (validateHere τ x b cmds seq deps).2.2 := by
  unfold validateHere
  dsimp only
  intro o ho
  simp only [List.mem_singleton] at ho; subst ho; rfl

theorem hValidate_nw (τ : RState C) (m : Accept C) : NW (hValidate τ m).2 := by
  unfold hValidate
  dsimp only
  split
  · exact NW.nil
  · refine NW.append (validateHere_nw _ _ _ _ _ _) (fun o ho => ?_)
    simp only [List.mem_singleton] at ho; subst ho; rfl

theorem hPreAccept_nw (τ : RState C) (m : PreAccept C) : NW (hPreAccept τ m).2 := by
  unfold hPreAccept
  dsimp only
  split
  · exact NW.nil
  · intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> rfl

theorem hPropose_nw (τ : RState C) (alive : Nat → Bool) (props : List (Proposal C)) :
    NW (hPropose τ alive props).2 := by
  unfold hPropose
  split
  · exact NW.nil
  · unfold startPhase1
    dsimp only
    intro o ho
    simp only [List.cons_append, List.nil_append, List.mem_cons] at ho
    rcases ho with rfl | ho
    · rfl
    · exact nw_sendAll _ _ (by rfl) o ho

theorem hAccept_nw (τ : RState C) (m : Accept C) : NW (hAccept τ m).2 := by
  unfold hAccept
  dsimp only
  split
  · exact NW.nil
  · split
    · intro o ho; simp only [List.nil_append, List.mem_singleton] at ho; subst ho; rfl
    · intro o ho
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at ho
      rcases ho with rfl | rfl <;> rfl

/-- Every Waiting sent among the outputs has its `waitingSent` event among them. -/
def WOut (os : List (Out C)) : Prop :=
  ∀ to w, Out.send to (.waiting w) ∈ os → Out.ev (.waitingSent w.x w.k) ∈ os

theorem WOut.of_nw {os : List (Out C)} (h : NW os) : WOut os :=
  fun to w ho => absurd (h _ ho) (by simp [Out.isWait, Msg.isWait])

theorem WOut.append {o1 o2 : List (Out C)} (h1 : WOut o1) (h2 : WOut o2) : WOut (o1 ++ o2) := by
  intro to w ho
  rcases List.mem_append.mp ho with ho | ho
  · exact List.mem_append_left _ (h1 to w ho)
  · exact List.mem_append_right _ (h2 to w ho)

theorem hValidateOK_wo (τ : RState C) (alive : Nat → Bool) (m : ValidateOK) :
    WOut (hValidateOK τ alive m).2 := by
  unfold hValidateOK
  dsimp only
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact WOut.of_nw NW.nil
  · dsimp only
    split
    · exact WOut.of_nw NW.nil
    split
    · exact WOut.of_nw NW.nil
    split
    · exact WOut.of_nw NW.nil
    split
    · exact WOut.of_nw (recoveryAccept_nw _ alive m.x _ _ _ _)
    split
    · exact WOut.of_nw (recoveryAccept_nw _ alive m.x _ _ _ _)
    intro to w ho
    rcases List.mem_append.mp ho with ho | ho
    · rcases List.mem_append.mp ho with ho | ho
      · simp only [List.mem_singleton, reduceCtorEq] at ho
      · simp only [List.mem_map] at ho
        obtain ⟨q, _, he⟩ := ho
        simp only [Out.send.injEq, Msg.waiting.injEq] at he
        obtain ⟨-, rfl⟩ := he
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _))
    · exact absurd (checkWaiting_nw _ alive _ ho) (by simp [Out.isWait, Msg.isWait])

theorem recoverFromQuorum_wo (τ : RState C) (alive : Nat → Bool) (x : InstId) :
    WOut (recoverFromQuorum τ alive x).2 := by
  unfold recoverFromQuorum
  rcases hl : (τ.inst x).bind (·.lb) with _ | lb0
  · exact WOut.of_nw NW.nil
  dsimp only
  split
  · exact WOut.of_nw (recoveryCommit_nw τ alive x _ _ _)
  split
  · exact WOut.of_nw (recoveryAccept_nw τ alive x _ _ _ _)
  split
  · exact WOut.of_nw (recoveryAccept_nw τ alive x _ _ _ _)
  split
  · exact WOut.of_nw (recoveryAccept_nw τ alive x _ _ _ _)
  split
  · exact WOut.of_nw (recoveryAccept_nw τ alive x _ _ _ _)
  refine WOut.append (WOut.of_nw (NW.append (validateHere_nw _ _ _ _ _ _) (fun o ho => ?_)))
    (hValidateOK_wo _ alive _)
  simp only [List.mem_map] at ho
  obtain ⟨e, _, rfl⟩ := ho; rfl

theorem hPrepareReply_wo (τ : RState C) (alive : Nat → Bool) (m : PrepareReply C) :
    WOut (hPrepareReply τ alive m).2 := by
  unfold hPrepareReply
  dsimp only
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact WOut.of_nw NW.nil
  · dsimp only
    split
    · exact WOut.of_nw NW.nil
    split
    · exact WOut.of_nw NW.nil
    split
    · exact WOut.of_nw (checkWaiting_nw _ alive)
    split
    · exact WOut.of_nw NW.nil
    exact WOut.append (recoverFromQuorum_wo _ alive m.x) (WOut.of_nw (checkWaiting_nw _ alive))

/-! ## The state: `waitingK` backed by a `waitingSent` -/

/-- Every instance of `σ` with `waitingK > 0` has a `W x k` with `k ≥ waitingK`. -/
def WSt (W : InstId → Int → Prop) (σ : RState C) : Prop :=
  ∀ x r, σ.inst x = some r → 0 < r.waitingK → ∃ k, W x k ∧ r.waitingK ≤ k

namespace WSt

variable {W : InstId → Int → Prop} {τ : RState C}

theorem mono {W' : InstId → Int → Prop} (h : WSt W τ) (hw : ∀ x k, W x k → W' x k) : WSt W' τ :=
  fun x r hr hp => by obtain ⟨k, hk, hle⟩ := h x r hr hp; exact ⟨k, hw x k hk, hle⟩

theorem of_inst (h : WSt W τ) {τ' : RState C} (he : τ'.inst = τ.inst) : WSt W τ' := by
  intro x r hr; rw [he] at hr; exact h x r hr

theorem setInst_le (h : WSt W τ) {x : InstId} {r : InstRec C} (hr : τ.inst x = some r)
    {r' : InstRec C} (hk : r'.waitingK ≤ r.waitingK) : WSt W (τ.setInst x r') := by
  intro y q hq hpos
  by_cases hy : y = x
  · subst hy
    simp only [setInst_inst, upd_same, Option.some.injEq] at hq; subst hq
    obtain ⟨k, hk1, hk2⟩ := h y r hr (by omega)
    exact ⟨k, hk1, by omega⟩
  · simp only [setInst_inst, upd_other _ _ _ _ hy] at hq; exact h y q hq hpos

theorem setInst_zero (h : WSt W τ) (x : InstId) {r' : InstRec C} (hk : r'.waitingK ≤ 0) :
    WSt W (τ.setInst x r') := by
  intro y q hq hpos
  by_cases hy : y = x
  · subst hy
    simp only [setInst_inst, upd_same, Option.some.injEq] at hq; subst hq; omega
  · simp only [setInst_inst, upd_other _ _ _ _ hy] at hq; exact h y q hq hpos

theorem setInst_W (h : WSt W τ) {x : InstId} {r' : InstRec C} {k : Int} (hk : r'.waitingK ≤ k)
    (hW : W x k) : WSt W (τ.setInst x r') := by
  intro y q hq hpos
  by_cases hy : y = x
  · subst hy
    simp only [setInst_inst, upd_same, Option.some.injEq] at hq; subst hq; exact ⟨k, hW, hk⟩
  · simp only [setInst_inst, upd_other _ _ _ _ hy] at hq; exact h y q hq hpos

theorem bumpRecv (h : WSt W τ) (b : Int) : WSt W (τ.bumpRecv b) := h.of_inst (by simp)
theorem bumpCrt (h : WSt W τ) (q : Nat) (n : Int) : WSt W (τ.bumpCrt q n) := h.of_inst (by simp)
theorem updateConflicts (h : WSt W τ) (cmds : List C) (x : InstId) (seq : Int) :
    WSt W (model.updateConflicts τ cmds x seq) := h.of_inst rfl
theorem waitingRecoveries (h : WSt W τ) (l : List InstId) :
    WSt W { τ with waitingRecoveries := l } := h.of_inst rfl
theorem crtSet (h : WSt W τ) (c : Nat → Int) : WSt W { τ with crtInstance := c } := h.of_inst rfl

theorem getOrDefault (h : WSt W τ) (x : InstId) : WSt W (model.getOrDefault τ x).1 := by
  unfold model.getOrDefault
  split
  · exact h
  · exact h.setInst_zero _ (by simp [newInstanceDefault])

theorem modLb (h : WSt W τ) (x : InstId) (f : LbRec C → LbRec C) : WSt W (model.modLb τ x f) := by
  unfold model.modLb
  split
  · rename_i r hr
    split
    · exact h.setInst_le hr (by exact Int.le_refl _)
    · exact h
  · exact h

theorem committedHere (h : WSt W τ) (x : InstId) : WSt W (model.committedHere τ x).1 := by
  unfold model.committedHere
  split
  · rename_i r hr
    repeat' split
    all_goals first | exact h | exact h.setInst_le hr (by exact Int.le_refl _)
  · exact h

theorem recoveryAccept (h : WSt W τ) (alive : Nat → Bool) (x : InstId) (cmds : List C)
    (seq : Int) (deps : List Int) (fv : Bool) :
    WSt W (model.recoveryAccept τ alive x cmds seq deps fv).1 := by
  unfold model.recoveryAccept
  split
  · rename_i r hr
    split
    · dsimp only
      exact ((h.setInst_le hr (by exact Int.le_refl _)).bumpCrt _ _).updateConflicts _ _ _
    · exact h
  · exact h

theorem recoveryAcceptNop (h : WSt W τ) (alive : Nat → Bool) (x : InstId) :
    WSt W (model.recoveryAcceptNop τ alive x).1 := h.recoveryAccept _ _ _ _ _ _

theorem recoveryCommit (h : WSt W τ) (alive : Nat → Bool) (x : InstId) (cmds : List C)
    (seq : Int) (deps : List Int) :
    WSt W (model.recoveryCommit τ alive x cmds seq deps).1 := by
  unfold model.recoveryCommit
  split
  · rename_i r hr
    split
    · dsimp only
      exact (((h.setInst_le hr (by exact Int.le_refl _)).bumpCrt _ _).updateConflicts _ _ _).committedHere x
    · exact h
  · exact h

theorem recoveryLB (h : WSt W τ) (x : InstId) (b : Int) : WSt W (model.recoveryLB τ x b).1 := by
  unfold model.recoveryLB
  split
  · rename_i r hr
    repeat' split
    all_goals first | exact h | exact h.setInst_le hr (by exact Int.le_refl _)
  · exact h

theorem recoveryLB_of (h : WSt W τ) {x : InstId} {b : Int} {τ' : RState C}
    {o : Option (LbRec C)} (he : model.recoveryLB τ x b = (τ', o)) : WSt W τ' := by
  have := h.recoveryLB x b; rw [he] at this; exact this

theorem endWait (h : WSt W τ) (alive : Nat → Bool) (x : InstId) {τ' : RState C}
    {o : List (Out C)} (he : model.endWait τ alive x = some (τ', o)) : WSt W τ' := by
  unfold model.endWait at he
  dsimp only at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (injection he with he; have e := congrArg Prod.fst he; simp only at e; subst e
       first | exact h.recoveryCommit _ _ _ _ _ | exact h.recoveryAccept _ _ _ _ _ _ |
         exact h.recoveryAccept alive x noop 0 nilDeps false)

theorem checkWaitingPass (h : WSt W τ) (alive : Nat → Bool) :
    WSt W (model.checkWaitingPass τ alive).1 := by
  unfold model.checkWaitingPass
  dsimp only
  apply WSt.waitingRecoveries
  apply foldl_inv (fun acc : RState C × List (Out C) × List InstId × Bool => WSt W acc.1) _ _ _ h
  intro acc iid _ hacc
  rcases acc with ⟨τ₁, outs, still, pr⟩
  dsimp only at hacc ⊢
  split
  · exact hacc
  · split
    · exact hacc
    · rcases hr : model.recoveryLB τ₁ iid _ with ⟨τ₂, _ | lb⟩
      · exact hacc.recoveryLB_of hr
      · dsimp only
        rcases he : model.endWait τ₂ alive iid with _ | ⟨τ₃, o⟩
        · exact hacc.recoveryLB_of hr
        · exact ((hacc.recoveryLB_of hr).endWait alive iid he).modLb _ _

theorem checkWaitingN (alive : Nat → Bool) (k : Nat) (h : WSt W τ) :
    WSt W (model.checkWaitingN alive k τ).1 := by
  induction k generalizing τ with
  | zero => exact h
  | succ k ih =>
    unfold model.checkWaitingN
    dsimp only
    split
    · exact ih (h.checkWaitingPass alive)
    · exact h.checkWaitingPass alive

theorem checkWaiting (h : WSt W τ) (alive : Nat → Bool) : WSt W (model.checkWaiting τ alive).1 :=
  checkWaitingN alive _ h

theorem startPhase1 (h : WSt W τ) (alive : Nat → Bool) (cmds : List C) (x : InstId)
    (props : List (Proposal C)) : WSt W (model.startPhase1 τ alive cmds x props).1 := by
  unfold model.startPhase1
  dsimp only
  exact (h.setInst_zero _ (by exact Int.le_refl _)).updateConflicts _ _ _

theorem validateHere (h : WSt W τ) (x : InstId) (b : Int) (cmds : List C) (seq : Int)
    (deps : List Int) : WSt W (model.validateHere τ x b cmds seq deps).1 := by
  unfold model.validateHere
  dsimp only
  exact (((h.getOrDefault x).setInst_le (Mono.getOrDefault_snd_eq _ _) (by exact Int.le_refl _)).bumpCrt
    _ _).updateConflicts _ _ _

theorem hPropose (h : WSt W τ) (alive : Nat → Bool) (props : List (Proposal C)) :
    WSt W (model.hPropose τ alive props).1 := by
  unfold model.hPropose
  split
  · exact h
  · exact (h.crtSet _).startPhase1 _ _ _ _

theorem hPreAccept (h : WSt W τ) (m : PreAccept C) : WSt W (model.hPreAccept τ m).1 := by
  unfold model.hPreAccept
  dsimp only
  have h0 := ((h.bumpRecv m.ballot).bumpCrt m.x.q m.x.i).getOrDefault m.x
  split
  · exact h0
  · exact (h0.setInst_le (Mono.getOrDefault_snd_eq _ _) (by exact Int.le_refl _)).updateConflicts _ _ _

theorem hPrepare (h : WSt W τ) (m : Prepare) : WSt W (model.hPrepare τ m).1 := by
  unfold model.hPrepare
  dsimp only
  have h0 := (h.bumpRecv m.ballot).getOrDefault m.x
  split
  · exact h0
  · exact h0.setInst_le (Mono.getOrDefault_snd_eq _ _) (by exact Int.le_refl _)

theorem hValidate (h : WSt W τ) (m : Accept C) : WSt W (model.hValidate τ m).1 := by
  unfold model.hValidate
  dsimp only
  have h0 := (h.bumpRecv m.ballot).getOrDefault m.x
  split
  · exact h0
  · exact h0.validateHere m.x m.ballot m.command m.seq m.deps

theorem hAccept (h : WSt W τ) (m : Accept C) : WSt W (model.hAccept τ m).1 := by
  unfold model.hAccept
  dsimp only
  have h0 := ((h.bumpRecv m.ballot).bumpCrt m.x.q m.x.i).getOrDefault m.x
  split
  · exact h0
  · split
    · exact h0
    · exact (h0.setInst_le (Mono.getOrDefault_snd_eq _ _) (by exact Int.le_refl _)).updateConflicts _ _ _

theorem hCommit (h : WSt W τ) (alive : Nat → Bool) (m : Accept C) :
    WSt W (model.hCommit τ alive m).1 := by
  unfold model.hCommit
  dsimp only
  have h0 := ((h.bumpCrt m.x.q m.x.i).bumpRecv m.ballot).getOrDefault m.x
  split
  · exact h0
  · split
    · exact h0
    · exact ((((h0.setInst_le (Mono.getOrDefault_snd_eq _ _) (by exact Int.le_refl _)).updateConflicts
        _ _ _).committedHere _).checkWaiting _)

theorem hAcceptReply (h : WSt W τ) (alive : Nat → Bool) (m : AcceptReply) :
    WSt W (model.hAcceptReply τ alive m).1 := by
  unfold model.hAcceptReply
  split
  · exact h
  · rename_i r hr
    split
    · exact h
    · have h0 := h.bumpRecv m.ballot
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      dsimp only
      split
      · exact h0
      split
      · exact h0
      split
      · exact h0
      split
      · exact ((h0.setInst_le hr' (by exact Int.le_refl _)).committedHere _).checkWaiting _
      · exact h0.setInst_le hr' (by exact Int.le_refl _)

theorem hPreAcceptReply (h : WSt W τ) (alive : Nat → Bool) (m : PreAcceptReply) :
    WSt W (model.hPreAcceptReply τ alive m).1 := by
  unfold model.hPreAcceptReply
  split
  · exact h
  · rename_i r hr
    split
    · exact h
    · have h0 := h.bumpRecv m.ballot
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      dsimp only
      split
      · exact h0
      split
      · exact h0
      split
      · exact h0
      split
      · exact h0
      split
      · exact h0
      split
      · exact ((h0.setInst_le hr' (by exact Int.le_refl _)).committedHere _).checkWaiting _
      split
      · exact h0.setInst_le hr' (by exact Int.le_refl _)
      · exact h0.setInst_le hr' (by exact Int.le_refl _)

theorem hRecover (h : WSt W τ) (alive : Nat → Bool) (x : InstId) :
    WSt W (model.hRecover τ alive x).1 := by
  unfold model.hRecover
  have key : ∀ (τ0 : RState C) (r0 : InstRec C) (stop : Bool), WSt W τ0 → τ0.inst x = some r0 →
      WSt W (if stop = true then (τ0, ([] : List (Out C))) else
        match nextBallot τ0 r0.bal 0 with
        | none => (τ0, [])
        | some b =>
          (τ0.setInst x { r0 with bal := b, lb := some { (lbDefault : LbRec C) with
              clientProposals := r0.lb.bind (·.clientProposals), lastTriedBallot := b,
              prepareReplies := [recoverOK τ0 { r0 with bal := b } x], preparing := true } },
            [Out.ev (.selfReply (recoverOK τ0 { r0 with bal := b } x))] ++
              bcastPrepare τ0 alive x b)).1 := by
    intro τ0 r0 stop h0 hr0
    split
    · exact h0
    · split
      · exact h0
      · exact h0.setInst_le hr0 (by exact Int.le_refl _)
  rcases hh : τ.inst x with _ | r0
  · exact key _ _ _ (h.setInst_zero _ (by simp [newInstanceDefault])) (by simp)
  · exact key _ _ _ h hh

theorem hWaiting (h : WSt W τ) (alive : Nat → Bool) (m : Waiting) (hW : W m.x m.k) :
    WSt W (model.hWaiting τ alive m).1 := by
  unfold model.hWaiting
  dsimp only
  split
  · exact h
  · apply WSt.checkWaiting
    split
    · exact (h.getOrDefault _).setInst_W (by exact Int.le_refl _) hW
    · exact h.getOrDefault _

end WSt

/-- A block's result `p` from `τ`: given its own `waitingSent` events in `W`, it keeps `WSt W`. -/
def WB (τ : RState C) (p : RState C × List (Out C)) : Prop :=
  ∀ W : InstId → Int → Prop, (∀ x k, Out.ev (.waitingSent x k) ∈ p.2 → W x k) →
    WSt W τ → WSt W p.1

theorem WB.of_st {τ : RState C} {p : RState C × List (Out C)}
    (hf : ∀ W : InstId → Int → Prop, WSt W τ → WSt W p.1) : WB τ p :=
  fun W _ h => hf W h

theorem hValidateOK_wb (τ : RState C) (alive : Nat → Bool) (m : ValidateOK) :
    WB τ (hValidateOK τ alive m) := by
  unfold hValidateOK
  dsimp only
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact WB.of_st (fun W h => (h.bumpRecv _).recoveryLB_of hr)
  · have key : ∀ W : InstId → Int → Prop, WSt W τ → WSt W τ2 :=
      fun W h => (h.bumpRecv _).recoveryLB_of hr
    dsimp only
    split
    · exact WB.of_st (fun W h => key W h)
    split
    · exact WB.of_st (fun W h => key W h)
    split
    · exact WB.of_st (fun W h => (key W h).modLb _ _)
    split
    · exact WB.of_st (fun W h => (((key W h).modLb _ _).modLb _ _).recoveryAccept _ _ _ _ _ _)
    split
    · exact WB.of_st (fun W h => (((key W h).modLb _ _).modLb _ _).recoveryAccept _ _ _ _ _ _)
    intro W hW h
    have h4 : ∀ f1 f2 f3, WSt W (modLb (modLb (modLb τ2 m.x f1) m.x f2) m.x f3) :=
      fun f1 f2 f3 => (((key W h).modLb _ _).modLb _ _).modLb _ _
    dsimp only
    apply WSt.checkWaiting
    apply WSt.waitingRecoveries
    split
    · split
      · refine (h4 _ _ _).setInst_W (by exact Int.le_refl _) (hW _ _ ?_)
        simp
      · exact h4 _ _ _
    · exact h4 _ _ _

theorem recoverFromQuorum_wb (τ : RState C) (alive : Nat → Bool) (x : InstId) :
    WB τ (recoverFromQuorum τ alive x) := by
  unfold recoverFromQuorum
  rcases hl : (τ.inst x).bind (·.lb) with _ | lb0
  · exact WB.of_st (fun W h => h)
  dsimp only
  split
  · exact WB.of_st (fun W h => h.recoveryCommit _ _ _ _ _)
  split
  · exact WB.of_st (fun W h => h.recoveryAccept _ _ _ _ _ _)
  split
  · exact WB.of_st (fun W h => h.recoveryAccept _ _ _ _ _ _)
  split
  · exact WB.of_st (fun W h => h.recoveryAccept _ _ _ _ _ _)
  split
  · exact WB.of_st (fun W h => h.recoveryAccept _ _ _ _ _ _)
  intro W hW h
  exact hValidateOK_wb _ alive _ W (fun y k hm => hW y k (List.mem_append_right _ hm))
    ((h.modLb _ _).validateHere _ _ _ _ _)

theorem hPrepareReply_wb (τ : RState C) (alive : Nat → Bool) (m : PrepareReply C) :
    WB τ (hPrepareReply τ alive m) := by
  unfold hPrepareReply
  dsimp only
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact WB.of_st (fun W h => (h.bumpRecv _).recoveryLB_of hr)
  · have key : ∀ W : InstId → Int → Prop, WSt W τ → WSt W τ2 :=
      fun W h => (h.bumpRecv _).recoveryLB_of hr
    dsimp only
    split
    · exact WB.of_st (fun W h => key W h)
    split
    · exact WB.of_st (fun W h => key W h)
    split
    · exact WB.of_st (fun W h => ((key W h).modLb _ _).checkWaiting _)
    split
    · exact WB.of_st (fun W h => (key W h).modLb _ _)
    intro W hW h
    apply WSt.checkWaiting
    exact recoverFromQuorum_wb _ alive m.x W (fun y k hm => hW y k (List.mem_append_left _ hm))
      (((key W h).modLb _ _).modLb _ _)

/-! ## The invariant -/

/-- Some replica logged `waitingSent x k`. -/
def WE (S : Sys C) (x : InstId) (k : Int) : Prop := ∃ q, evAt S q (.waitingSent x k)

/-- `WB` with the system's `waitingSent` events also in `W` (for `hWaiting`, whose `k` comes from a
delivered message). -/
def WBS (S : Sys C) (τ : RState C) (p : RState C × List (Out C)) : Prop :=
  ∀ W : InstId → Int → Prop, (∀ x k, Out.ev (.waitingSent x k) ∈ p.2 → W x k) →
    (∀ x k, WE S x k → W x k) → WSt W τ → WSt W p.1

theorem WB.toS {S : Sys C} {τ : RState C} {p : RState C × List (Out C)} (h : WB τ p) :
    WBS S τ p := fun W hW _ hs => h W hW hs

structure WInv (S : Sys C) : Prop where
  st : ∀ p, WSt (WE S) (S.rs p)
  msg : ∀ fr to w, (fr, to, Msg.waiting w) ∈ S.sent → evAt S fr (.waitingSent w.x w.k)

theorem WInv.apply {S T : Sys C} (hI : WInv S) (hTs : T.sent = S.sent) (hTe : T.evs = S.evs)
    (hTr : T.rs = S.rs) (i : Nat) (σ : RState C) (os : List (Out C)) (hb : WBS S (S.rs i) (σ, os))
    (ho : WOut os) : WInv (T.apply i σ os) := by
  have lift : ∀ p e, evAt S p e → evAt (T.apply i σ os) p e := fun p e h =>
    mem_apply_evs.mpr (Or.inl (by rw [hTe]; exact h))
  have hWE : ∀ x k, WE S x k → WE (T.apply i σ os) x k := fun x k ⟨q, hq⟩ => ⟨q, lift _ _ hq⟩
  refine ⟨fun p => ?_, fun fr to w h => ?_⟩
  · rw [apply_rs_eq]
    split
    · rename_i hp; subst hp
      exact hb _ (fun x k hm => ⟨_, mem_apply_evs.mpr (Or.inr ⟨rfl, hm⟩)⟩) hWE ((hI.st p).mono hWE)
    · rw [hTr]; exact (hI.st p).mono hWE
  · rcases mem_apply_sent.mp h with h0 | ⟨rfl, hm⟩
    · rw [hTs] at h0; exact lift _ _ (hI.msg fr to w h0)
    · exact mem_apply_evs.mpr (Or.inr ⟨rfl, ho to w hm⟩)

theorem wInv_step {S S' : Sys C} (hR : Reachable S) (hI : WInv S) (hs : Step S S') : WInv S' := by
  cases hs with
  | propose i alive props _ _ _ =>
    exact hI.apply rfl rfl rfl i _ _ (WB.of_st (fun W h => h.hPropose alive props)).toS
      (WOut.of_nw (hPropose_nw _ alive props))
  | deliver fr to alive m rest _ hnet =>
    refine hI.apply (T := ({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C))
      rfl rfl rfl to _ _ ?_ ?_
    · show WBS S (S.rs to) (hMsg (S.rs to) alive m)
      cases m with
      | prepare pm => exact (WB.of_st (fun W h => h.hPrepare pm)).toS
      | prepareReply pm => exact (hPrepareReply_wb _ alive pm).toS
      | preAccept pm => exact (WB.of_st (fun W h => h.hPreAccept pm)).toS
      | preAcceptReply pm => exact (WB.of_st (fun W h => h.hPreAcceptReply alive pm)).toS
      | accept am => exact (WB.of_st (fun W h => h.hAccept am)).toS
      | acceptReply am => exact (WB.of_st (fun W h => h.hAcceptReply alive am)).toS
      | commit am => exact (WB.of_st (fun W h => h.hCommit alive am)).toS
      | validate am => exact (WB.of_st (fun W h => h.hValidate am)).toS
      | validateOK vm => exact (hValidateOK_wb _ alive vm).toS
      | waiting w =>
        have hsent : (fr, to, Msg.waiting w) ∈ S.sent :=
          (ballotInv_reachable S hR).net fr to _ (by rw [hnet]; exact List.mem_cons_self ..)
        have hev := hI.msg fr to w hsent
        intro W _ hSW h
        exact h.hWaiting alive w (hSW _ _ ⟨fr, hev⟩)
    · show WOut (hMsg (S.rs to) alive m).2
      cases m with
      | prepare pm => exact WOut.of_nw (hPrepare_nw _ pm)
      | prepareReply pm => exact hPrepareReply_wo _ alive pm
      | preAccept pm => exact WOut.of_nw (hPreAccept_nw _ pm)
      | preAcceptReply pm => exact WOut.of_nw (hPreAcceptReply_nw _ alive pm)
      | accept am => exact WOut.of_nw (hAccept_nw _ am)
      | acceptReply am => exact WOut.of_nw (hAcceptReply_nw _ alive am)
      | commit am => exact WOut.of_nw (hCommit_nw _ alive am)
      | validate am => exact WOut.of_nw (hValidate_nw _ am)
      | validateOK vm => exact hValidateOK_wo _ alive vm
      | waiting w => exact WOut.of_nw (hWaiting_nw _ alive w)
  | lose fr to m rest _ => exact ⟨hI.st, hI.msg⟩
  | recover i alive x _ _ _ =>
    exact hI.apply rfl rfl rfl i _ _ (WB.of_st (fun W h => h.hRecover alive x)).toS
      (WOut.of_nw (hRecover_nw _ alive x))
  | beLeader i _ =>
    refine ⟨fun p => ?_, hI.msg⟩
    by_cases h : p = i
    · subst h; simp only [upd_same]; exact (hI.st p).of_inst rfl
    · simp only [upd_other _ _ _ _ h]; exact hI.st p

theorem wInv_init (t : Bool) : WInv (Sys.init (C := C) t) :=
  ⟨fun p x r h => by simp [Sys.init, RState.init] at h, fun fr to w h => by simp [Sys.init] at h⟩

theorem wInv_reachable : ∀ S : Sys C, Reachable S → WInv S :=
  reachable_induction _ wInv_init (fun _ _ hR hI hs => wInv_step hR hI hs)

/-- **A-waitK** (plan §11.2): an instance with `waitingK > 0` has a `waitingSent x k` event, of some
replica, with `k ≥ waitingK`. -/
theorem waitK_reachable (S : Sys C) (hR : Reachable S) :
    ∀ p x r, (S.rs p).inst x = some r → 0 < r.waitingK →
      ∃ q k, evAt S q (.waitingSent x k) ∧ r.waitingK ≤ k := by
  intro p x r hr hp
  obtain ⟨k, ⟨q, hq⟩, hle⟩ := (wInv_reachable S hR).st p x r hr hp
  exact ⟨q, k, hq, hle⟩

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

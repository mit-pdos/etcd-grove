/-
The replica-local monotone facts (notes/epaxos-optimized-quorum-plan.md §11.2, "Identity and
names", "Monotone state"): every handler keeps the replica's identity, peer order, flags, and only
raises `crtInstance`, `maxRecvBallot` and the conflicts map, and never deletes an instance (`Mono`).
These need no invariant; the per-instance facts (status and promise only rise) do, and are in the
invariant proper.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Basic

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

/-- `σ'` is a later state of the replica `σ`: same identity, configuration and leader flag;
`crtInstance`, `maxRecvBallot` and the conflicts map only rise; no instance is deleted. -/
structure Mono (σ σ' : RState C) : Prop where
  id : σ'.id = σ.id
  peerOrder : σ'.peerOrder = σ.peerOrder
  thrifty : σ'.thrifty = σ.thrifty
  isLeader : σ'.isLeader = σ.isLeader
  crt : ∀ q, σ.crtInstance q ≤ σ'.crtInstance q
  regs : σ.regs <+: σ'.regs
  recv : σ.maxRecvBallot ≤ σ'.maxRecvBallot
  inst : ∀ x, (σ.inst x).isSome → (σ'.inst x).isSome

/-- A property kept by every step of a fold holds of its result. -/
theorem foldl_inv {α β : Type} (P : β → Prop) (f : β → α → β) (l : List α) (b : β) (hb : P b)
    (hf : ∀ b a, a ∈ l → P b → P (f b a)) : P (l.foldl f b) := by
  induction l generalizing b with
  | nil => exact hb
  | cons a l ih =>
    exact ih (f b a) (hf b a (List.mem_cons_self ..) hb) (fun b' a' ha' => hf b' a' (List.mem_cons_of_mem _ ha'))

namespace Mono

variable {σ τ υ : RState C}

theorem refl (σ : RState C) : Mono σ σ :=
  ⟨rfl, rfl, rfl, rfl, fun _ => Int.le_refl _, List.prefix_refl _, Int.le_refl _, fun _ h => h⟩

theorem trans (h : Mono σ τ) (h' : Mono τ υ) : Mono σ υ :=
  ⟨h'.id.trans h.id, h'.peerOrder.trans h.peerOrder, h'.thrifty.trans h.thrifty,
   h'.isLeader.trans h.isLeader, fun q => Int.le_trans (h.crt q) (h'.crt q), h.regs.trans h'.regs,
   Int.le_trans h.recv h'.recv, fun x hx => h'.inst x (h.inst x hx)⟩

/-! ### The primitives, composed on the right -/

theorem setInst (h : Mono σ τ) (x : InstId) (r : InstRec C) : Mono σ (τ.setInst x r) := by
  refine ⟨h.id, h.peerOrder, h.thrifty, h.isLeader, h.crt, h.regs, h.recv, ?_⟩
  intro x' hx
  by_cases hx' : x' = x
  · subst hx'; simp [RState.setInst]
  · simp only [RState.setInst, upd_other _ _ _ _ hx']; exact h.inst x' hx

theorem bumpRecv (h : Mono σ τ) (b : Int) : Mono σ (τ.bumpRecv b) := by
  unfold RState.bumpRecv
  split
  · exact ⟨h.id, h.peerOrder, h.thrifty, h.isLeader, h.crt, h.regs, by
      have := h.recv; simp only; omega, h.inst⟩
  · exact h

theorem bumpCrt (h : Mono σ τ) (q : Nat) (n : Int) : Mono σ (τ.bumpCrt q n) := by
  unfold RState.bumpCrt
  split
  · refine ⟨h.id, h.peerOrder, h.thrifty, h.isLeader, ?_, h.regs, h.recv, h.inst⟩
    intro q'
    by_cases hq : q' = q
    · subst hq; simp only [upd_same]; have := h.crt q'; omega
    · simp only [upd_other _ _ _ _ hq]; exact h.crt q'
  · exact h

theorem updateConflicts (h : Mono σ τ) (cmds : List C) (x : InstId) (seq : Int) :
    Mono σ (model.updateConflicts τ cmds x seq) :=
  ⟨h.id, h.peerOrder, h.thrifty, h.isLeader, h.crt, h.regs.trans (List.prefix_append _ _),
   h.recv, h.inst⟩

theorem waitingRecoveries (h : Mono σ τ) (l : List InstId) :
    Mono σ { τ with waitingRecoveries := l } :=
  ⟨h.id, h.peerOrder, h.thrifty, h.isLeader, h.crt, h.regs, h.recv, h.inst⟩

theorem modLb (h : Mono σ τ) (x : InstId) (f : LbRec C → LbRec C) :
    Mono σ (model.modLb τ x f) := by
  unfold model.modLb
  split
  · split
    · exact h.setInst _ _
    · exact h
  · exact h

theorem getOrDefault (h : Mono σ τ) (x : InstId) : Mono σ (model.getOrDefault τ x).1 := by
  unfold model.getOrDefault
  split
  · exact h
  · exact h.setInst _ _

theorem getOrDefault_snd_eq (τ : RState C) (x : InstId) :
    (model.getOrDefault τ x).1.inst x = some (model.getOrDefault τ x).2 := by
  unfold model.getOrDefault
  split <;> simp_all [RState.setInst]


/-! ### The handlers' building blocks -/

theorem committedHere (h : Mono σ τ) (x : InstId) : Mono σ (model.committedHere τ x).1 := by
  unfold model.committedHere
  repeat' split
  all_goals first | exact h | exact h.setInst _ _

theorem recoveryAccept (h : Mono σ τ) (alive : Nat → Bool) (x : InstId) (cmds : List C)
    (seq : Int) (deps : List Int) (fv : Bool) :
    Mono σ (model.recoveryAccept τ alive x cmds seq deps fv).1 := by
  unfold model.recoveryAccept
  repeat' split
  all_goals first | exact h | exact ((h.setInst _ _).bumpCrt _ _).updateConflicts _ _ _

theorem recoveryCommit (h : Mono σ τ) (alive : Nat → Bool) (x : InstId) (cmds : List C)
    (seq : Int) (deps : List Int) :
    Mono σ (model.recoveryCommit τ alive x cmds seq deps).1 := by
  unfold model.recoveryCommit
  repeat' split
  all_goals first | exact h | skip
  dsimp only
  exact (((h.setInst _ _).bumpCrt _ _).updateConflicts _ _ _).committedHere x

theorem recoveryLB (h : Mono σ τ) (x : InstId) (b : Int) : Mono σ (model.recoveryLB τ x b).1 := by
  unfold model.recoveryLB
  repeat' split
  all_goals first | exact h | exact h.setInst _ _

theorem recoveryLB_of (h : Mono σ τ) {x : InstId} {b : Int} {τ' : RState C} {o : Option (LbRec C)}
    (he : model.recoveryLB τ x b = (τ', o)) : Mono σ τ' := by
  have := h.recoveryLB x b; rw [he] at this; exact this

theorem endWait (h : Mono σ τ) (alive : Nat → Bool) (x : InstId) {τ' : RState C}
    {o : List (Out C)} (he : model.endWait τ alive x = some (τ', o)) : Mono σ τ' := by
  unfold model.endWait at he
  dsimp only at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (injection he with he; have e := congrArg Prod.fst he; simp only at e; subst e
       first | exact h.recoveryCommit .. | exact h.recoveryAccept .. |
         exact h.recoveryAccept alive x noop 0 nilDeps false)

theorem checkWaitingPass (h : Mono σ τ) (alive : Nat → Bool) :
    Mono σ (model.checkWaitingPass τ alive).1 := by
  unfold model.checkWaitingPass
  dsimp only
  apply Mono.waitingRecoveries
  apply foldl_inv (fun acc : RState C × List (Out C) × List InstId × Bool => Mono σ acc.1) _ _ _ h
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

theorem checkWaitingN (alive : Nat → Bool) (k : Nat) (h : Mono σ τ) :
    Mono σ (model.checkWaitingN alive k τ).1 := by
  induction k generalizing τ with
  | zero => exact h
  | succ k ih =>
    unfold model.checkWaitingN
    dsimp only
    split
    · exact ih (h.checkWaitingPass alive)
    · exact h.checkWaitingPass alive

theorem checkWaiting (h : Mono σ τ) (alive : Nat → Bool) : Mono σ (model.checkWaiting τ alive).1 :=
  checkWaitingN alive _ h

theorem recoveryAcceptNop (h : Mono σ τ) (alive : Nat → Bool) (x : InstId) :
    Mono σ (model.recoveryAcceptNop τ alive x).1 := h.recoveryAccept ..

theorem crtSet (h : Mono σ τ) (q : Nat) (n : Int) (hn : τ.crtInstance q ≤ n) :
    Mono σ { τ with crtInstance := upd τ.crtInstance q n } := by
  refine ⟨h.id, h.peerOrder, h.thrifty, h.isLeader, ?_, h.regs, h.recv, h.inst⟩
  intro q'
  by_cases hq : q' = q
  · subst hq; simp only [upd_same]; have := h.crt q'; omega
  · simp only [upd_other _ _ _ _ hq]; exact h.crt q'

theorem startPhase1 (h : Mono σ τ) (alive : Nat → Bool) (cmds : List C) (x : InstId)
    (props : List (Proposal C)) : Mono σ (model.startPhase1 τ alive cmds x props).1 :=
  (h.setInst _ _).updateConflicts _ _ _

/-- Close a `Mono σ e` goal by peeling `e`'s building blocks down to `h`. -/
macro "mono_close" h:term : tactic => `(tactic| (try dsimp only) <;> with_reducible (repeat (first
  | (have _ := $h; assumption) | apply Mono.setInst | apply Mono.bumpRecv | apply Mono.bumpCrt
  | apply Mono.updateConflicts | apply Mono.modLb
  | apply Mono.getOrDefault | apply Mono.committedHere | apply Mono.recoveryAccept
  | apply Mono.recoveryAcceptNop | apply Mono.recoveryCommit | apply Mono.recoveryLB
  | apply Mono.checkWaiting | apply Mono.startPhase1)))

theorem hPropose (h : Mono σ τ) (alive : Nat → Bool) (props : List (Proposal C)) :
    Mono σ (model.hPropose τ alive props).1 := by
  unfold model.hPropose
  split
  · exact h
  · exact (h.crtSet _ _ (by omega)).startPhase1 ..

theorem hPreAccept (h : Mono σ τ) (m : PreAccept C) : Mono σ (model.hPreAccept τ m).1 := by
  unfold model.hPreAccept
  dsimp only
  split <;> mono_close h

theorem hPreAcceptReply (h : Mono σ τ) (alive : Nat → Bool) (m : PreAcceptReply) :
    Mono σ (model.hPreAcceptReply τ alive m).1 := by
  unfold model.hPreAcceptReply
  dsimp only
  repeat' split
  all_goals mono_close h

theorem hAccept (h : Mono σ τ) (m : Accept C) : Mono σ (model.hAccept τ m).1 := by
  unfold model.hAccept
  dsimp only
  repeat' split
  all_goals (try dsimp only); (try split) <;> mono_close h

theorem hAcceptReply (h : Mono σ τ) (alive : Nat → Bool) (m : AcceptReply) :
    Mono σ (model.hAcceptReply τ alive m).1 := by
  unfold model.hAcceptReply
  dsimp only
  repeat' split
  all_goals mono_close h

theorem hCommit (h : Mono σ τ) (alive : Nat → Bool) (m : Accept C) :
    Mono σ (model.hCommit τ alive m).1 := by
  unfold model.hCommit
  dsimp only
  repeat' split
  all_goals mono_close h

theorem hRecover (h : Mono σ τ) (alive : Nat → Bool) (x : InstId) :
    Mono σ (model.hRecover τ alive x).1 := by
  unfold model.hRecover
  dsimp only
  repeat' split
  all_goals (try dsimp only)
  all_goals (repeat' split)
  all_goals mono_close h

theorem hPrepare (h : Mono σ τ) (m : Prepare) : Mono σ (model.hPrepare τ m).1 := by
  unfold model.hPrepare
  dsimp only
  split <;> mono_close h

theorem validateHere (h : Mono σ τ) (x : InstId) (b : Int) (cmds : List C) (seq : Int)
    (deps : List Int) : Mono σ (model.validateHere τ x b cmds seq deps).1 := by
  unfold model.validateHere
  dsimp only
  mono_close h

theorem hValidateOK (h : Mono σ τ) (alive : Nat → Bool) (m : ValidateOK) :
    Mono σ (model.hValidateOK τ alive m).1 := by
  unfold model.hValidateOK
  dsimp only
  rcases hr : model.recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ₂, _ | lb⟩
  · exact (h.bumpRecv _).recoveryLB_of hr
  · have h2 := (h.bumpRecv _).recoveryLB_of hr
    dsimp only
    repeat' split
    all_goals (try dsimp only)
    all_goals (repeat' split)
    all_goals (mono_close h2; try (with_reducible apply Mono.waitingRecoveries); mono_close h2)

theorem recoverFromQuorum (h : Mono σ τ) (alive : Nat → Bool) (x : InstId) :
    Mono σ (model.recoverFromQuorum τ alive x).1 := by
  unfold model.recoverFromQuorum
  dsimp only
  repeat' split
  all_goals first
    | (apply Mono.hValidateOK; apply Mono.validateHere; mono_close h; done)
    | mono_close h

theorem hPrepareReply (h : Mono σ τ) (alive : Nat → Bool) (m : PrepareReply C) :
    Mono σ (model.hPrepareReply τ alive m).1 := by
  unfold model.hPrepareReply
  dsimp only
  rcases hr : model.recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ₂, _ | lb⟩
  · exact (h.bumpRecv _).recoveryLB_of hr
  · have h2 := (h.bumpRecv _).recoveryLB_of hr
    dsimp only
    repeat' split
    all_goals first
      | (apply Mono.checkWaiting; apply Mono.recoverFromQuorum; mono_close h2; done)
      | mono_close h2

theorem hValidate (h : Mono σ τ) (m : Accept C) : Mono σ (model.hValidate τ m).1 := by
  unfold model.hValidate
  dsimp only
  split
  · mono_close h
  · dsimp only; exact ((h.bumpRecv _).getOrDefault _).validateHere ..

theorem hWaiting (h : Mono σ τ) (alive : Nat → Bool) (m : Waiting) :
    Mono σ (model.hWaiting τ alive m).1 := by
  unfold model.hWaiting
  dsimp only
  repeat' split
  all_goals mono_close h

theorem hMsg (h : Mono σ τ) (alive : Nat → Bool) (m : Msg C) : Mono σ (model.hMsg τ alive m).1 := by
  cases m
  · exact h.hPrepare _
  · exact h.hPrepareReply _ _
  · exact h.hPreAccept _
  · exact h.hPreAcceptReply _ _
  · exact h.hAccept _
  · exact h.hAcceptReply _ _
  · exact h.hCommit _ _
  · exact h.hValidate _
  · exact h.hValidateOK _ _
  · exact h.hWaiting _ _

end Mono

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

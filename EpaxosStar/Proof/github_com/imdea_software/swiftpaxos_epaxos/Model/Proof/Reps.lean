/-
The provenance of `prepareReplies` (notes/epaxos-optimized-quorum-plan.md §11.5, item 2's VU
prerequisites, A-lb's recovery item): every RecoverOK a bookkeeping of `x` at replica `i` holds is
about `x` at the bookkeeping's `lastTriedBallot`, and is `i`'s own (`selfReply`, with
`acceptorId = i`) or a RecoverOK its `acceptorId` sent to `i`; the first is `i`'s own; the
acceptors are distinct; a bookkeeping at a recovery ballot holds at least one.

Only `hRecover` (a fresh bookkeeping with its own reply) and `hPrepareReply` (one RecoverOK
appended, from an acceptor not yet counted, at the bookkeeping's ballot) write `prepareReplies`;
`startPhase1` creates a bookkeeping at the initial ballot with none. Proved in the style of
`Prep.lean` (`RK`, a per-handler state relation).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Prep

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

/-- How a bookkeeping `lb` of `x` after a step relates to the one before (`lb0`, if any): new at
the initial ballot with no reply, the same ballot and replies, or (`hPrepareReply` with `m`) `m`
appended at the ballot, from a new acceptor, the ballot a recovery one. -/
def RKm (mo : Option (PrepareReply C)) (τ σ : RState C) : Prop :=
  ∀ x r lb, σ.inst x = some r → r.lb = some lb →
    (lb.prepareReplies = [] ∧ lb.lastTriedBallot = x.q) ∨
    ∃ r0 lb0, τ.inst x = some r0 ∧ r0.lb = some lb0 ∧ lb.lastTriedBallot = lb0.lastTriedBallot ∧
      (lb.prepareReplies = lb0.prepareReplies ∨ ∃ m, mo = some m ∧ m.x = x ∧
        m.ballot = lb0.lastTriedBallot ∧ isInitialBallot lb0.lastTriedBallot x = false ∧
        (∀ e ∈ lb0.prepareReplies, e.acceptorId ≠ m.acceptorId) ∧
        lb.prepareReplies = lb0.prepareReplies ++ [m])

abbrev RK (τ σ : RState C) : Prop := RKm none τ σ

namespace RKm

variable {mo : Option (PrepareReply C)} {τ σ υ : RState C}

theorem refl (σ : RState C) : RK σ σ := fun _ r lb hr hl => Or.inr ⟨r, lb, hr, hl, rfl, Or.inl rfl⟩

theorem trans (h : RKm mo τ σ) (h' : RK σ υ) : RKm mo τ υ := by
  intro x r lb hr hl
  rcases h' x r lb hr hl with h0 | ⟨r1, lb1, hr1, hl1, hb1, hp1 | ⟨m, hm, -⟩⟩
  · exact Or.inl h0
  · rcases h x r1 lb1 hr1 hl1 with ⟨h2, h3⟩ | ⟨r0, lb0, hr0, hl0, hb0, hp0⟩
    · exact Or.inl ⟨hp1.trans h2, hb1.trans h3⟩
    · refine Or.inr ⟨r0, lb0, hr0, hl0, hb1.trans hb0, ?_⟩
      rcases hp0 with hp0 | ⟨m, hm, h1, h2, h3, h4, h5⟩
      · exact Or.inl (hp1.trans hp0)
      · exact Or.inr ⟨m, hm, h1, h2, h3, h4, hp1.trans h5⟩
  · cases hm

theorem pre (h : RK τ σ) (h' : RKm mo σ υ) : RKm mo τ υ := by
  intro x r lb hr hl
  rcases h' x r lb hr hl with h0 | ⟨r1, lb1, hr1, hl1, hb1, hp1⟩
  · exact Or.inl h0
  · rcases h x r1 lb1 hr1 hl1 with ⟨h2, h3⟩ | ⟨r0, lb0, hr0, hl0, hb0, hp0 | ⟨m, hm, -⟩⟩
    · rcases hp1 with hp1 | ⟨m, -, -, h2', h3', -, -⟩
      · exact Or.inl ⟨hp1.trans h2, hb1.trans h3⟩
      · rw [h3] at h3'; simp [isInitialBallot] at h3'
    · refine Or.inr ⟨r0, lb0, hr0, hl0, hb1.trans hb0, ?_⟩
      rcases hp1 with hp1 | ⟨m, hm, h1, h2, h3, h4, h5⟩
      · exact Or.inl (hp1.trans hp0)
      · rw [hp0, hb0] at *
        exact Or.inr ⟨m, hm, h1, h2, h3, h4, h5⟩
    · cases hm

theorem of_inst (h : RKm mo τ σ) {σ' : RState C} (he : σ'.inst = σ.inst) : RKm mo τ σ' := by
  intro x r lb hr hl; rw [he] at hr; exact h x r lb hr hl

end RKm

namespace RK

variable {τ σ : RState C}

theorem bumpRecv (h : RK τ σ) (b : Int) : RK τ (σ.bumpRecv b) := h.of_inst (by simp)
theorem bumpCrt (h : RK τ σ) (q : Nat) (n : Int) : RK τ (σ.bumpCrt q n) := h.of_inst (by simp)
theorem updateConflicts (h : RK τ σ) (cmds : List C) (x : InstId) (seq : Int) :
    RK τ (model.updateConflicts σ cmds x seq) := h.of_inst rfl
theorem waitingRecoveries (h : RK τ σ) (l : List InstId) :
    RK τ { σ with waitingRecoveries := l } := h.of_inst rfl
theorem crtSet (h : RK τ σ) (f : Nat → Int) : RK τ { σ with crtInstance := f } := h.of_inst rfl

theorem setInst (h : RK τ σ) (x : InstId) (r' : InstRec C)
    (hr : ∀ lb', r'.lb = some lb' → (lb'.prepareReplies = [] ∧ lb'.lastTriedBallot = x.q) ∨
      ∃ r0 lb0, σ.inst x = some r0 ∧ r0.lb = some lb0 ∧
        lb'.lastTriedBallot = lb0.lastTriedBallot ∧ lb'.prepareReplies = lb0.prepareReplies) :
    RK τ (σ.setInst x r') := by
  refine RKm.trans h (fun y r lb hy hl => ?_)
  by_cases hyx : y = x
  · subst hyx
    simp only [setInst_inst, upd_same, Option.some.injEq] at hy
    subst hy
    rcases hr lb hl with h0 | ⟨r0, lb0, h1, h2, h3, h4⟩
    · exact Or.inl h0
    · exact Or.inr ⟨r0, lb0, h1, h2, h3, Or.inl h4⟩
  · simp only [setInst_inst, upd_other _ _ _ _ hyx] at hy
    exact Or.inr ⟨r, lb, hy, hl, rfl, Or.inl rfl⟩

theorem setInst_lb (h : RK τ σ) {x : InstId} {r0 : InstRec C} {lb0 : LbRec C}
    (hx : σ.inst x = some r0) (hl0 : r0.lb = some lb0) (r' : InstRec C) (lb' : LbRec C)
    (hl : r'.lb = some lb') (hb : lb'.lastTriedBallot = lb0.lastTriedBallot)
    (hp : lb'.prepareReplies = lb0.prepareReplies) : RK τ (σ.setInst x r') :=
  h.setInst x r' (fun lb2 h2 => by rw [hl] at h2; cases h2; exact Or.inr ⟨r0, lb0, hx, hl0, hb, hp⟩)

theorem setInst_keep (h : RK τ σ) {x : InstId} {r0 : InstRec C}
    (hx : σ.inst x = some r0) (r' : InstRec C) (hl : r'.lb = r0.lb) : RK τ (σ.setInst x r') :=
  h.setInst x r' (fun lb2 h2 => Or.inr ⟨r0, lb2, hx, hl ▸ h2, rfl, rfl⟩)

theorem getOrDefault (h : RK τ σ) (x : InstId) : RK τ (model.getOrDefault σ x).1 := by
  unfold model.getOrDefault
  split
  · exact h
  · exact h.setInst _ _ (fun lb h' => by simp [newInstanceDefault] at h')

theorem modLb (h : RK τ σ) (x : InstId) (f : LbRec C → LbRec C)
    (hf : ∀ r lb, σ.inst x = some r → r.lb = some lb →
      (f lb).lastTriedBallot = lb.lastTriedBallot ∧ (f lb).prepareReplies = lb.prepareReplies) :
    RK τ (model.modLb σ x f) := by
  unfold model.modLb
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      obtain ⟨h1, h2⟩ := hf r lb hr hlb
      exact h.setInst_lb hr hlb _ _ rfl h1 h2
    · exact h
  · exact h

theorem modLb_flags (h : RK τ σ) (x : InstId) (f : LbRec C → LbRec C)
    (hf : ∀ lb, (f lb).lastTriedBallot = lb.lastTriedBallot ∧
      (f lb).prepareReplies = lb.prepareReplies) : RK τ (model.modLb σ x f) :=
  h.modLb x f (fun _ lb _ _ => hf lb)

end RK

/-! ## The building blocks and handlers (all but `hRecover` and `hPrepareReply`) -/

theorem committedHere_rk {τ σ : RState C} (h : RK τ σ) (x : InstId) : RK τ (committedHere σ x).1 := by
  unfold committedHere
  repeat' split
  all_goals first
    | exact h
    | skip
  rename_i r hr _ _ lb hlb _ ps _
  exact h.setInst_lb hr hlb _ _ (by rfl) (by rfl) (by rfl)

theorem recoveryAccept_rk {τ σ : RState C} (h : RK τ σ) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) (fv : Bool) :
    RK τ (recoveryAccept σ alive x cmds seq deps fv).1 := by
  unfold recoveryAccept
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      exact ((h.setInst_lb hr hlb _ _ (by rfl) (by rfl) (by rfl)).bumpCrt _ _).updateConflicts _ _ _
    · exact h
  · exact h

theorem recoveryCommit_rk {τ σ : RState C} (h : RK τ σ) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) :
    RK τ (recoveryCommit σ alive x cmds seq deps).1 := by
  unfold recoveryCommit
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      dsimp only
      exact committedHere_rk (((h.setInst_lb hr hlb _ _ (by rfl) (by rfl) (by rfl)).bumpCrt _ _).updateConflicts _ _ _) x
    · exact h
  · exact h

theorem endWait_rk {τ σ : RState C} (h : RK τ σ) (alive : Nat → Bool) (x : InstId)
    {p : RState C × List (Out C)} (he : endWait σ alive x = some p) : RK τ p.1 := by
  unfold endWait at he
  dsimp only at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (injection he with he; subst he
       first | exact recoveryCommit_rk h alive x _ _ _ | exact recoveryAccept_rk h alive x _ _ _ _)

theorem recoveryLB_rk {τ σ σ' : RState C} (h : RK τ σ) {x : InstId} {b : Int}
    {o : Option (LbRec C)} (hh : recoveryLB σ x b = (σ', o)) : RK τ σ' := by
  rcases o with _ | lb
  · rcases recoveryLB_none hh with he | ⟨r, lb, hr, hlb, he⟩
    · rw [he]; exact h
    · rw [he]; exact h.setInst_lb hr hlb _ _ (by rfl) (by rfl) (by rfl)
  · rw [(recoveryLB_some hh).1]; exact h

theorem checkWaitingPass_rk {τ σ : RState C} (h : RK τ σ) (alive : Nat → Bool) :
    RK τ (checkWaitingPass σ alive).1 := by
  unfold checkWaitingPass
  dsimp only
  apply RK.waitingRecoveries
  apply foldl_inv (fun acc : RState C × List (Out C) × List InstId × Bool => RK τ acc.1) _ _ _ h
  intro acc iid _ hacc
  rcases acc with ⟨σ1, outs, still, pr⟩
  dsimp only at hacc ⊢
  split
  · exact hacc
  · split
    · exact hacc
    · rcases hr : recoveryLB σ1 iid _ with ⟨σ2, _ | lb⟩
      · exact recoveryLB_rk hacc hr
      · dsimp only
        rcases he : endWait σ2 alive iid with _ | ⟨σ3, o⟩
        · exact recoveryLB_rk hacc hr
        · exact (endWait_rk (recoveryLB_rk hacc hr) alive iid he).modLb_flags _ _
            (fun _ => ⟨rfl, rfl⟩)

theorem checkWaitingN_rk (alive : Nat → Bool) (k : Nat) {τ σ : RState C} (h : RK τ σ) :
    RK τ (checkWaitingN alive k σ).1 := by
  induction k generalizing σ with
  | zero => exact h
  | succ k ih =>
    unfold checkWaitingN
    dsimp only
    split
    · exact ih (checkWaitingPass_rk h alive)
    · exact checkWaitingPass_rk h alive

theorem checkWaiting_rk {τ σ : RState C} (h : RK τ σ) (alive : Nat → Bool) :
    RK τ (checkWaiting σ alive).1 :=
  checkWaitingN_rk alive _ h

theorem validateHere_rk {τ σ : RState C} (h : RK τ σ) (x : InstId) (b : Int) (cmds : List C)
    (seq : Int) (deps : List Int) : RK τ (validateHere σ x b cmds seq deps).1 := by
  unfold validateHere
  dsimp only
  exact ((h.getOrDefault x |>.setInst_keep (Mono.getOrDefault_snd_eq σ x) _ (by rfl)).bumpCrt _ _).updateConflicts _ _ _

theorem wK_rk {τ σ : RState C} (h : RK τ σ) (x : InstId) (k : Int) : RK τ (wK σ x k) := by
  unfold wK
  split
  · rename_i r hr
    split
    · exact h.setInst_keep hr _ rfl
    · exact h
  · exact h

theorem hValidateOK_rk {τ σ : RState C} (h : RK τ σ) (alive : Nat → Bool) (m : ValidateOK) :
    RK τ (hValidateOK σ alive m).1 := by
  unfold hValidateOK
  dsimp only
  have h0 := h.bumpRecv m.ballot
  rcases hr : recoveryLB (σ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact recoveryLB_rk h0 hr
  · obtain ⟨he, r, hrr, hlb, -, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hm := h0.modLb m.x (fun _ => { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv })
      (fun r0 lb0 h1 h2 => by rw [hrr] at h1; cases h1; rw [hlb] at h2; cases h2; exact ⟨rfl, rfl⟩)
    split
    · exact h0
    split
    · exact h0
    split
    · exact hm
    have hm2 := hm.modLb_flags m.x (fun lb => { lb with validating := false }) (fun _ => ⟨rfl, rfl⟩)
    split
    · exact recoveryAccept_rk hm2 alive m.x _ _ _ _
    split
    · exact recoveryAccept_rk hm2 alive m.x _ _ _ _
    have hm3 := hm2.modLb_flags m.x (fun lb => { lb with waiting := true }) (fun _ => ⟨rfl, rfl⟩)
    exact checkWaiting_rk ((wK_rk hm3 m.x _).waitingRecoveries _) alive

theorem recoverFromQuorum_rk {τ σ : RState C} (h : RK τ σ) (alive : Nat → Bool) (x : InstId) :
    RK τ (recoverFromQuorum σ alive x).1 := by
  unfold recoverFromQuorum
  split
  · exact h
  · rename_i lb hlb
    obtain ⟨r, hr, hrl⟩ := bind_lb_some hlb
    dsimp only
    split
    · exact recoveryCommit_rk h alive x _ _ _
    split
    · exact recoveryAccept_rk h alive x _ _ _ _
    split
    · exact recoveryAccept_rk h alive x _ _ _ _
    split
    · exact recoveryAccept_rk h alive x _ _ _ _
    split
    · exact recoveryAccept_rk h alive x _ _ _ _
    exact hValidateOK_rk (validateHere_rk (h.modLb x _ (fun r1 lb1 h1 h2 => by
      rw [hr] at h1; cases h1; rw [hrl] at h2; cases h2; exact ⟨rfl, rfl⟩)) _ _ _ _ _) alive _

theorem hPreAcceptReply_rk {τ σ : RState C} (h : RK τ σ) (alive : Nat → Bool)
    (m : PreAcceptReply) : RK τ (hPreAcceptReply σ alive m).1 := by
  unfold hPreAcceptReply
  split
  · exact h
  · rename_i r hr
    split
    · exact h
    · rename_i lb hlb
      have hr' : (σ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have h0 := h.bumpRecv m.ballot
      dsimp only
      repeat' split
      all_goals first
        | exact h0
        | exact checkWaiting_rk (committedHere_rk (h0.setInst_lb hr' hlb _ _ (by rfl) (by rfl) (by rfl)) _) alive
        | exact h0.setInst_lb hr' hlb _ _ (by rfl) (by rfl) (by rfl)

theorem hAcceptReply_rk {τ σ : RState C} (h : RK τ σ) (alive : Nat → Bool) (m : AcceptReply) :
    RK τ (hAcceptReply σ alive m).1 := by
  unfold hAcceptReply
  split
  · exact h
  · rename_i r hr
    split
    · exact h
    · rename_i lb hlb
      have hr' : (σ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have h0 := h.bumpRecv m.ballot
      dsimp only
      repeat' split
      all_goals first
        | exact h0
        | exact checkWaiting_rk (committedHere_rk (h0.setInst_lb hr' hlb _ _ (by rfl) (by rfl) (by rfl)) _) alive
        | exact h0.setInst_lb hr' hlb _ _ (by rfl) (by rfl) (by rfl)

theorem hMsg_rk_other {τ : RState C} (alive : Nat → Bool) (m : Msg C)
    (hm : ∀ p, m ≠ .prepareReply p) : RK τ (hMsg τ alive m).1 := by
  have h := RKm.refl τ
  cases m with
  | prepareReply p => exact absurd rfl (hm p)
  | prepare m =>
    unfold hMsg hPrepare; dsimp only; split
    · exact h.bumpRecv _ |>.getOrDefault _
    · exact (h.bumpRecv _ |>.getOrDefault _).setInst_keep
        (Mono.getOrDefault_snd_eq _ _) _ (by rfl)
  | preAccept m =>
    unfold hMsg hPreAccept; dsimp only; split
    · exact (h.bumpRecv _ |>.bumpCrt _ _).getOrDefault _
    · exact ((h.bumpRecv _ |>.bumpCrt _ _).getOrDefault _ |>.setInst_keep
        (Mono.getOrDefault_snd_eq _ _) _ (by rfl)).updateConflicts _ _ _
  | preAcceptReply m => exact hPreAcceptReply_rk h alive m
  | accept m =>
    unfold hMsg hAccept; dsimp only; split
    · exact (h.bumpRecv _ |>.bumpCrt _ _).getOrDefault _
    · split
      · exact (h.bumpRecv _ |>.bumpCrt _ _).getOrDefault _
      · exact ((h.bumpRecv _ |>.bumpCrt _ _).getOrDefault _ |>.setInst_keep
          (Mono.getOrDefault_snd_eq _ _) _ (by rfl)).updateConflicts _ _ _
  | acceptReply m => exact hAcceptReply_rk h alive m
  | commit m =>
    unfold hMsg hCommit; dsimp only; split
    · exact (h.bumpCrt _ _ |>.bumpRecv _).getOrDefault _
    · split
      · exact (h.bumpCrt _ _ |>.bumpRecv _).getOrDefault _
      · exact checkWaiting_rk (committedHere_rk (((h.bumpCrt _ _ |>.bumpRecv _).getOrDefault _
          |>.setInst_keep (Mono.getOrDefault_snd_eq _ _) _ (by rfl)).updateConflicts _ _ _) _) alive
  | validate m =>
    unfold hMsg hValidate; dsimp only; split
    · exact h.bumpRecv _ |>.getOrDefault _
    · exact validateHere_rk (h.bumpRecv m.ballot |>.getOrDefault m.x) m.x m.ballot m.command m.seq m.deps
  | validateOK m => exact hValidateOK_rk h alive m
  | waiting m =>
    unfold hMsg hWaiting; dsimp only; split
    · exact h
    · refine checkWaiting_rk ?_ alive
      split
      · exact (h.getOrDefault _).setInst_keep (Mono.getOrDefault_snd_eq _ _) _ rfl
      · exact h.getOrDefault _

theorem hPropose_rk (τ : RState C) (alive : Nat → Bool) (props : List (Proposal C)) :
    RK τ (hPropose τ alive props).1 := by
  unfold hPropose
  split
  · exact RKm.refl τ
  · unfold startPhase1
    dsimp only
    exact RK.updateConflicts (RK.setInst ((RKm.refl τ).crtSet _) _ _
      (fun lb' h' => by simp only [Option.some.injEq] at h'; subst h'; exact Or.inl ⟨rfl, rfl⟩)) _ _ _

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

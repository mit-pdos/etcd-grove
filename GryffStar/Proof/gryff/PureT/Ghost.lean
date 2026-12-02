/-
Ported from dsverify-lab examples/gryff/proof/GryffProof/PureT/Ghost.lean (run gryff-bump-1, lab master 915f964; notes/dsv-gryff.md).
gryff-star (G1.2): the part's own, over the new model (the wait's recursion: `checkWaitingPass` by
induction on its list, `checkWaitingF` on its fuel); `stepR_ghost` states a client request by its
event (`Ev.reqKey`), as `Ev.clientReq` is `Pure/LinDefs`'s.

Unit A2: the model's ghost fields (hub request R-I-1, unit I): only client requests change
`nReqs` (by one) and `used` (by the request's key), in any state.
-/
module

public import GryffStar.Proof.gryff.PureT.Total

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.gryff.pure.tot

open model kahn

variable [GrN]

/-- `s'` has `s`'s ghost fields. -/
def GhostEq (s s' : RState) : Prop := s'.nReqs = s.nReqs ∧ s'.used = s.used

theorem GhostEq.refl (s : RState) : GhostEq s s := ⟨rfl, rfl⟩
theorem GhostEq.trans {s1 s2 s3 : RState} (a : GhostEq s1 s2) (b : GhostEq s2 s3) :
    GhostEq s1 s3 := ⟨b.1.trans a.1, b.2.trans a.2⟩

section
variable (s : RState) (q i x seq : w32) (c : Copy) (cmds : List Cmd) (f : LB → LB)
@[simp] theorem setInst_nReqs : (s.setInst q i c).nReqs = s.nReqs := rfl
@[simp] theorem setInst_used : (s.setInst q i c).used = s.used := rfl
@[simp] theorem setCrt_nReqs : (s.setCrt q x).nReqs = s.nReqs := rfl
@[simp] theorem setCrt_used : (s.setCrt q x).used = s.used := rfl
@[simp] theorem updConf_nReqs : (updateConflicts s cmds q i seq).nReqs = s.nReqs := by
  obtain ⟨cf, ms, he, -⟩ := updateConflicts_eq s cmds q i seq; rw [he]
@[simp] theorem updConf_used : (updateConflicts s cmds q i seq).used = s.used := by
  obtain ⟨cf, ms, he, -⟩ := updateConflicts_eq s cmds q i seq; rw [he]
@[simp] theorem raiseCrt_nReqs : (s.raiseCrt q i).nReqs = s.nReqs := by
  unfold RState.raiseCrt; split <;> rfl
@[simp] theorem raiseCrt_used : (s.raiseCrt q i).used = s.used := by
  unfold RState.raiseCrt; split <;> rfl
@[simp] theorem modLB_nReqs : (s.modLB q i f).nReqs = s.nReqs := by
  unfold RState.modLB; split <;> rfl
@[simp] theorem modLB_used : (s.modLB q i f).used = s.used := by
  unfold RState.modLB; split <;> rfl
@[simp] theorem iod_nReqs : (s.instOrDefault q i).1.nReqs = s.nReqs := by
  unfold RState.instOrDefault; split <;> rfl
@[simp] theorem iod_used : (s.instOrDefault q i).1.used = s.used := by
  unfold RState.instOrDefault; split <;> rfl
end

theorem ghost_updCommitted {s s' : RState} {q : w32} (h : updateCommitted s q = some s') :
    GhostEq s s' := by
  obtain ⟨cu, rfl⟩ := updateCommitted_form h; exact ⟨rfl, rfl⟩

theorem ex_bind_ok {α β : Type} {x : Except Fail α} {f : α → Except Fail β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem opt_bind_some {α β : Type} {x : Option α} {f : α → Option β} {b : β}
    (h : (x >>= f) = some b) : ∃ a, x = some a ∧ f a = some b := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

theorem ghost_committedHere {s s' : RState} {q i : w32} (h : committedHere s q i = some s') :
    GhostEq s s' := by
  unfold committedHere at h
  obtain ⟨s1, h1, h2⟩ := opt_bind_some h
  refine (ghost_updCommitted h1).trans ?_
  revert h2
  repeat' split
  all_goals intro h2
  all_goals (simp only [pure, Option.some.injEq] at h2; subst h2; simp [GhostEq])

set_option hygiene false in
/-- Closes a leaf `h : <result> = .ok res ⊢ GhostEq s res.1` without a sub-call. -/
macro "gleaf" : tactic => `(tactic| first
  | (cases h; done)
  | (simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; simp [GhostEq]; done)
  | (simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; simp [GhostEq, RState.overwrite]; done)
  | (simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; unfold RState.overwrite; split <;> simp [GhostEq]; done)
  | (have hgc := ghost_committedHere ‹committedHere _ _ _ = some _›
     simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
     simp only [GhostEq] at hgc ⊢; simp [hgc]; done))

theorem ghost_acceptAsLeader {s : RState} {q i : w32} {cmds : List Cmd} {seq : w32} {deps : Deps}
    {base : ValTag} {res : RState × List Out} (h : acceptAsLeader s q i cmds seq deps base = .ok res) :
    GhostEq s res.1 := by
  simp only [acceptAsLeader] at h
  revert h
  repeat' split
  all_goals intro h
  all_goals gleaf

theorem ghost_acceptNop {s : RState} {q i : w32} {res : RState × List Out}
    (h : acceptNop s q i = .ok res) : GhostEq s res.1 := ghost_acceptAsLeader h

theorem ghost_commitAsLeader0 {s : RState} {q i : w32} {res : RState × List Out}
    (h : commitAsLeader0 s q i = .ok res) : GhostEq s res.1 := by
  simp only [commitAsLeader0] at h
  revert h
  repeat' split
  all_goals intro h
  all_goals gleaf

theorem ghost_recoveryLB {s : RState} {q i b : w32} {res : RState × Option LB}
    (h : recoveryLB s q i b = .ok res) : GhostEq s res.1 := by
  simp only [recoveryLB] at h
  revert h
  repeat' split
  all_goals intro h
  all_goals gleaf

/-- A step function that keeps the ghost fields. -/
def GK (f : RState → StepRes) : Prop := ∀ s res, f s = .ok res → GhostEq s res.1

set_option hygiene false in
syntax "gew" : tactic

set_option hygiene false in
macro_rules
  | `(tactic| gew) => `(tactic| first
    | (cases h; done)
    | (intro x hx
       simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; cases hx; done)
    | (intro x hx
       obtain ⟨a, ha, h⟩ := ex_bind_ok h
       simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
       simp only [Option.some.injEq] at hx; subst hx
       first
         | exact ghost_acceptAsLeader ha
         | exact ghost_acceptNop ha)
    | (intro x hx
       obtain ⟨⟨s2, o1⟩, ha, h⟩ := ex_bind_ok h
       obtain ⟨⟨s3, o2⟩, hb, h⟩ := ex_bind_ok h
       simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
       simp only [Option.some.injEq] at hx; subst hx
       have g1 := ghost_commitAsLeader0 ha
       have g2 := hcw _ _ hb
       refine GhostEq.trans ?_ (g1.trans g2)
       simp [GhostEq])
    | (obtain ⟨a, -, h⟩ := ex_bind_ok h
       revert h
       (repeat' split) <;> intro h <;> gew))

theorem ghost_endWait {cw : RState → StepRes} (hcw : GK cw) {s : RState} {q i : w32}
    {res : Option (RState × List Out)} (h : endWait cw s q i = .ok res) :
    ∀ x, res = some x → GhostEq s x.1 := by
  simp only [endWait] at h
  revert h
  repeat' split
  all_goals intro h
  all_goals gew

set_option hygiene false in
syntax "gpass" : tactic

set_option hygiene false in
macro_rules
  | `(tactic| gpass) => `(tactic| first
    | (cases h; done)
    | (obtain ⟨⟨a1, a2, a3, a4⟩, ha, h⟩ := ex_bind_ok h
       have gx := ghost_pass hcw _ _ ha
       simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
       refine GhostEq.trans ?_ gx
       simp [GhostEq]; done)
    | (obtain ⟨⟨s1, r1⟩, ha, h⟩ := ex_bind_ok h
       refine GhostEq.trans (ghost_recoveryLB ha) ?_
       revert h
       (repeat' split) <;> intro h <;> gpass)
    | (obtain ⟨r2, hb, h⟩ := ex_bind_ok h
       revert h
       rcases r2 with _ | ⟨s2, o⟩ <;> intro h
       · gpass
       · refine GhostEq.trans (ghost_endWait hcw hb _ rfl) ?_
         gpass))

theorem ghost_pass {cw : RState → StepRes} (hcw : GK cw) :
    ∀ (L : List (w32 × w32)) (s : RState) {res : RState × List Out × List (w32 × w32) × Bool},
      checkWaitingPass cw s L = .ok res → GhostEq s res.1
  | [], s, res, h => by
    simp only [checkWaitingPass, pure, Except.pure, Except.ok.injEq] at h; subst h
    exact GhostEq.refl _
  | (q, i) :: rest, s, res, h => by
    simp only [checkWaitingPass] at h
    revert h
    repeat' split
    all_goals intro h
    all_goals gpass

theorem ghost_cwF : ∀ f, GK (checkWaitingF f)
  | 0 => by intro s res h; simp only [checkWaitingF] at h; cases h
  | f + 1 => by
    intro s res h
    simp only [checkWaitingF] at h
    obtain ⟨⟨s1, outs, still, pr⟩, ha, h⟩ := ex_bind_ok h
    have g1 := ghost_pass (ghost_cwF f) _ _ ha
    revert h
    split <;> intro h
    · obtain ⟨⟨s2, o2⟩, hb, h⟩ := ex_bind_ok h
      have g2 := ghost_cwF f _ _ hb
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact g1.trans (GhostEq.trans (by simp [GhostEq]) g2)
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact g1.trans (by simp [GhostEq])

theorem ghost_checkWaiting : GK checkWaiting := fun s res h => ghost_cwF _ s res h

theorem ghost_commitAsLeader {s : RState} {q i : w32} {res : RState × List Out}
    (h : commitAsLeader s q i = .ok res) : GhostEq s res.1 := by
  simp only [commitAsLeader] at h
  obtain ⟨⟨s1, o1⟩, ha, h⟩ := ex_bind_ok h
  obtain ⟨⟨s2, o2⟩, hb, h⟩ := ex_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
  exact (ghost_commitAsLeader0 ha).trans (ghost_checkWaiting _ (s2, o2) hb)

theorem ghost_validateHere {s : RState} {q i b : w32} {cmds : List Cmd} {seq : w32} {deps : Deps}
    {base : ValTag} {res : RState × ValidateOKM}
    (h : validateHere s q i b cmds seq deps base = .ok res) : GhostEq s res.1 := by
  simp only [validateHere] at h
  revert h
  repeat' split
  all_goals intro h
  all_goals gleaf

set_option hygiene false in
/-- `GhostEq s S` for the state `S` a leaf starts from. -/
macro "gpre" : tactic => `(tactic| first
  | (simp [GhostEq]; done)
  | (have hgc := ghost_committedHere ‹committedHere _ _ _ = some _›
     simp only [GhostEq] at hgc ⊢; simp [hgc]; done))

set_option hygiene false in
syntax "gall" : tactic

set_option hygiene false in
/-- A leaf of a handler's inversion: a result, a tail call, or a call whose result the rest reads. -/
macro_rules
  | `(tactic| gall) => `(tactic| first
    | gleaf
    | (refine GhostEq.trans ?_ (ghost_acceptAsLeader h); gpre)
    | (refine GhostEq.trans ?_ (ghost_acceptNop h); gpre)
    | (refine GhostEq.trans ?_ (ghost_commitAsLeader h); gpre)
    | (refine GhostEq.trans ?_ (ghost_checkWaiting _ _ h); gpre)
    | (refine GhostEq.trans ?_ (ghost_startPhase1 h); gpre)
    | (refine GhostEq.trans ?_ (ghost_handleExecuted h); gpre)
    | (refine GhostEq.trans ?_ (ghost_handleExecuted h); unfold RState.overwrite; split <;> simp [GhostEq]; done)
    | (obtain ⟨⟨a1, a2⟩, ha, h⟩ := ex_bind_ok h
       first
         | refine GhostEq.trans (GhostEq.trans (by gpre) (ghost_recoveryLB ha)) ?_
         | refine GhostEq.trans (GhostEq.trans (by gpre) (ghost_validateHere ha)) ?_
         | refine GhostEq.trans (GhostEq.trans (by gpre) (ghost_checkWaiting _ _ ha)) ?_
         | refine GhostEq.trans (GhostEq.trans (by gpre) (ghost_stepValidateOK ha)) ?_
         | refine GhostEq.trans (GhostEq.trans (by gpre) (ghost_recoverFromQuorum ha)) ?_
       revert h
       (repeat' split) <;> intro h <;> gall))

theorem ghost_startPhase1 {s : RState} {q i b : w32} {ps : List Proposal} {cmds : List Cmd}
    {res : RState × List Out} (h : startPhase1 s q i b ps cmds = .ok res) : GhostEq s res.1 := by
  simp only [startPhase1] at h
  revert h
  repeat' split
  all_goals intro h
  all_goals gleaf

theorem ghost_handleExecuted {s : RState} {m : ExecutedM} {res : RState × List Out}
    (h : handleExecuted s m = .ok res) : GhostEq s res.1 := by
  simp only [handleExecuted] at h
  revert h
  repeat' split
  all_goals intro h
  all_goals gleaf

theorem ghost_stepValidateOK {s : RState} {m : ValidateOKM} {res : RState × List Out}
    (h : stepValidateOK s m = .ok res) : GhostEq s res.1 := by
  simp only [stepValidateOK] at h
  revert h
  repeat' split
  all_goals intro h
  all_goals gall

theorem ghost_recoverFromQuorum {s : RState} {q i : w32} {res : RState × List Out}
    (h : recoverFromQuorum s q i = .ok res) : GhostEq s res.1 := by
  simp only [recoverFromQuorum] at h
  revert h
  repeat' split
  all_goals intro h
  all_goals gall

theorem ghost_stepPrepare (s : RState) (m : PrepareM) {res : RState × List Out}
    (h : stepPrepare s m = .ok res) : GhostEq s res.1 := by
  simp only [stepPrepare] at h
  revert h
  repeat' split
  all_goals intro h
  all_goals gall

theorem ghost_stepPreAccept (s : RState) (m : PreAcceptM) {res : RState × List Out}
    (h : stepPreAccept s m = .ok res) : GhostEq s res.1 := by
  simp only [stepPreAccept] at h
  revert h
  repeat' split
  all_goals intro h
  all_goals gall

theorem ghost_stepAccept (s : RState) (m : EAcceptM) {res : RState × List Out}
    (h : stepAccept s m = .ok res) : GhostEq s res.1 := by
  simp only [stepAccept] at h
  revert h
  repeat' split
  all_goals intro h
  all_goals gall

theorem ghost_stepCommit (s : RState) (m : ECommitM) {res : RState × List Out}
    (h : stepCommit s m = .ok res) : GhostEq s res.1 := by
  simp only [stepCommit] at h
  revert h
  repeat' split
  all_goals intro h
  all_goals gall

theorem ghost_stepPreAcceptReply (s : RState) (m : PreAcceptReplyM) {res : RState × List Out}
    (h : stepPreAcceptReply s m = .ok res) : GhostEq s res.1 := by
  by_cases hbx : inBox m.replica m.inst = true
  · simp only [stepPreAcceptReply, hbx, Bool.not_true, Bool.false_eq_true, if_false] at h
    try tsimp [] at h
    revert h
    repeat' split
    all_goals intro h
    all_goals first
      | gleaf
      | (refine GhostEq.trans ?_ (ghost_acceptAsLeader h); gpre)
      | (refine GhostEq.trans ?_ (ghost_commitAsLeader h); gpre)
  · simp only [stepPreAcceptReply, hbx, Bool.not_false, if_true] at h; cases h

theorem ghost_stepAcceptReply (s : RState) (m : AcceptReplyM) {res : RState × List Out}
    (h : stepAcceptReply s m = .ok res) : GhostEq s res.1 := by
  simp only [stepAcceptReply] at h
  revert h
  repeat' split
  all_goals intro h
  all_goals gall

theorem ghost_stepPrepareReply (s : RState) (m : PrepareReplyM) {res : RState × List Out}
    (h : stepPrepareReply s m = .ok res) : GhostEq s res.1 := by
  simp only [stepPrepareReply] at h
  revert h
  repeat' split
  all_goals intro h
  all_goals gall

theorem ghost_stepValidate (s : RState) (m : ValidateM) {res : RState × List Out}
    (h : stepValidate s m = .ok res) : GhostEq s res.1 := by
  simp only [stepValidate] at h
  revert h
  repeat' split
  all_goals intro h
  all_goals gall

theorem ghost_stepWaiting (s : RState) (m : WaitingM) {res : RState × List Out}
    (h : stepWaiting s m = .ok res) : GhostEq s res.1 := by
  simp only [stepWaiting] at h
  revert h
  repeat' split
  all_goals intro h
  all_goals gall

theorem ghost_stepExecuteOverwrite (s : RState) (m : ExecuteOverwriteM) {res : RState × List Out}
    (h : stepExecuteOverwrite s m = .ok res) : GhostEq s res.1 := by
  simp only [stepExecuteOverwrite] at h
  revert h
  repeat' split
  all_goals intro h
  all_goals gall

theorem ghost_stepRecover (s : RState) (q i : w32) {res : RState × List Out}
    (h : stepRecover s q i = .ok res) : GhostEq s res.1 := by
  simp only [stepRecover] at h
  revert h
  repeat' split
  all_goals intro h
  all_goals gall

theorem ghost_stepExec (s : RState) (q i : w32) {res : RState × List Out}
    (h : stepExec s q i = .ok res) : GhostEq s res.1 := by
  simp only [stepExec] at h
  revert h
  repeat' split
  all_goals intro h
  all_goals gall

theorem opt_forIn_inv {α β : Type} (l : List α) (init : β) (f : α → β → Option (ForInStep β))
    (I : β → Prop) (h0 : I init)
    (hs : ∀ a b r, I b → f a b = some r → I r.value) {res : β}
    (h : forIn l init f = some res) : I res := by
  induction l generalizing init with
  | nil => simp at h; subst h; exact h0
  | cons a l ih =>
    rw [List.forIn_cons] at h
    cases hf : f a init with
    | none => rw [hf] at h; cases h
    | some r =>
      rw [hf] at h
      have hr := hs a init r h0 hf
      cases r with
      | done b => simp at h; subst h; exact hr
      | yield b => exact ih b hr h

theorem ex_forIn_inv {α β : Type} (l : List α) (init : β) (f : α → β → Except Fail (ForInStep β))
    (I : β → Prop) (h0 : I init)
    (hs : ∀ a b r, I b → f a b = .ok r → I r.value) {res : β}
    (h : forIn l init f = .ok res) : I res := by
  induction l generalizing init with
  | nil => simp [pure, Except.pure] at h; subst h; exact h0
  | cons a l ih =>
    rw [List.forIn_cons] at h
    cases hf : f a init with
    | error e => rw [hf] at h; cases h
    | ok r =>
      rw [hf] at h
      have hr := hs a init r h0 hf
      cases r with
      | done b => simp [bind, Except.bind, pure, Except.pure] at h; subst h; exact hr
      | yield b => exact ih b hr h

theorem ghost_shortCircuit {s s' : RState} {n : w32} {v : ValTag} {b : Bool} {o : List Out}
    (h : shortCircuit s n v b = some (s', o)) : GhostEq s s' := by
  rcases Perennial.gryff.model.shortCircuit_cases h with h | ⟨rfl, rfl⟩
  rotate_left
  · exact GhostEq.refl _
  unfold Perennial.gryff.model.shortCircuitReads at h
  split at h
  · simp only [] at h
    obtain ⟨x, hx, hf⟩ := opt_bind_some h
    have hI := opt_forIn_inv _ _ _ (fun b => GhostEq s b.1) ⟨rfl, rfl⟩ (by
        intro a b r hb hr
        split at hr
        · simp at hr; subst hr; exact hb
        · split at hr
          · split at hr
            · simp at hr; subst hr; exact ⟨hb.1, hb.2⟩
            · simp at hr; subst hr; exact hb
          · simp at hr; subst hr; exact hb) hx
    split at hf
    · split at hf
      · simp only [pure, Option.some.injEq, Prod.mk.injEq] at hf; obtain ⟨rfl, rfl⟩ := hf; exact hI
      · cases hf
    · simp only [pure, Option.some.injEq, Prod.mk.injEq] at hf; obtain ⟨rfl, rfl⟩ := hf; exact hI
  · cases h

theorem ghost_stepRead1 (s : RState) (m : Read1ProxiedM) {res : RState × List Out}
    (h : stepRead1 s m = .ok res) : GhostEq s res.1 := by
  tsimp [stepRead1] at h
  revert h
  repeat' split
  all_goals intro h
  all_goals gall

theorem ghost_stepRead2 (s : RState) (m : Read2ProxiedM) {res : RState × List Out}
    (h : stepRead2 s m = .ok res) : GhostEq s res.1 := by
  tsimp [stepRead2] at h
  revert h
  repeat' split
  all_goals intro h
  all_goals gall

theorem ghost_stepWrite1 (s : RState) (m : Write1ProxiedM) {res : RState × List Out}
    (h : stepWrite1 s m = .ok res) : GhostEq s res.1 := by
  tsimp [stepWrite1] at h
  revert h
  repeat' split
  all_goals intro h
  all_goals gall

theorem ghost_stepWrite2 (s : RState) (m : Write2ProxiedM) {res : RState × List Out}
    (h : stepWrite2 s m = .ok res) : GhostEq s res.1 := by
  tsimp [stepWrite2] at h
  revert h
  repeat' split
  all_goals intro h
  all_goals gall

theorem ghost_stepRead1Reply (s : RState) (m : Read1ReplyM) {res : RState × List Out}
    (h : stepRead1Reply s m = .ok res) : GhostEq s res.1 := by
  tsimp [stepRead1Reply] at h
  revert h
  repeat' split
  all_goals intro h
  all_goals gall

theorem ghost_stepRead2Reply (s : RState) (m : Read2ReplyM) {res : RState × List Out}
    (h : stepRead2Reply s m = .ok res) : GhostEq s res.1 := by
  tsimp [stepRead2Reply] at h
  revert h
  repeat' split
  all_goals intro h
  all_goals gall

theorem ghost_iteSc {c : Prop} [Decidable c] {s s1 : RState} {n : w32} {v : ValTag} {b : Bool}
    {o : List Out} (h : (if c then shortCircuit s n v b else some (s, [])) = some (s1, o)) :
    GhostEq s s1 := by
  split at h
  · exact ghost_shortCircuit h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact GhostEq.refl _

set_option hygiene false in
/-- A leaf after `shortCircuit`. -/
macro "gsc" : tactic => `(tactic| first
  | gall
  | (have hsc := ghost_shortCircuit ‹shortCircuit _ _ _ _ = some _›
     simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
     simp only [GhostEq] at hsc ⊢; simp [hsc]; done)
  | (have hsc := ghost_iteSc ‹(if _ then shortCircuit _ _ _ _ else some _) = some _›
     simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
     simp only [GhostEq] at hsc ⊢; simp [hsc]; done))

theorem ghost_stepWrite1Reply (s : RState) (m : Write1ReplyM) {res : RState × List Out}
    (h : stepWrite1Reply s m = .ok res) : GhostEq s res.1 := by
  tsimp [stepWrite1Reply] at h
  revert h
  repeat' split
  all_goals intro h
  all_goals gsc

theorem ghost_stepWrite2Reply (s : RState) (m : Write2ReplyM) {res : RState × List Out}
    (h : stepWrite2Reply s m = .ok res) : GhostEq s res.1 := by
  tsimp [stepWrite2Reply] at h
  revert h
  repeat' split
  all_goals intro h
  all_goals gsc

theorem ghost_stepClientWrite (s : RState) (rid cid : w32) (k v : w64) (d : Dep)
    {res : RState × List Out} (h : stepClientWrite s rid cid k v d = .ok res) :
    res.1.nReqs = s.nReqs + 1 ∧ res.1.used = (cid, rid) :: s.used := by
  tsimp [stepClientWrite] at h
  revert h
  repeat' split
  all_goals intro h
  all_goals first
    | (cases h; done)
    | (simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; simp)

theorem ghost_stepClientRead (s : RState) (rid cid : w32) (k : w64) (d : Dep)
    {res : RState × List Out} (h : stepClientRead s rid cid k d = .ok res) :
    res.1.nReqs = s.nReqs + 1 ∧ res.1.used = (cid, rid) :: s.used := by
  tsimp [stepClientRead] at h
  revert h
  split
  · intro h; cases h
  · split
    · intro h; cases h
    · split
      · intro h; cases h
      · intro h
        obtain ⟨a, ha, hb⟩ := ex_bind_ok h
        have hI := ex_forIn_inv _ _ _ (fun b : RState => b.nReqs = s.nReqs + 1 ∧
          b.used = (cid, rid) :: s.used) ⟨rfl, rfl⟩ (by
            intro x b r hb' hr
            split at hr
            · split at hr
              · simp only [pure, Except.pure, Except.ok.injEq] at hr; subst hr; exact hb'
              · cases hr
            · simp only [pure, Except.pure, Except.ok.injEq] at hr; subst hr; exact hb') ha
        split at hb
        · simp only [pure, Except.pure, Except.ok.injEq] at hb; subst hb; exact hI
        · cases hb

theorem ghost_stepClientRMW (s : RState) (rid cid : w32) (k : w64) (d : Dep) (oldV newV : w64)
    {res : RState × List Out} (h : stepClientRMW s rid cid k d oldV newV = .ok res) :
    res.1.nReqs = s.nReqs + 1 ∧ res.1.used = (cid, rid) :: s.used := by
  tsimp [stepClientRMW] at h
  revert h
  repeat' split
  all_goals intro h
  all_goals first
    | (cases h; done)
    | (obtain ⟨-, -, h⟩ := handlePropose_ok h; unfold handleProposeBody at h
       have hg := ghost_startPhase1 h
       simp only [GhostEq] at hg
       simp [hg, RState.setCrt])

/-- A client request's key `(client id, request id)`. -/
def _root_.Perennial.gryff.model.Ev.reqKey : Ev → Option (w32 × w32)
  | .read rid cid _ _ => some (cid, rid)
  | .write rid cid _ _ _ => some (cid, rid)
  | .rmw rid cid _ _ _ _ => some (cid, rid)
  | _ => none

/-- **R-I-1** (unit I's request): a step changes the ghost fields only at a client request:
`nReqs` grows by one and `used` gains the request's key. Any state. -/
theorem stepR_ghost {k : Fin nR} {s s' : RState} {e : Ev} {o : List Out}
    (h : stepR k s e = .ok (s', o)) :
    s'.nReqs = s.nReqs + (if e.reqKey.isSome then 1 else 0) ∧
      ∀ key ∈ s'.used, key ∈ s.used ∨ e.reqKey = some key := by
  have hnc : GhostEq s s' → e.reqKey = none →
      s'.nReqs = s.nReqs + (if e.reqKey.isSome then 1 else 0) ∧
      ∀ key ∈ s'.used, key ∈ s.used ∨ e.reqKey = some key := by
    intro hge hn
    rw [hn]
    refine ⟨by simp [hge.1], fun key hk => Or.inl (hge.2 ▸ hk)⟩
  have hreq : ∀ cid rid, e.reqKey = some (cid, rid) → s'.nReqs = s.nReqs + 1 →
      s'.used = (cid, rid) :: s.used →
      s'.nReqs = s.nReqs + (if e.reqKey.isSome then 1 else 0) ∧
      ∀ key ∈ s'.used, key ∈ s.used ∨ e.reqKey = some key := by
    intro cid rid he h1 h2
    rw [he]
    refine ⟨by simp [h1], fun key hk => ?_⟩
    rw [h2] at hk; simp only [List.mem_cons] at hk
    rcases hk with rfl | hk
    · exact Or.inr rfl
    · exact Or.inl hk
  cases e with
  | msg m =>
    refine hnc ?_ rfl
    have hr : ∀ {res : RState × List Out}, res = (s', o) → GhostEq s res.1 → GhostEq s s' := by
      intro res he hg; subst he; exact hg
    cases m with
    | read1 m => exact hr rfl (ghost_stepRead1 s m h)
    | read2 m => exact hr rfl (ghost_stepRead2 s m h)
    | read1Reply m => exact hr rfl (ghost_stepRead1Reply s m h)
    | read2Reply m => exact hr rfl (ghost_stepRead2Reply s m h)
    | write1 m => exact hr rfl (ghost_stepWrite1 s m h)
    | write2 m => exact hr rfl (ghost_stepWrite2 s m h)
    | write1Reply m => exact hr rfl (ghost_stepWrite1Reply s m h)
    | write2Reply m => exact hr rfl (ghost_stepWrite2Reply s m h)
    | preAccept m => exact hr rfl (ghost_stepPreAccept s m h)
    | preAcceptReply m => exact hr rfl (ghost_stepPreAcceptReply s m h)
    | accept m => exact hr rfl (ghost_stepAccept s m h)
    | acceptReply m => exact hr rfl (ghost_stepAcceptReply s m h)
    | commit m => exact hr rfl (ghost_stepCommit s m h)
    | prepare m => exact hr rfl (ghost_stepPrepare s m h)
    | prepareReply m => exact hr rfl (ghost_stepPrepareReply s m h)
    | validate m => exact hr rfl (ghost_stepValidate s m h)
    | validateOK m => exact hr rfl (ghost_stepValidateOK h)
    | waiting m => exact hr rfl (ghost_stepWaiting s m h)
    | executed m => exact hr rfl (ghost_handleExecuted h)
    | executeOverwrite m => exact hr rfl (ghost_stepExecuteOverwrite s m h)
  | read rid cid k d =>
    obtain ⟨h1, h2⟩ := ghost_stepClientRead s rid cid k d h
    exact hreq cid rid rfl h1 h2
  | write rid cid k v d =>
    obtain ⟨h1, h2⟩ := ghost_stepClientWrite s rid cid k v d h
    exact hreq cid rid rfl h1 h2
  | rmw rid cid k d oldV newV =>
    obtain ⟨h1, h2⟩ := ghost_stepClientRMW s rid cid k d oldV newV h
    exact hreq cid rid rfl h1 h2
  | forceWrite =>
    refine hnc ?_ rfl
    simp only [stepR, stepForceWrite, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h; exact GhostEq.refl _
  | recover q i => exact hnc (ghost_stepRecover s q i h) rfl
  | exec q i => exact hnc (ghost_stepExec s q i h) rfl

end Perennial.gryff.pure.tot

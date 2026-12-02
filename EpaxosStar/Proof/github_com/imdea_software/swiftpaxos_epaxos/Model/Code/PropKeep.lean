/-
The proposals a leader bookkeeping holds (`lb.clientProposals`) along the protocol
(notes/epaxos-optimized-quorum-plan.md §12.4, what `InvExec.ownerLb` and the proposal tokens need):
no handler but `handlePropose` (`startPhase1`) gives a bookkeeping proposals it did not hold
before. `hRecover` copies the record's own; `committedHere` drops them; every other write keeps
them (`CPK`, in the style of `LbKeep.lean`).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Code.ComKeep

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

/-- `x` has, in `σ`, a bookkeeping holding the proposals `ps`. -/
def cpAt (σ : RState C) (x : InstId) (ps : List (Proposal C)) : Prop :=
  ∃ r lb, σ.inst x = some r ∧ r.lb = some lb ∧ lb.clientProposals = some ps

/-- Every bookkeeping of `σ` holding proposals held them in `τ`. -/
def CPK (τ σ : RState C) : Prop :=
  ∀ x r lb ps, σ.inst x = some r → r.lb = some lb → lb.clientProposals = some ps → cpAt τ x ps

namespace CPK

variable {τ σ υ : RState C}

theorem refl (σ : RState C) : CPK σ σ := fun _ r lb _ hr hlb hp => ⟨r, lb, hr, hlb, hp⟩

theorem trans (h : CPK τ σ) (h' : CPK σ υ) : CPK τ υ := by
  intro x r lb ps hr hlb hp
  obtain ⟨r1, lb1, h1, h2, h3⟩ := h' x r lb ps hr hlb hp
  exact h x r1 lb1 ps h1 h2 h3

theorem of_inst (h : CPK τ σ) {σ' : RState C} (hi : σ'.inst = σ.inst) : CPK τ σ' := by
  intro x r lb ps hr; rw [hi] at hr; exact h x r lb ps hr

theorem bumpRecv (h : CPK τ σ) (b : Int) : CPK τ (σ.bumpRecv b) := h.of_inst (by simp)
theorem bumpCrt (h : CPK τ σ) (q : Nat) (n : Int) : CPK τ (σ.bumpCrt q n) := h.of_inst (by simp)
theorem updateConflicts (h : CPK τ σ) (cmds : List C) (x : InstId) (seq : Int) :
    CPK τ (model.updateConflicts σ cmds x seq) := h.of_inst rfl
theorem waitingRecoveries (h : CPK τ σ) (l : List InstId) :
    CPK τ { σ with waitingRecoveries := l } := h.of_inst rfl
theorem crtSet (h : CPK τ σ) (f : Nat → Int) : CPK τ { σ with crtInstance := f } := h.of_inst rfl

theorem setInst (h : CPK τ σ) (x : InstId) (r' : InstRec C)
    (hr : ∀ lb ps, r'.lb = some lb → lb.clientProposals = some ps → cpAt σ x ps) :
    CPK τ (σ.setInst x r') := by
  intro y r lb ps hy hlb hp
  by_cases hyx : y = x
  · subst hyx
    simp only [setInst_inst, upd_same, Option.some.injEq] at hy; subst hy
    obtain ⟨r1, lb1, h1, h2, h3⟩ := hr lb ps hlb hp
    exact h y r1 lb1 ps h1 h2 h3
  · simp only [setInst_inst, upd_other _ _ _ _ hyx] at hy; exact h y r lb ps hy hlb hp

/-- Writing `x`'s record back with its bookkeeping's proposals. -/
theorem setInst_same (h : CPK τ σ) {x : InstId} {r : InstRec C} (hr : σ.inst x = some r)
    (r' : InstRec C) (hl : ∀ lb', r'.lb = some lb' → lb'.clientProposals = none ∨ ∃ lb,
      r.lb = some lb ∧ lb'.clientProposals = lb.clientProposals) : CPK τ (σ.setInst x r') :=
  h.setInst x r' fun lb' ps h' hp => by
    rcases hl lb' h' with hn | ⟨lb, hlb, he⟩
    · rw [hn] at hp; cases hp
    · exact ⟨r, lb, hr, hlb, by rw [← he]; exact hp⟩

theorem setInst_lb (h : CPK τ σ) {x : InstId} {r : InstRec C} (hr : σ.inst x = some r)
    (r' : InstRec C) (he : r'.lb = r.lb) : CPK τ (σ.setInst x r') :=
  h.setInst_same hr r' (fun lb' h' => Or.inr ⟨lb', he ▸ h', rfl⟩)

theorem getOrDefault (h : CPK τ σ) (x : InstId) : CPK τ (model.getOrDefault σ x).1 := by
  unfold model.getOrDefault
  split
  · exact h
  · exact h.setInst _ _ (fun lb' _ h' => by simp [newInstanceDefault] at h')

theorem modLb (h : CPK τ σ) (x : InstId) (f : LbRec C → LbRec C)
    (hf : ∀ r lb, σ.inst x = some r → r.lb = some lb →
      (f lb).clientProposals = lb.clientProposals) : CPK τ (model.modLb σ x f) := by
  unfold model.modLb
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      exact h.setInst_same hr _ (fun lb' h' => Or.inr ⟨lb, hlb, by
        simp only [Option.some.injEq] at h'; subst h'; exact hf r lb hr hlb⟩)
    · exact h
  · exact h

theorem modLb_flags (h : CPK τ σ) (x : InstId) (f : LbRec C → LbRec C)
    (hf : ∀ lb, (f lb).clientProposals = lb.clientProposals) : CPK τ (model.modLb σ x f) :=
  h.modLb x f (fun _ lb _ _ => hf lb)

theorem waitingK (h : CPK τ σ) (x : InstId) (k : Int) :
    CPK τ (match σ.inst x with
      | some r => if k > r.waitingK then σ.setInst x { r with waitingK := k } else σ
      | none => σ) := by
  split
  · rename_i r hr
    split
    · exact h.setInst_lb hr _ (by rfl)
    · exact h
  · exact h

end CPK

/-- `lb'` is `lb` with fields other than the proposals changed. -/
macro "cp_tac" h:ident : tactic => `(tactic| first
  | (simp only [Option.some.injEq] at $h:ident; subst $h:ident; rfl)
  | (dsimp only at $h:ident; simp only [Option.some.injEq] at $h:ident; subst $h:ident; rfl)
  | (cases $h:ident; rfl))

/-! ## The building blocks -/

theorem committedHere_cpk (τ : RState C) (x : InstId) : CPK τ (committedHere τ x).1 := by
  unfold committedHere
  repeat' split
  all_goals first
    | exact CPK.refl τ
    | skip
  rename_i r hr _ _ lb hlb _ ps _
  exact (CPK.refl τ).setInst_same hr _ (fun lb' h' => Or.inl (by
    simp only [Option.some.injEq] at h'; subst h'; rfl))

theorem recoveryAccept_cpk (τ : RState C) (alive : Nat → Bool) (x : InstId) (cmds : List C)
    (seq : Int) (deps : List Int) (fv : Bool) :
    CPK τ (recoveryAccept τ alive x cmds seq deps fv).1 := by
  unfold recoveryAccept
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      exact (((CPK.refl τ).setInst_same hr _ (fun lb' h' => Or.inr ⟨lb, hlb, by
        cp_tac h'⟩)).bumpCrt _ _).updateConflicts _ _ _
    · exact CPK.refl τ
  · exact CPK.refl τ

theorem recoveryCommit_cpk (τ : RState C) (alive : Nat → Bool) (x : InstId) (cmds : List C)
    (seq : Int) (deps : List Int) : CPK τ (recoveryCommit τ alive x cmds seq deps).1 := by
  unfold recoveryCommit
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      dsimp only
      exact ((((CPK.refl τ).setInst_same hr _ (fun lb' h' => Or.inr ⟨lb, hlb, by
        cp_tac h'⟩)).bumpCrt _ _).updateConflicts _ _ _).trans (committedHere_cpk _ x)
    · exact CPK.refl τ
  · exact CPK.refl τ

theorem endWait_cpk (τ : RState C) (alive : Nat → Bool) (x : InstId)
    {p : RState C × List (Out C)} (he : endWait τ alive x = some p) : CPK τ p.1 := by
  unfold endWait at he
  dsimp only at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (injection he with he; subst he
       first | exact recoveryCommit_cpk _ _ _ _ _ _ | exact recoveryAccept_cpk _ _ _ _ _ _ _)

theorem recoveryLB_cpk (τ : RState C) (x : InstId) (b : Int) : CPK τ (recoveryLB τ x b).1 := by
  rcases h : recoveryLB τ x b with ⟨τ', _ | lb⟩
  · rcases recoveryLB_none h with rfl | ⟨r, lb, hr, hlb, rfl⟩
    · exact CPK.refl _
    · exact (CPK.refl _).setInst_same hr _ (fun lb' h' => Or.inr ⟨lb, hlb, by cp_tac h'⟩)
  · rw [(recoveryLB_some h).1]; exact CPK.refl _

theorem recoveryLB_cpk_of {τ τ' : RState C} {x : InstId} {b : Int} {o : Option (LbRec C)}
    (h : recoveryLB τ x b = (τ', o)) : CPK τ τ' := by
  have := recoveryLB_cpk τ x b; rw [h] at this; exact this

theorem checkWaitingPass_cpk (τ : RState C) (alive : Nat → Bool) :
    CPK τ (checkWaitingPass τ alive).1 := by
  unfold checkWaitingPass
  dsimp only
  have key := foldl_inv
    (fun acc : RState C × List (Out C) × List InstId × Bool => CPK τ acc.1)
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
    τ.waitingRecoveries (τ, [], [], false) (CPK.refl τ) ?_
  · exact key.waitingRecoveries _
  · intro acc iid _ hacc
    rcases acc with ⟨σ1, outs, still, pr⟩
    dsimp only at hacc ⊢
    split
    · exact hacc
    · split
      · exact hacc
      · rcases hr : recoveryLB σ1 iid _ with ⟨σ2, _ | lb⟩
        · dsimp only
          exact hacc.trans (recoveryLB_cpk_of hr)
        · dsimp only
          have he2 := (recoveryLB_some hr).1
          subst he2
          rcases he : endWait σ2 alive iid with _ | ⟨σ3, o⟩
          · exact hacc
          · try dsimp only
            exact (hacc.trans (endWait_cpk _ alive iid he)).modLb_flags iid _ (fun _ => rfl)

theorem checkWaitingN_cpk (alive : Nat → Bool) (k : Nat) (τ : RState C) :
    CPK τ (checkWaitingN alive k τ).1 := by
  induction k generalizing τ with
  | zero => exact CPK.refl τ
  | succ k ih =>
    unfold checkWaitingN
    dsimp only
    split
    · exact (checkWaitingPass_cpk τ alive).trans (ih _)
    · exact checkWaitingPass_cpk τ alive

theorem checkWaiting_cpk (τ : RState C) (alive : Nat → Bool) : CPK τ (checkWaiting τ alive).1 :=
  checkWaitingN_cpk alive _ τ

theorem validateHere_cpk (τ : RState C) (x : InstId) (b : Int) (cmds : List C) (seq : Int)
    (deps : List Int) : CPK τ (validateHere τ x b cmds seq deps).1 := by
  unfold validateHere
  dsimp only
  have h2 := Mono.getOrDefault_snd_eq τ x
  exact ((((CPK.refl τ).getOrDefault x).setInst_lb h2 _ (by rfl)).bumpCrt _ _).updateConflicts _ _ _

/-! ## The handlers -/

theorem hPrepare_cpk (τ : RState C) (m : Prepare) : CPK τ (hPrepare τ m).1 := by
  unfold hPrepare
  dsimp only
  have h0 := ((CPK.refl τ).bumpRecv m.ballot).getOrDefault m.x
  have h2 := Mono.getOrDefault_snd_eq (τ.bumpRecv m.ballot) m.x
  split
  · exact h0
  · exact h0.setInst_lb h2 _ (by rfl)

theorem hValidate_cpk (τ : RState C) (m : Accept C) : CPK τ (hValidate τ m).1 := by
  unfold hValidate
  dsimp only
  have h0 := ((CPK.refl τ).bumpRecv m.ballot).getOrDefault m.x
  split
  · exact h0
  · exact h0.trans (validateHere_cpk _ m.x m.ballot m.command m.seq m.deps)

theorem hWaiting_cpk (τ : RState C) (alive : Nat → Bool) (m : Waiting) :
    CPK τ (hWaiting τ alive m).1 := by
  unfold hWaiting
  dsimp only
  split
  · exact CPK.refl τ
  · have h1 := (CPK.refl τ).getOrDefault m.x
    have h2 := Mono.getOrDefault_snd_eq τ m.x
    have h3 : CPK τ (if m.k > (getOrDefault τ m.x).2.waitingK then
        (getOrDefault τ m.x).1.setInst m.x { (getOrDefault τ m.x).2 with waitingK := m.k }
        else (getOrDefault τ m.x).1) := by
      split
      · exact h1.setInst_lb h2 _ (by rfl)
      · exact h1
    exact h3.trans (checkWaiting_cpk _ alive)

theorem hCommit_cpk (τ : RState C) (alive : Nat → Bool) (m : Accept C) :
    CPK τ (hCommit τ alive m).1 := by
  unfold hCommit
  dsimp only
  have h0 := (((CPK.refl τ).bumpCrt m.x.q m.x.i).bumpRecv m.ballot).getOrDefault m.x
  have h2 := Mono.getOrDefault_snd_eq ((τ.bumpCrt m.x.q m.x.i).bumpRecv m.ballot) m.x
  split
  · exact h0
  · split
    · exact h0
    · exact (((h0.setInst_lb h2 _ (by rfl)).updateConflicts _ _ _).trans (committedHere_cpk _ _)).trans
        (checkWaiting_cpk _ alive)

theorem hAccept_cpk (τ : RState C) (m : Accept C) : CPK τ (hAccept τ m).1 := by
  unfold hAccept
  dsimp only
  have h0 := (((CPK.refl τ).bumpRecv m.ballot).bumpCrt m.x.q m.x.i).getOrDefault m.x
  have h2 := Mono.getOrDefault_snd_eq ((τ.bumpRecv m.ballot).bumpCrt m.x.q m.x.i) m.x
  split
  · exact h0
  · split
    · exact h0
    · exact (h0.setInst_lb h2 _ (by rfl)).updateConflicts _ _ _

theorem hAcceptReply_cpk (τ : RState C) (alive : Nat → Bool) (m : AcceptReply) :
    CPK τ (hAcceptReply τ alive m).1 := by
  unfold hAcceptReply
  split
  · exact CPK.refl τ
  · rename_i r hr
    split
    · exact CPK.refl τ
    · rename_i lb hlb
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have h0 := (CPK.refl τ).bumpRecv m.ballot
      dsimp only
      split
      · exact h0
      split
      · exact h0
      split
      · exact h0
      split
      · exact ((h0.setInst_same hr' _ (fun lb' h' => Or.inr ⟨lb, hlb, by cp_tac h'⟩)).trans
          (committedHere_cpk _ _)).trans (checkWaiting_cpk _ alive)
      · exact h0.setInst_same hr' _ (fun lb' h' => Or.inr ⟨lb, hlb, by cp_tac h'⟩)

theorem hPreAcceptReply_cpk (τ : RState C) (alive : Nat → Bool) (m : PreAcceptReply) :
    CPK τ (hPreAcceptReply τ alive m).1 := by
  unfold hPreAcceptReply
  split
  · exact CPK.refl τ
  · rename_i r hr
    split
    · exact CPK.refl τ
    · rename_i lb hlb
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have h0 := (CPK.refl τ).bumpRecv m.ballot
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
      · exact ((h0.setInst_same hr' _ (fun lb' h' => Or.inr ⟨lb, hlb, by cp_tac h'⟩)).trans
          (committedHere_cpk _ _)).trans (checkWaiting_cpk _ alive)
      split
      · exact h0.setInst_same hr' _ (fun lb' h' => Or.inr ⟨lb, hlb, by cp_tac h'⟩)
      · exact h0.setInst_same hr' _ (fun lb' h' => Or.inr ⟨lb, hlb, by cp_tac h'⟩)

theorem hValidateOK_cpk (τ : RState C) (alive : Nat → Bool) (m : ValidateOK) :
    CPK τ (hValidateOK τ alive m).1 := by
  unfold hValidateOK
  dsimp only
  have h0 := (CPK.refl τ).bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact h0.trans (recoveryLB_cpk_of hr)
  · obtain ⟨he, r, hrr, hlb, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hm := h0.modLb m.x (fun _ => { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv })
      (fun r' lb' h1 h2 => by
      rw [hrr] at h1; cases h1; rw [hlb] at h2; cases h2; rfl)
    split
    · exact h0
    split
    · exact h0
    split
    · exact hm
    have hm2 := hm.modLb_flags m.x (fun lb => { lb with validating := false }) (fun _ => rfl)
    split
    · first | exact hm2.trans (recoveryAccept_cpk _ alive _ _ _ _ _)
            | exact hm2.trans (recoveryAccept_cpk _ alive _ _ _ _ _)
    split
    · first | exact hm2.trans (recoveryAccept_cpk _ alive _ _ _ _ _)
            | exact hm2.trans (recoveryAccept_cpk _ alive _ _ _ _ _)
    have hm3 := hm2.modLb_flags m.x (fun lb => { lb with waiting := true }) (fun _ => rfl)
    exact ((hm3.waitingK m.x _).waitingRecoveries _).trans (checkWaiting_cpk _ alive)

theorem recoverFromQuorum_cpk (τ : RState C) (alive : Nat → Bool) (x : InstId) :
    CPK τ (recoverFromQuorum τ alive x).1 := by
  unfold recoverFromQuorum
  split
  · exact CPK.refl τ
  · rename_i lb hlb
    dsimp only
    split
    · exact recoveryCommit_cpk _ _ _ _ _ _
    split
    · exact recoveryAccept_cpk _ _ _ _ _ _ _
    split
    · exact recoveryAccept_cpk _ _ _ _ _ _ _
    split
    · exact recoveryAccept_cpk _ _ _ _ _ _ _
    split
    · exact recoveryAccept_cpk _ _ _ _ _ _ _
    exact (((CPK.refl τ).modLb x _ (fun r' lb' h1 h2 => by
        simp only [h1, Option.bind_some, h2] at hlb; cases hlb; rfl)).trans
        (validateHere_cpk _ _ _ _ _ _)).trans (hValidateOK_cpk _ alive _)

theorem hPrepareReply_cpk (τ : RState C) (alive : Nat → Bool) (m : PrepareReply C) :
    CPK τ (hPrepareReply τ alive m).1 := by
  unfold hPrepareReply
  dsimp only
  have h0 := (CPK.refl τ).bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact h0.trans (recoveryLB_cpk_of hr)
  · obtain ⟨he, r, hrr, hlb, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hm := h0.modLb m.x (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] })
      (fun r' lb' h1 h2 => by rw [hrr] at h1; cases h1; rw [hlb] at h2; cases h2; rfl)
    split
    · exact h0
    split
    · exact h0
    split
    · exact hm.trans (checkWaiting_cpk _ alive)
    split
    · exact hm
    have hm2 := hm.modLb_flags m.x
      (fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length }) (fun _ => rfl)
    exact (hm2.trans (recoverFromQuorum_cpk _ alive _)).trans (checkWaiting_cpk _ alive)

theorem hRecover_cpk (τ : RState C) (alive : Nat → Bool) (x : InstId) :
    CPK τ (hRecover τ alive x).1 := by
  unfold hRecover
  have key : ∀ (τ0 : RState C) (r0 : InstRec C) (stop : Bool), CPK τ τ0 → τ0.inst x = some r0 →
      CPK τ (if stop = true then (τ0, ([] : List (Out C))) else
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
      · refine h0.setInst x _ (fun lb ps hlb hp => ?_)
        simp only [Option.some.injEq] at hlb; subst hlb
        simp only at hp
        cases hl : r0.lb with
        | none => rw [hl] at hp; cases hp
        | some lb0 =>
          rw [hl] at hp
          exact ⟨r0, lb0, hr0, hl, hp⟩
  rcases hh : τ.inst x with _ | r0
  · exact key _ _ _ ((CPK.refl τ).setInst _ _ (fun lb' _ h' => by simp [newInstanceDefault] at h'))
      (by simp)
  · exact key _ _ _ (CPK.refl τ) hh

theorem hPreAccept_cpk (τ : RState C) (m : PreAccept C) : CPK τ (hPreAccept τ m).1 := by
  unfold hPreAccept
  dsimp only
  have h0 := (((CPK.refl τ).bumpRecv m.ballot).bumpCrt m.x.q m.x.i).getOrDefault m.x
  have h2 := Mono.getOrDefault_snd_eq ((τ.bumpRecv m.ballot).bumpCrt m.x.q m.x.i) m.x
  split
  · exact h0
  · exact (h0.setInst_lb h2 _ (by rfl)).updateConflicts _ _ _

theorem hMsg_cpk (τ : RState C) (alive : Nat → Bool) (m : Msg C) : CPK τ (hMsg τ alive m).1 := by
  cases m with
  | prepare m => exact hPrepare_cpk τ m
  | prepareReply m => exact hPrepareReply_cpk τ alive m
  | preAccept m => exact hPreAccept_cpk τ m
  | preAcceptReply m => exact hPreAcceptReply_cpk τ alive m
  | accept m => exact hAccept_cpk τ m
  | acceptReply m => exact hAcceptReply_cpk τ alive m
  | commit m => exact hCommit_cpk τ alive m
  | validate m => exact hValidate_cpk τ m
  | validateOK m => exact hValidateOK_cpk τ alive m
  | waiting m => exact hWaiting_cpk τ alive m

/-- `handlePropose`: a bookkeeping holding proposals held them before, or is the new instance's,
holding the batch. -/
theorem hPropose_cpk (τ : RState C) (alive : Nat → Bool) (props : List (Proposal C))
    (x : InstId) (r : InstRec C) (lb : LbRec C) (ps : List (Proposal C))
    (hr : (hPropose τ alive props).1.inst x = some r) (hlb : r.lb = some lb)
    (hp : lb.clientProposals = some ps) :
    cpAt τ x ps ∨ (¬ τ.crtInstance τ.id + 1 ≥ (MAX_INSTANCE : Int) - 1 ∧
      x = ⟨τ.id, (τ.crtInstance τ.id + 1).toNat⟩ ∧ ps = props) := by
  unfold hPropose at hr
  split at hr
  · exact Or.inl ⟨r, lb, hr, hlb, hp⟩
  · rename_i hc
    unfold startPhase1 at hr
    dsimp only at hr
    simp only [updateConflicts, setInst_inst, upd_apply] at hr
    split at hr
    · rename_i hx
      right
      refine ⟨hc, hx, ?_⟩
      simp only [Option.some.injEq] at hr; subst hr
      simp only [Option.some.injEq] at hlb; subst hlb
      simp only [Option.some.injEq] at hp; exact hp.symm
    · left; exact ⟨r, lb, hr, hlb, hp⟩

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

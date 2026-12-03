/-
**`regCovers`** (Inv. 6 in the code, notes/epaxos-optimized-quorum-plan.md §11.4): a replica that
pre-accepted or validated `x` with payload `c` holds a registration of `x` for every command of `c`
in its conflicts map. The registration is appended (`updateConflicts`) in the same atom as the
event (`hPreAccept`, `startPhase1`, `validateHere`), and `regs` only grows (`Mono`).

Outputs: `NR` (no pre-accept or validation event) for every block but those three and their
callers; `RP` (`Mono` and every such event registered in the final state) for those.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Recorded

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

/-- The instance and payload of a pre-accept or validation event. -/
def Ev.regOf : Ev C → Option (InstId × List C)
  | .preAccepted x _ c .. => some (x, c)
  | .validated x _ c .. => some (x, c)
  | _ => none

def Out.regOf : Out C → Option (InstId × List C)
  | .ev e => e.regOf
  | _ => none

/-- `x` is registered in `σ` for every command of `c`. -/
def Registered (σ : RState C) (x : InstId) (c : List C) : Prop :=
  ∀ cmd ∈ c, ∃ s, (⟨x, cmd, s⟩ : Reg C) ∈ σ.regs

def RegOut (σ : RState C) (o : Out C) : Prop := ∀ x c, o.regOf = some (x, c) → Registered σ x c

def NR (os : List (Out C)) : Prop := ∀ o ∈ os, o.regOf = none

def RP (τ : RState C) (p : RState C × List (Out C)) : Prop := Mono τ p.1 ∧ ∀ o ∈ p.2, RegOut p.1 o

theorem Registered.mono {σ σ' : RState C} (h : Mono σ σ') {x : InstId} {c : List C}
    (hr : Registered σ x c) : Registered σ' x c := by
  intro cmd hc
  obtain ⟨s, hs⟩ := hr cmd hc
  exact ⟨s, h.regs.subset hs⟩

theorem RegOut.of_none {σ : RState C} {o : Out C} (h : o.regOf = none) : RegOut σ o :=
  fun x c hc => by rw [h] at hc; cases hc

theorem registered_uc (σ : RState C) (cmds : List C) (x : InstId) (seq : Int) :
    Registered (updateConflicts σ cmds x seq) x cmds :=
  fun cmd hc => ⟨seq, by simp only [updateConflicts, List.mem_append, List.mem_map]
                         exact Or.inr ⟨cmd, hc, rfl⟩⟩

theorem NR.append {o1 o2 : List (Out C)} (h1 : NR o1) (h2 : NR o2) : NR (o1 ++ o2) :=
  fun o ho => (List.mem_append.mp ho).elim (h1 o) (h2 o)

theorem NR.nil : NR (C := C) [] := fun _ h => by cases h

theorem nr_sendAll (to : List Nat) (m : Msg C) : NR (sendAll to m) := by
  intro o ho; obtain ⟨q, _, rfl⟩ := mem_sendAll.mp ho; rfl

theorem RP.of_nr {τ σ : RState C} (hm : Mono τ σ) {os : List (Out C)} (h : NR os) : RP τ (σ, os) :=
  ⟨hm, fun o ho => RegOut.of_none (h o ho)⟩

theorem RP.seq {τ σ1 σ2 : RState C} {o1 o2 : List (Out C)} (h1 : RP τ (σ1, o1))
    (h2 : RP σ1 (σ2, o2)) : RP τ (σ2, o1 ++ o2) :=
  ⟨h1.1.trans h2.1, fun o ho => (List.mem_append.mp ho).elim
    (fun h x c hc => (h1.2 o h x c hc).mono h2.1) (h2.2 o)⟩

/-! ## The blocks without a pre-accept or validation -/

theorem committedHere_nr (τ : RState C) (x : InstId) : NR (committedHere τ x).2 := by
  unfold committedHere
  repeat' split
  all_goals first
    | exact NR.nil
    | skip
  intro o ho
  simp only [List.mem_map] at ho
  obtain ⟨p, _, rfl⟩ := ho; rfl

theorem recoveryAccept_nr (τ : RState C) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) (fv : Bool) :
    NR (recoveryAccept τ alive x cmds seq deps fv).2 := by
  unfold recoveryAccept
  split
  · split
    · dsimp only
      refine NR.append (NR.append (fun o ho => ?_) (fun o ho => ?_)) (nr_sendAll _ _)
      · simp only [List.mem_singleton] at ho; subst ho; rfl
      · split at ho
        · simp only [List.mem_singleton] at ho; subst ho; rfl
        · cases ho
    · exact NR.nil
  · exact NR.nil

theorem recoveryCommit_nr (τ : RState C) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) :
    NR (recoveryCommit τ alive x cmds seq deps).2 := by
  unfold recoveryCommit
  split
  · split
    · dsimp only
      refine NR.append (NR.append (fun o ho => ?_) (committedHere_nr _ _)) (nr_sendAll _ _)
      simp only [List.mem_singleton] at ho; subst ho; rfl
    · exact NR.nil
  · exact NR.nil

theorem endWait_nr (τ : RState C) (alive : Nat → Bool) (x : InstId)
    {p : RState C × List (Out C)} (he : endWait τ alive x = some p) : NR p.2 := by
  unfold endWait at he
  dsimp only at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (injection he with he; subst he
       first | exact recoveryCommit_nr τ alive x _ _ _ | exact recoveryAccept_nr τ alive x _ _ _ _)

theorem checkWaitingPass_nr (τ : RState C) (alive : Nat → Bool) :
    NR (checkWaitingPass τ alive).2.1 := by
  unfold checkWaitingPass
  dsimp only
  exact foldl_inv
    (fun acc : RState C × List (Out C) × List InstId × Bool => NR acc.2.1)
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
    τ.waitingRecoveries (τ, [], [], false) NR.nil (by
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
            · exact hacc.append (endWait_nr σ2 alive iid he))

theorem checkWaitingN_nr (alive : Nat → Bool) (k : Nat) (τ : RState C) :
    NR (checkWaitingN alive k τ).2 := by
  induction k generalizing τ with
  | zero => exact NR.nil
  | succ k ih =>
    unfold checkWaitingN
    dsimp only
    split
    · exact (checkWaitingPass_nr τ alive).append (ih _)
    · exact checkWaitingPass_nr τ alive

theorem checkWaiting_nr (τ : RState C) (alive : Nat → Bool) : NR (checkWaiting τ alive).2 :=
  checkWaitingN_nr alive _ τ

theorem hPrepare_nr (τ : RState C) (m : Prepare) : NR (hPrepare τ m).2 := by
  unfold hPrepare
  dsimp only
  split
  · exact NR.nil
  · intro o ho; simp only [List.mem_singleton] at ho; subst ho; rfl

theorem hWaiting_nr (τ : RState C) (alive : Nat → Bool) (m : Waiting) :
    NR (hWaiting τ alive m).2 := by
  unfold hWaiting
  dsimp only
  split
  · exact NR.nil
  · exact checkWaiting_nr _ alive

theorem hCommit_nr (τ : RState C) (alive : Nat → Bool) (m : Accept C) :
    NR (hCommit τ alive m).2 := by
  unfold hCommit
  dsimp only
  split
  · exact NR.nil
  · split
    · exact NR.nil
    · refine NR.append (NR.append (fun o ho => ?_) (committedHere_nr _ _)) (checkWaiting_nr _ _)
      simp only [List.mem_singleton] at ho; subst ho; rfl

theorem hAccept_nr (τ : RState C) (m : Accept C) : NR (hAccept τ m).2 := by
  unfold hAccept
  dsimp only
  split
  · exact NR.nil
  · split
    · intro o ho; simp only [List.nil_append, List.mem_singleton] at ho; subst ho; rfl
    · intro o ho
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at ho
      rcases ho with rfl | rfl <;> rfl

theorem hAcceptReply_nr (τ : RState C) (alive : Nat → Bool) (m : AcceptReply) :
    NR (hAcceptReply τ alive m).2 := by
  unfold hAcceptReply
  split
  · exact NR.nil
  · split
    · exact NR.nil
    · dsimp only
      split
      · exact NR.nil
      split
      · exact NR.nil
      split
      · exact NR.nil
      split
      · refine NR.append (NR.append (NR.append (fun o ho => ?_) (committedHere_nr _ _))
          (nr_sendAll _ _)) (checkWaiting_nr _ _)
        simp only [List.mem_singleton] at ho; subst ho; rfl
      · exact NR.nil

theorem hPreAcceptReply_nr (τ : RState C) (alive : Nat → Bool) (m : PreAcceptReply) :
    NR (hPreAcceptReply τ alive m).2 := by
  unfold hPreAcceptReply
  split
  · exact NR.nil
  · split
    · exact NR.nil
    · dsimp only
      split
      · exact NR.nil
      split
      · exact NR.nil
      split
      · exact NR.nil
      split
      · exact NR.nil
      split
      · exact NR.nil
      split
      · refine NR.append (NR.append (NR.append (fun o ho => ?_) (committedHere_nr _ _))
          (checkWaiting_nr _ _)) (nr_sendAll _ _)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl <;> rfl
      split
      · refine NR.append (fun o ho => ?_) (nr_sendAll _ _)
        simp only [List.mem_singleton] at ho; subst ho; rfl
      · exact NR.nil

theorem hValidateOK_nr (τ : RState C) (alive : Nat → Bool) (m : ValidateOK) :
    NR (hValidateOK τ alive m).2 := by
  unfold hValidateOK
  dsimp only
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact NR.nil
  · dsimp only
    split
    · exact NR.nil
    split
    · exact NR.nil
    split
    · exact NR.nil
    split
    · exact recoveryAccept_nr _ alive m.x _ _ _ _
    split
    · exact recoveryAccept_nr _ alive m.x _ _ _ _
    refine NR.append (NR.append (fun o ho => ?_) (fun o ho => ?_)) (checkWaiting_nr _ _)
    · simp only [List.mem_singleton] at ho; subst ho; rfl
    · simp only [List.mem_map] at ho; obtain ⟨q, _, rfl⟩ := ho; rfl

theorem hRecover_nr (τ : RState C) (alive : Nat → Bool) (x : InstId) :
    NR (hRecover τ alive x).2 := by
  unfold hRecover
  have key : ∀ (τ0 : RState C) (r0 : InstRec C) (stop : Bool),
      NR (if stop = true then (τ0, ([] : List (Out C))) else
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
    · exact NR.nil
    · split
      · exact NR.nil
      · refine NR.append (fun o ho => ?_) (by unfold bcastPrepare; exact nr_sendAll _ _)
        simp only [List.mem_singleton] at ho; subst ho; rfl
  rcases τ.inst x with _ | r0
  · exact key _ _ _
  · exact key _ _ _

/-! ## The blocks with one -/

theorem validateHere_rp (τ : RState C) (x : InstId) (b : Int) (cmds : List C) (seq : Int)
    (deps : List Int) :
    RP τ ((validateHere τ x b cmds seq deps).1, (validateHere τ x b cmds seq deps).2.2) := by
  refine ⟨(Mono.refl τ).validateHere x b cmds seq deps, fun o ho => ?_⟩
  unfold validateHere at ho ⊢
  dsimp only at ho ⊢
  simp only [List.mem_singleton] at ho; subst ho
  intro y c hc
  simp only [Out.regOf, Ev.regOf, Option.some.injEq, Prod.mk.injEq] at hc
  obtain ⟨rfl, rfl⟩ := hc
  exact registered_uc _ _ _ _

theorem hValidate_rp (τ : RState C) (m : Accept C) : RP τ (hValidate τ m) := by
  unfold hValidate
  dsimp only
  have h0 := ((Mono.refl τ).bumpRecv m.ballot).getOrDefault m.x
  split
  · exact RP.of_nr h0 NR.nil
  · have hv := validateHere_rp (getOrDefault (τ.bumpRecv m.ballot) m.x).1 m.x m.ballot m.command
      m.seq m.deps
    refine ⟨h0.trans hv.1, fun o ho => ?_⟩
    rcases List.mem_append.mp ho with ho | ho
    · exact hv.2 o ho
    · simp only [List.mem_singleton] at ho; subst ho; exact RegOut.of_none rfl

theorem hPreAccept_rp (τ : RState C) (m : PreAccept C) : RP τ (hPreAccept τ m) := by
  refine ⟨(Mono.refl τ).hPreAccept m, ?_⟩
  unfold hPreAccept
  dsimp only
  split
  · intro o ho; cases ho
  · intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · intro y c hc
      simp only [Out.regOf, Ev.regOf, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact registered_uc _ _ _ _
    · exact RegOut.of_none rfl

theorem hPropose_rp (τ : RState C) (alive : Nat → Bool) (props : List (Proposal C)) :
    RP τ (hPropose τ alive props) := by
  refine ⟨(Mono.refl τ).hPropose alive props, ?_⟩
  unfold hPropose
  split
  · intro o ho; cases ho
  · unfold startPhase1
    dsimp only
    intro o ho
    simp only [List.cons_append, List.nil_append, List.mem_cons] at ho
    rcases ho with rfl | ho
    · intro y c hc
      simp only [Out.regOf, Ev.regOf, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact registered_uc _ _ _ _
    · exact RegOut.of_none (nr_sendAll _ _ o ho)

/-- The Validate phase's core (l. 58). -/
theorem rfq_tail_rp {τ σa : RState C} (hm : Mono τ σa) (alive : Nat → Bool) (x : InstId)
    (b : Int) (cmd : List C) (seq : Int) (deps : List Int) (sends : List (Out C)) (hs : NR sends) :
    RP τ
      ((hValidateOK (validateHere σa x b cmd seq deps).1 alive
        (validateHere σa x b cmd seq deps).2.1).1,
      (validateHere σa x b cmd seq deps).2.2 ++ sends ++
        (hValidateOK (validateHere σa x b cmd seq deps).1 alive
          (validateHere σa x b cmd seq deps).2.1).2) := by
  have hv := validateHere_rp σa x b cmd seq deps
  exact RP.seq (RP.seq ⟨hm.trans hv.1, hv.2⟩ (RP.of_nr (Mono.refl _) hs))
    (RP.of_nr ((Mono.refl _).hValidateOK ..) (hValidateOK_nr _ alive _))

theorem recoverFromQuorum_rp (τ : RState C) (alive : Nat → Bool) (x : InstId) :
    RP τ (recoverFromQuorum τ alive x) := by
  unfold recoverFromQuorum
  rcases hl : (τ.inst x).bind (·.lb) with _ | lb0
  · exact RP.of_nr (Mono.refl τ) NR.nil
  dsimp only
  split
  · exact RP.of_nr ((Mono.refl τ).recoveryCommit ..) (recoveryCommit_nr τ alive x _ _ _)
  split
  · exact RP.of_nr ((Mono.refl τ).recoveryAccept ..) (recoveryAccept_nr τ alive x _ _ _ _)
  split
  · exact RP.of_nr ((Mono.refl τ).recoveryAccept ..) (recoveryAccept_nr τ alive x _ _ _ _)
  split
  · exact RP.of_nr ((Mono.refl τ).recoveryAccept ..) (recoveryAccept_nr τ alive x _ _ _ _)
  split
  · exact RP.of_nr ((Mono.refl τ).recoveryAccept ..) (recoveryAccept_nr τ alive x _ _ _ _)
  refine rfq_tail_rp ((Mono.refl τ).modLb x _) alive x _ _ _ _ _ (fun o ho => ?_)
  simp only [List.mem_map] at ho
  obtain ⟨e, _, rfl⟩ := ho; rfl

theorem RP.of {τ σ : RState C} (hm : Mono τ σ) {p : RState C × List (Out C)} (hk : RP σ p) :
    RP τ p := ⟨hm.trans hk.1, hk.2⟩

theorem hPrepareReply_rp (τ : RState C) (alive : Nat → Bool) (m : PrepareReply C) :
    RP τ (hPrepareReply τ alive m) := by
  unfold hPrepareReply
  dsimp only
  have h0 := (Mono.refl τ).bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact RP.of_nr (h0.recoveryLB_of hr) NR.nil
  · obtain ⟨he, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hm := h0.modLb m.x (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] })
    split
    · exact RP.of_nr h0 NR.nil
    split
    · exact RP.of_nr h0 NR.nil
    split
    · exact RP.of_nr (hm.checkWaiting alive) (checkWaiting_nr _ alive)
    split
    · exact RP.of_nr hm NR.nil
    have hm2 := hm.modLb m.x (fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length })
    exact RP.seq (RP.of hm2 (recoverFromQuorum_rp _ alive m.x))
      (RP.of_nr ((Mono.refl _).checkWaiting alive) (checkWaiting_nr _ alive))

/-! ## The system invariant -/

/-- Every pre-accept and validation of a replica is registered in its conflicts map
(`regCovers`, stated per event). -/
def RegInv (S : Sys C) : Prop :=
  ∀ p e x c, (p, e) ∈ S.evs → e.regOf = some (x, c) → Registered (S.rs p) x c

theorem RegInv.apply {S : Sys C} (hI : RegInv S) (i : Nat) {p : RState C × List (Out C)}
    (hk : RP (S.rs i) p) : RegInv (S.apply i p.1 p.2) := by
  intro q e x c he hr
  rcases mem_apply_evs.mp he with he0 | ⟨rfl, ho⟩
  · rw [apply_rs_eq]
    split
    · rename_i hqi; subst hqi; exact (hI _ e x c he0 hr).mono hk.1
    · exact hI q e x c he0 hr
  · simp only [apply_rs_eq, ↓reduceIte]
    exact hk.2 _ ho x c hr

theorem regInv_step {S S' : Sys C} (hI : RegInv S) (hs : Step S S') : RegInv S' := by
  cases hs with
  | propose i alive props _ _ _ => exact hI.apply i (hPropose_rp (S.rs i) alive props)
  | deliver fr to alive m rest _ _ =>
    have hI0 : RegInv ({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C) := hI
    refine hI0.apply to ?_
    show RP (S.rs to) (hMsg (S.rs to) alive m)
    cases m with
    | prepare pm => exact RP.of_nr ((Mono.refl _).hPrepare pm) (hPrepare_nr _ pm)
    | prepareReply pm => exact hPrepareReply_rp _ alive pm
    | preAccept pm => exact hPreAccept_rp _ pm
    | preAcceptReply pm =>
      exact RP.of_nr ((Mono.refl _).hPreAcceptReply alive pm) (hPreAcceptReply_nr _ alive pm)
    | accept am => exact RP.of_nr ((Mono.refl _).hAccept am) (hAccept_nr _ am)
    | acceptReply am =>
      exact RP.of_nr ((Mono.refl _).hAcceptReply alive am) (hAcceptReply_nr _ alive am)
    | commit am => exact RP.of_nr ((Mono.refl _).hCommit alive am) (hCommit_nr _ alive am)
    | validate am => exact hValidate_rp _ am
    | validateOK vm =>
      exact RP.of_nr ((Mono.refl _).hValidateOK alive vm) (hValidateOK_nr _ alive vm)
    | waiting w => exact RP.of_nr ((Mono.refl _).hWaiting alive w) (hWaiting_nr _ alive w)
  | lose fr to m rest _ => exact hI
  | recover i alive x _ _ _ =>
    exact hI.apply i (RP.of_nr ((Mono.refl _).hRecover alive x) (hRecover_nr _ alive x))
  | beLeader i _ =>
    intro q e x c he hr
    by_cases h : q = i
    · subst h; simp only [upd_same]; exact hI q e x c he hr
    · simp only [upd_other _ _ _ _ h]; exact hI q e x c he hr

theorem regInv_init (t : Bool) : RegInv (Sys.init (C := C) t) :=
  fun p e x c h => by simp [Sys.init] at h

theorem regInv_reachable : ∀ S : Sys C, Reachable S → RegInv S :=
  reachable_induction _ regInv_init (fun _ _ _ hI hs => regInv_step hI hs)

/-- **`regCovers`** (an `Inv` conjunct) holds of every reachable system. -/
theorem regCovers_reachable (S : Sys C) (hR : Reachable S) : regCovers S := by
  intro p x c s d h
  rcases h with ⟨v, b, he⟩ | ⟨b, inv, he⟩
  · exact regInv_reachable S hR p _ x c he rfl
  · exact regInv_reachable S hR p _ x c he rfl

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

/-
**A-chosen** (notes/epaxos-optimized-quorum-plan.md §11.2): `commitIssued x b v ⇒ fastCommitted x v ∨
∃ b₀ ≤ b, slowChosen x b₀ v`, Ack.lean's `AChosen`. Preserved by every step given Paxos safety of
the pre-state (`chosenSafe`, `fastSafe`): **`aChosen_step`**; with it, the final induction proves
`AChosen` of the post-state from the conjuncts of the pre-state.

Commit writers (per block, over `P : InstId → Int → Val C → Prop`, at the top the post-state's `Ch`):
- `hCommit` copies a Commit sent before (the induction hypothesis);
- the fast path logs `fastCommit x v` in the same outputs, at `x.q` (A-lb PA: the coordinator is
  `x.q`), so `fastCommitted` of the post-state (`COK`'s `FA`);
- `recoveryCommit` from a reply at ≥ COMMITTED (l. 53-54, 77): A-rok 1 makes its value committed at
  `vballot`, and `vballot ≤ ballot = β` (**`VB`**, below: a RecoverOK reports a `vbal` below the
  ballot it answers, Rok.lean's `NewSt` and A-bal's `vbal ≤ bal`); state `CSt`, carried by `RK`;
- `hAcceptReply` (l. 35-36), **`acc_chosen`**: the coordinator accepted `lb`'s value at `β`
  (A-lb ACCEPTED), `acceptOKs` distinct other repliers (A-lb counting) and the delivered one sent
  AcceptOKs at `β`; each accepted at `β` (A-ack, the value by A-one: `slowChosen x β`), or one
  committed `v''` at `b' ≤ β`, then the induction hypothesis on that commit and `CommitDom` of the
  pre-state (from `chosenSafe`, `fastSafe`, `AChosen`) give `v'' = lb`'s value.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.OriginInv
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.LbCnt

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

namespace AC

/-! ## A RecoverOK's `vballot` is at most its ballot (`VB`) -/

/-- Every RecoverOK (sent, or the recovering replica's own) reports `vballot ≤ ballot`. -/
def VB (S : Sys C) : Prop := ∀ m, recReply S m → m.vballot ≤ m.ballot

theorem vb_new {τ σ : RState C} (hB : BalSt τ) {e : PrepareReply C} (hn : NewSt τ σ e) :
    e.vballot ≤ e.ballot := by
  obtain ⟨-, -, r, hc, hlt, ⟨-, -, hvb, -⟩, -⟩ := hn
  have hr : r.vbal ≤ r.bal := by
    rcases hc with h | ⟨-, rfl⟩
    · exact (hB _ r h).1
    · simp [newInstanceDefault]
  rw [hvb]; omega

theorem vb_apply {S T : Sys C} (hI : VB S) (hTs : T.sent = S.sent) (hTe : T.evs = S.evs)
    (i : Nat) (σ : RState C) (os : List (Out C))
    (hk : ∀ o ∈ os, ∀ e, RepOut o e → e.vballot ≤ e.ballot) : VB (T.apply i σ os) := by
  intro m hm
  rcases hm with ⟨fr, to, h⟩ | ⟨p, h⟩
  · rcases mem_apply_sent.mp h with h | ⟨-, ho⟩
    · rw [hTs] at h; exact hI m (Or.inl ⟨fr, to, h⟩)
    · exact hk _ ho m (Or.inl ⟨to, rfl⟩)
  · rcases mem_apply_evs.mp h with h | ⟨-, ho⟩
    · rw [hTe] at h; exact hI m (Or.inr ⟨p, h⟩)
    · exact hk _ ho m (Or.inr rfl)

theorem vb_step {S S' : Sys C} (hR : Reachable S) (hI : VB S) (hs : Step S S') : VB S' := by
  have hN := namesInv_reachable S hR
  have hB := ballotInv_reachable S hR
  have hBl := balInv_reachable S hR
  have hRk := rokInv_reachable S hR
  have of_qkp : ∀ {i : Nat} {p : RState C × List (Out C)},
      QKP (fun e => (i, e) ∈ S.evs) (S.rs i) p →
      ∀ o ∈ p.2, ∀ e, RepOut o e → e.vballot ≤ e.ballot :=
    fun hk o ho e he => absurd he (norep (hk.2.2 o ho).2.2 e)
  have of_qkq : ∀ {i : Nat} {p : RState C × List (Out C)},
      QKQ (fun e => (i, e) ∈ S.evs) (S.rs i) p →
      ∀ o ∈ p.2, ∀ e, RepOut o e → e.vballot ≤ e.ballot :=
    fun hk o ho e he => vb_new (hBl.st _) ((hk.2 o ho).2.2 e he)
  cases hs with
  | propose i alive props hi _ _ =>
    refine vb_apply hI rfl rfl i _ _
      (of_qkp (hPropose_qk (hRk.st i) alive props (hN.low i _) (fun n hn => ?_)))
    rw [hN.id i] at hn ⊢
    cases hh : (S.rs i).inst ⟨i, n⟩ with
    | none => rfl
    | some r =>
      have := (hN.st i).1 _ r hh
      simp only [okName, ownerCrt] at this; omega
  | deliver fr to alive m rest _ hnet =>
    have hmem : (fr, to, m) ∈ S.sent := hB.net fr to m (by rw [hnet]; exact List.mem_cons_self ..)
    refine vb_apply (T := ({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C)) hI
      rfl rfl to _ _ ?_
    by_cases hp : ∃ pm, m = .prepare pm
    · obtain ⟨pm, rfl⟩ := hp
      exact of_qkq (hPrepare_qkq (hRk.st to) pm (hBl.prep fr to pm hmem))
    · exact of_qkp (hMsg_qk (hRk.st to) (hBl.st to) alive m (fun pm h => hp ⟨pm, h⟩))
  | lose fr to m rest _ => exact hI
  | recover i alive x _ _ _ =>
    exact vb_apply hI rfl rfl i _ _ (of_qkq (hRecover_qkq (hRk.st i) alive x))
  | beLeader i _ => exact hI

theorem vb_init (t : Bool) : VB (Sys.init (C := C) t) := by
  intro m hm
  rcases hm with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [Sys.init, evAt] at h

theorem vb_reachable : ∀ S : Sys C, Reachable S → VB S :=
  reachable_induction _ vb_init (fun _ _ hR hI hs => vb_step hR hI hs)

/-! ## Output and state predicates -/

/-- The value an output commits, with its ballot (`P x b v`), if any. -/
def COut (P : InstId → Int → Val C → Prop) : Out C → Prop
  | .ev (.committed x b v) => P x b v
  | .send _ (.commit m) => P m.x m.ballot ⟨m.command, m.seq, m.deps⟩
  | _ => True

def AllC (P : InstId → Int → Val C → Prop) (os : List (Out C)) : Prop := ∀ o ∈ os, COut P o

/-- `os` logs the fast commit of `v` for `x` at `x`'s owner `i`. -/
def FA (i : Nat) (os : List (Out C)) (x : InstId) (v : Val C) : Prop :=
  x.q = i ∧ Out.ev (Ev.fastCommit x v) ∈ os

/-- A block's outputs (of replica `i`): every commit is `P`, or fast-committed in the same
outputs. -/
def COK (P : InstId → Int → Val C → Prop) (i : Nat) (os : List (Out C)) : Prop :=
  AllC (fun x b v => P x b v ∨ FA i os x v) os

/-- A replica state: every reply at ≥ COMMITTED a bookkeeping holds has its value `P` at the
bookkeeping's ballot. -/
def CSt (P : InstId → Int → Val C → Prop) (σ : RState C) : Prop :=
  ∀ x r lb, σ.inst x = some r → r.lb = some lb → ∀ e ∈ lb.prepareReplies,
    stCOMMITTED ≤ e.status → P x lb.lastTriedBallot ⟨e.command, e.seq, e.deps⟩

section Basics

variable {P Q : InstId → Int → Val C → Prop} {i : Nat}

theorem COut.mono (h : ∀ x b v, P x b v → Q x b v) {o : Out C} (ho : COut P o) : COut Q o := by
  cases o with
  | send to m => cases m <;> first | exact h _ _ _ ho | trivial
  | repropose p => trivial
  | ev e => cases e <;> first | exact h _ _ _ ho | trivial

theorem AllC.nil : AllC P ([] : List (Out C)) := fun _ h => by cases h

theorem AllC.append {o1 o2 : List (Out C)} (h1 : AllC P o1) (h2 : AllC P o2) : AllC P (o1 ++ o2) :=
  fun o ho => (List.mem_append.mp ho).elim (h1 o) (h2 o)

theorem AllC.single {o : Out C} (h : COut P o) : AllC P [o] := fun o' ho => by
  rw [List.mem_singleton] at ho; subst ho; exact h

theorem allC_sendAll {to : List Nat} {m : Msg C} (h : ∀ q, COut P (.send q m)) :
    AllC P (sendAll to m) := fun o ho => by
  obtain ⟨q, _, rfl⟩ := mem_sendAll.mp ho; exact h q

theorem COK.nil : COK P i ([] : List (Out C)) := fun _ h => by cases h

theorem COK.append {o1 o2 : List (Out C)} (h1 : COK P i o1) (h2 : COK P i o2) :
    COK P i (o1 ++ o2) := by
  intro o ho
  rcases List.mem_append.mp ho with ho | ho
  · exact (h1 o ho).mono (fun x b v h =>
      Or.imp_right (fun ⟨h1, h2⟩ => ⟨h1, List.mem_append_left _ h2⟩) h)
  · exact (h2 o ho).mono (fun x b v h =>
      Or.imp_right (fun ⟨h1, h2⟩ => ⟨h1, List.mem_append_right _ h2⟩) h)

theorem cok_of_all {os : List (Out C)} (h : AllC P os) : COK P i os :=
  fun o ho => (h o ho).mono (fun _ _ _ h => Or.inl h)

theorem CSt.of_rk {τ σ : RState C} (hS : CSt P τ) (h : RK τ σ) : CSt P σ := by
  intro x r lb hr hl e he hs
  rcases h x r lb hr hl with ⟨h0, -⟩ | ⟨r0, lb0, hr0, hl0, hb, hp | ⟨m, hm, -⟩⟩
  · rw [h0] at he; cases he
  · rw [hp] at he; rw [hb]; exact hS x r0 lb0 hr0 hl0 e he hs
  · cases hm

theorem CSt.setInst {σ : RState C} (hS : CSt P σ) (x : InstId) (r' : InstRec C)
    (hr : ∀ lb, r'.lb = some lb → ∀ e ∈ lb.prepareReplies, stCOMMITTED ≤ e.status →
      P x lb.lastTriedBallot ⟨e.command, e.seq, e.deps⟩) : CSt P (σ.setInst x r') := by
  intro y r lb hy hl e he hs
  simp only [setInst_inst, upd_apply] at hy
  split at hy
  · rename_i hyx; subst hyx; cases hy; exact hr lb hl e he hs
  · exact hS y r lb hy hl e he hs

theorem CSt.modLb_app {σ : RState C} (hS : CSt P σ) {x : InstId} {r : InstRec C} {lb : LbRec C}
    (hr : σ.inst x = some r) (hl : r.lb = some lb) (m : PrepareReply C)
    (hm : stCOMMITTED ≤ m.status → P x lb.lastTriedBallot ⟨m.command, m.seq, m.deps⟩) :
    CSt P (modLb σ x (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] })) := by
  simp only [model.modLb, hr, hl]
  refine hS.setInst x _ (fun lb' hl' e he hs => ?_)
  simp only [Option.some.injEq] at hl'
  subst hl'
  rcases List.mem_append.mp he with he | he
  · exact hS x r lb hr hl e he hs
  · rw [List.mem_singleton] at he; subst he; exact hm hs

end Basics

/-! ## The building blocks -/

section Blocks

variable {P : InstId → Int → Val C → Prop} {i : Nat}

theorem committedHere_allc (τ : RState C) (x : InstId) : AllC P (committedHere τ x).2 := by
  unfold committedHere
  repeat' split
  all_goals first
    | exact AllC.nil
    | skip
  intro o ho
  simp only [List.mem_map] at ho
  obtain ⟨p, _, rfl⟩ := ho
  trivial

theorem recoveryAccept_allc (τ : RState C) (alive : Nat → Bool) (x : InstId) (cmds : List C)
    (seq : Int) (deps : List Int) (fv : Bool) :
    AllC P (recoveryAccept τ alive x cmds seq deps fv).2 := by
  unfold recoveryAccept
  split
  · split
    · dsimp only
      refine AllC.append (AllC.append (AllC.single trivial) ?_) (allC_sendAll (fun _ => trivial))
      split
      · exact AllC.single trivial
      · exact AllC.nil
    · exact AllC.nil
  · exact AllC.nil

theorem recoveryAccept_c (τ : RState C) (alive : Nat → Bool) (x : InstId) (cmds : List C)
    (seq : Int) (deps : List Int) (fv : Bool) :
    COK P i (recoveryAccept τ alive x cmds seq deps fv).2 :=
  cok_of_all (recoveryAccept_allc τ alive x cmds seq deps fv)

theorem recoveryCommit_c (τ : RState C) (alive : Nat → Bool) (x : InstId) (cmds : List C)
    (seq : Int) (deps : List Int)
    (hq : ∀ r lb, τ.inst x = some r → r.lb = some lb → P x lb.lastTriedBallot ⟨cmds, seq, deps⟩) :
    COK P i (recoveryCommit τ alive x cmds seq deps).2 := by
  unfold recoveryCommit
  split
  · next r hr =>
    split
    · next lb hlb =>
      dsimp only
      have h := hq r lb hr hlb
      exact cok_of_all (AllC.append (AllC.append (AllC.single h) (committedHere_allc _ _))
        (allC_sendAll (fun _ => h)))
    · exact COK.nil
  · exact COK.nil

theorem endWait_c {τ : RState C} (hS : CSt P τ) (alive : Nat → Bool) (x : InstId)
    {p : RState C × List (Out C)} (he : endWait τ alive x = some p) : COK P i p.2 := by
  unfold endWait at he
  dsimp only at he
  split at he
  · cases he
  next r hr =>
  split at he
  · cases he
  next lb hlb =>
  split at he
  · next e hfind =>
    have hmem : e ∈ lb.prepareReplies :=
      List.mem_of_mem_drop (List.mem_of_find?_eq_some hfind)
    split at he
    · next hc =>
      injection he with he; subst he
      refine recoveryCommit_c τ alive x _ _ _ (fun r1 lb1 h1 h2 => ?_)
      rw [hr] at h1; cases h1; rw [hlb] at h2; cases h2
      exact hS x r lb hr hlb e hmem hc
    split at he
    · injection he with he; subst he
      exact recoveryAccept_c τ alive x _ _ _ _
    · injection he with he; subst he
      exact recoveryAccept_c τ alive x _ _ _ _
  · split at he
    · injection he with he; subst he
      exact recoveryAccept_c τ alive x _ _ _ _
    split at he
    · injection he with he; subst he
      exact recoveryAccept_c τ alive x _ _ _ _
    split at he
    · injection he with he; subst he
      exact recoveryAccept_c τ alive x _ _ _ _
    · cases he

theorem checkWaitingPass_c {τ : RState C} (hS : CSt P τ) (alive : Nat → Bool) :
    COK P i (checkWaitingPass τ alive).2.1 := by
  unfold checkWaitingPass
  dsimp only
  have key := foldl_inv
    (fun acc : RState C × List (Out C) × List InstId × Bool => CSt P acc.1 ∧ COK P i acc.2.1)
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
    τ.waitingRecoveries (τ, [], [], false) ⟨hS, COK.nil⟩ ?_
  · exact key.2
  · intro acc iid _ hacc
    rcases acc with ⟨σ1, outs, still, pr⟩
    dsimp only at hacc ⊢
    split
    · exact hacc
    · split
      · exact hacc
      · rcases hr : recoveryLB σ1 iid _ with ⟨σ2, _ | lb'⟩
        · dsimp only
          exact ⟨hacc.1.of_rk (recoveryLB_rk (RKm.refl σ1) hr), hacc.2⟩
        · dsimp only
          have he2 := (recoveryLB_some hr).1
          subst he2
          rcases he : endWait σ2 alive iid with _ | ⟨σ3, o⟩
          · exact hacc
          · dsimp only
            have h3 := endWait_c (i := i) hacc.1 alive iid he
            exact ⟨hacc.1.of_rk ((endWait_rk (RKm.refl σ2) alive iid he).modLb_flags _ _
              (fun _ => ⟨rfl, rfl⟩)), hacc.2.append h3⟩

theorem checkWaitingN_c (alive : Nat → Bool) (k : Nat) {τ : RState C} (hS : CSt P τ) :
    COK P i (checkWaitingN alive k τ).2 := by
  induction k generalizing τ with
  | zero => exact COK.nil
  | succ k ih =>
    unfold checkWaitingN
    dsimp only
    have h1 := checkWaitingPass_c (i := i) hS alive
    have h2 : CSt P (checkWaitingPass τ alive).1 := hS.of_rk (checkWaitingPass_rk (RKm.refl τ) alive)
    split
    · exact h1.append (ih h2)
    · exact h1

theorem checkWaiting_c {τ : RState C} (hS : CSt P τ) (alive : Nat → Bool) :
    COK P i (checkWaiting τ alive).2 :=
  checkWaitingN_c alive _ hS

theorem validateHere_allc (τ : RState C) (x : InstId) (b : Int) (cmds : List C) (seq : Int)
    (deps : List Int) : AllC P (validateHere τ x b cmds seq deps).2.2 := by
  unfold validateHere
  dsimp only
  exact AllC.single trivial

theorem wait_tail_c {σ : RState C} (hS : CSt P σ) (x : InstId) (k : Int)
    (alive : Nat → Bool) (e : Ev C) (he : COut P (.ev e)) :
    COK P i ([.ev e] ++ ((List.range nR).filter (· ≠ (wK σ x k).id)).map
        (fun q => Out.send q (.waiting ⟨x, k⟩)) ++
      (checkWaiting { wK σ x k with waitingRecoveries := (wK σ x k).waitingRecoveries ++ [x] }
        alive).2) := by
  have hc := checkWaiting_c (i := i) (hS.of_rk ((wK_rk (RKm.refl σ) x k).waitingRecoveries
    ((wK σ x k).waitingRecoveries ++ [x]))) alive
  refine COK.append (cok_of_all (AllC.append (AllC.single he) ?_)) hc
  intro o ho
  simp only [List.mem_map] at ho
  obtain ⟨q, _, rfl⟩ := ho
  trivial

theorem hValidateOK_c {τ : RState C} (hS : CSt P τ) (alive : Nat → Bool) (m : ValidateOK) :
    COK P i (hValidateOK τ alive m).2 := by
  unfold hValidateOK
  dsimp only
  have h0 : RK τ (τ.bumpRecv m.ballot) := (RKm.refl τ).bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact COK.nil
  · obtain ⟨he, r, hrr, hlb, -, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hm := h0.modLb m.x (fun _ => { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv })
      (fun r0 lb0 h1 h2 => by
        rw [hrr] at h1; cases h1; rw [hlb] at h2; cases h2; exact ⟨rfl, rfl⟩)
    split
    · exact COK.nil
    split
    · exact COK.nil
    split
    · exact COK.nil
    have hm2 := hm.modLb_flags m.x (fun lb => { lb with validating := false }) (fun _ => ⟨rfl, rfl⟩)
    split
    · exact recoveryAccept_c _ alive m.x _ _ _ _
    split
    · exact recoveryAccept_c _ alive m.x _ _ _ _
    have hm3 := hm2.modLb_flags m.x (fun lb => { lb with waiting := true }) (fun _ => ⟨rfl, rfl⟩)
    exact wait_tail_c (hS.of_rk hm3) m.x _ alive _ trivial

theorem rfq_tail_c {σa : RState C} (hS : CSt P σa) (alive : Nat → Bool)
    (x : InstId) (b : Int) (cmd : List C) (seq : Int) (deps : List Int) (sends : List (Out C))
    (hs : AllC P sends) :
    COK P i ((validateHere σa x b cmd seq deps).2.2 ++ sends ++
        (hValidateOK (validateHere σa x b cmd seq deps).1 alive
          (validateHere σa x b cmd seq deps).2.1).2) :=
  COK.append (cok_of_all (AllC.append (validateHere_allc _ _ _ _ _ _) hs))
    (hValidateOK_c (hS.of_rk (validateHere_rk (RKm.refl σa) x b cmd seq deps)) alive _)

theorem recoverFromQuorum_c {τ : RState C} (hS : CSt P τ) (alive : Nat → Bool) (x : InstId) :
    COK P i (recoverFromQuorum τ alive x).2 := by
  unfold recoverFromQuorum
  rcases hl : (τ.inst x).bind (·.lb) with _ | lb0
  · exact COK.nil
  obtain ⟨r, hr, hrl⟩ := bind_lb_some hl
  dsimp only
  split
  · next e hf =>
    have hm := (List.mem_filter.mp (List.mem_of_find?_eq_some hf)).1
    have hp : e.status ≥ stCOMMITTED := by simpa using List.find?_some hf
    refine recoveryCommit_c τ alive x _ _ _ (fun r1 lb1 h1 h2 => ?_)
    rw [hr] at h1; cases h1; rw [hrl] at h2; cases h2
    exact hS x r lb0 hr hrl e (List.mem_of_mem_take hm) hp
  split
  · exact recoveryAccept_c τ alive x _ _ _ _
  split
  · exact recoveryAccept_c τ alive x _ _ _ _
  split
  · exact recoveryAccept_c τ alive x _ _ _ _
  split
  · exact recoveryAccept_c τ alive x _ _ _ _
  refine rfq_tail_c (hS.of_rk ((RKm.refl τ).modLb x _ ?hf)) alive x _ _ _ _ _ ?hs
  case hf =>
    intro r1 lb1 h1 h2
    rw [hr] at h1; cases h1; rw [hrl] at h2; cases h2
    exact ⟨rfl, rfl⟩
  case hs =>
    intro o ho
    simp only [List.mem_map] at ho
    obtain ⟨e, _, rfl⟩ := ho
    trivial

theorem hPrepareReply_c {τ : RState C} (hS : CSt P τ) (alive : Nat → Bool)
    (m : PrepareReply C)
    (hm : stCOMMITTED ≤ m.status → P m.x m.ballot ⟨m.command, m.seq, m.deps⟩) :
    COK P i (hPrepareReply τ alive m).2 := by
  unfold hPrepareReply
  dsimp only
  have h0 : CSt P (τ.bumpRecv m.ballot) := hS.of_rk ((RKm.refl τ).bumpRecv m.ballot)
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact COK.nil
  · obtain ⟨he, r, hrr, hlb, hb, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hm1 := h0.modLb_app hrr hlb m (by rw [hb]; exact hm)
    split
    · exact COK.nil
    split
    · exact COK.nil
    split
    · exact checkWaiting_c hm1 alive
    split
    · exact COK.nil
    have hm2 := hm1.of_rk ((RKm.refl _).modLb_flags m.x
      (fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length })
      (fun _ => ⟨rfl, rfl⟩))
    exact COK.append (recoverFromQuorum_c hm2 alive m.x)
      (checkWaiting_c (hm2.of_rk (recoverFromQuorum_rk (RKm.refl _) alive m.x)) alive)

theorem hPrepare_c (τ : RState C) (m : Prepare) : COK P i (hPrepare τ m).2 := by
  unfold hPrepare
  dsimp only
  split
  · exact COK.nil
  · exact cok_of_all (AllC.single trivial)

theorem hRecover_c (τ : RState C) (alive : Nat → Bool) (x : InstId) :
    COK P i (hRecover τ alive x).2 := by
  refine cok_of_all ?_
  unfold hRecover
  repeat' split
  all_goals first
    | exact AllC.nil
    | exact AllC.append (AllC.single trivial) (allC_sendAll (fun _ => trivial))

theorem hPreAccept_c (τ : RState C) (m : PreAccept C) : COK P i (hPreAccept τ m).2 := by
  unfold hPreAccept
  dsimp only
  split
  · exact COK.nil
  · refine cok_of_all (fun o ho => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> trivial

theorem hValidate_c (τ : RState C) (m : Accept C) : COK P i (hValidate τ m).2 := by
  unfold hValidate
  dsimp only
  split
  · exact COK.nil
  · exact cok_of_all (AllC.append (validateHere_allc _ _ _ _ _ _) (AllC.single trivial))

theorem hPropose_c (τ : RState C) (alive : Nat → Bool) (props : List (Proposal C)) :
    COK P i (hPropose τ alive props).2 := by
  unfold hPropose
  split
  · exact COK.nil
  · unfold startPhase1
    dsimp only
    exact cok_of_all (AllC.append (AllC.single trivial) (allC_sendAll (fun _ => trivial)))

theorem hWaiting_c {τ : RState C} (hS : CSt P τ) (alive : Nat → Bool) (m : Waiting) :
    COK P i (hWaiting τ alive m).2 := by
  unfold hWaiting
  dsimp only
  split
  · exact COK.nil
  · have h1 : RK τ (getOrDefault τ m.x).1 := (RKm.refl τ).getOrDefault m.x
    have h2 := Mono.getOrDefault_snd_eq τ m.x
    have h3 : RK τ (if m.k > (getOrDefault τ m.x).2.waitingK then
        (getOrDefault τ m.x).1.setInst m.x { (getOrDefault τ m.x).2 with waitingK := m.k }
        else (getOrDefault τ m.x).1) := by
      split
      · exact h1.setInst_keep h2 _ rfl
      · exact h1
    exact checkWaiting_c (hS.of_rk h3) alive

theorem hCommit_c {τ : RState C} (hS : CSt P τ) (alive : Nat → Bool)
    (m : Accept C) (hm : P m.x m.ballot ⟨m.command, m.seq, m.deps⟩) :
    COK P i (hCommit τ alive m).2 := by
  unfold hCommit
  dsimp only
  have h0 : RK τ (getOrDefault ((τ.bumpCrt m.x.q m.x.i).bumpRecv m.ballot) m.x).1 :=
    (((RKm.refl τ).bumpCrt _ _).bumpRecv _).getOrDefault m.x
  have hg := Mono.getOrDefault_snd_eq ((τ.bumpCrt m.x.q m.x.i).bumpRecv m.ballot) m.x
  split
  · exact COK.nil
  · split
    · exact COK.nil
    · refine COK.append (COK.append (cok_of_all (AllC.single hm))
        (cok_of_all (committedHere_allc _ _))) (checkWaiting_c (hS.of_rk ?rk) alive)
      exact committedHere_rk ((h0.setInst_keep hg _ (by rfl)).updateConflicts _ _ _) _

theorem hAccept_c (τ : RState C) (m : Accept C) : COK P i (hAccept τ m).2 := by
  unfold hAccept
  dsimp only
  split
  · exact COK.nil
  · split
    · exact cok_of_all (AllC.append AllC.nil (AllC.single trivial))
    · exact cok_of_all (AllC.append (AllC.single trivial) (AllC.single trivial))

theorem hAcceptReply_c {τ : RState C} (hS : CSt P τ) (alive : Nat → Bool) (m : AcceptReply)
    (hacc : ∀ r lb, τ.inst m.x = some r → r.lb = some lb → lb.status = stACCEPTED →
      r.status < stCOMMITTED → r.bal ≤ lb.lastTriedBallot → lb.lastTriedBallot = m.ballot →
      slowQuorum ≤ lb.acceptOKs + 1 + 1 →
      P m.x r.vbal ⟨r.cmds.getD [], r.seq, r.deps⟩ ∧
        P m.x lb.ballot ⟨lb.cmds.getD [], lb.seq, lb.deps⟩) :
    COK P i (hAcceptReply τ alive m).2 := by
  unfold hAcceptReply
  split
  · exact COK.nil
  · next r hr =>
    split
    · exact COK.nil
    · next lb hlb =>
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have h0 : RK τ (τ.bumpRecv m.ballot) := (RKm.refl τ).bumpRecv m.ballot
      dsimp only
      split
      · exact COK.nil
      next hg1 =>
      split
      · exact COK.nil
      next hg2 =>
      split
      · exact COK.nil
      next hg3 =>
      split
      · next hg4 =>
        have hs : lb.status = stACCEPTED := Decidable.of_not_not (fun h => hg1 (Or.inl h))
        have hc : r.status < stCOMMITTED := Nat.not_le.mp (fun h => hg1 (Or.inr h))
        have hb : r.bal ≤ lb.lastTriedBallot := Int.not_lt.mp hg2
        obtain ⟨hp1, hp2⟩ := hacc r lb hr hlb hs hc hb (Decidable.of_not_not hg3) hg4
        refine COK.append (COK.append (COK.append (cok_of_all (AllC.single hp1))
          (cok_of_all (committedHere_allc _ _))) (cok_of_all (allC_sendAll (fun _ => hp2))))
          (checkWaiting_c (hS.of_rk ?rk) alive)
        exact committedHere_rk (h0.setInst_lb hr' hlb _ _ (by rfl) (by rfl) (by rfl)) _
      · exact COK.nil

theorem hPreAcceptReply_c {τ : RState C} (hS : CSt P τ) (alive : Nat → Bool)
    (m : PreAcceptReply) (hfq : ∀ v, FastCase τ m m.x v → m.x.q = i) :
    COK P i (hPreAcceptReply τ alive m).2 := by
  unfold hPreAcceptReply
  split
  · exact COK.nil
  · next r hr =>
    split
    · exact COK.nil
    · next lb hlb =>
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have h0 : RK τ (τ.bumpRecv m.ballot) := (RKm.refl τ).bumpRecv m.ballot
      dsimp only
      split
      · exact COK.nil
      split
      · exact COK.nil
      split
      · exact COK.nil
      rename_i hg3
      split
      · exact COK.nil
      rename_i hg4
      split
      · exact COK.nil
      rename_i hg5
      have hpaR : isPreAccepted r.status = true := by
        revert hg3; cases isPreAccepted r.status <;> simp
      split
      · rename_i hg6
        obtain ⟨hae, hok⟩ := hg6
        simp only [Bool.and_eq_true, beq_iff_eq, sameDeps] at hae
        obtain ⟨he0, hs1, hd1⟩ := hae
        have hq : m.x.q = i :=
          hfq _ ⟨rfl, r, lb, hr, hlb, hpaR, pa_of_ne hg5, Decidable.of_not_not hg4, he0, hs1, hd1,
            hok, rfl⟩
        intro o ho
        rcases List.mem_append.mp ho with ho1 | ho1
        · rcases List.mem_append.mp ho1 with ho2 | ho2
          · rcases List.mem_append.mp ho2 with ho3 | ho3
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho3
              rcases ho3 with rfl | rfl
              · exact Or.inr ⟨hq, by simp⟩
              · trivial
            · exact committedHere_allc _ _ o ho3
          · refine (checkWaiting_c (P := P) (i := i) (hS.of_rk ?rk) alive o ho2).mono
              (fun x b v h => Or.imp_right (fun ⟨h1, h2⟩ =>
                ⟨h1, List.mem_append_left _ (List.mem_append_right _ h2)⟩) h)
            exact committedHere_rk (h0.setInst_lb hr' hlb _ _ (by rfl) (by rfl) (by rfl)) _
        · obtain ⟨q, _, rfl⟩ := mem_sendAll.mp ho1
          exact Or.inr ⟨hq, by simp⟩
      split
      · exact cok_of_all (AllC.append (AllC.single trivial) (allC_sendAll (fun _ => trivial)))
      · exact COK.nil

end Blocks

/-! ## The step -/

/-- A-chosen's conclusion for a commit of `v` for `x` at `b`. -/
def Ch (S : Sys C) (x : InstId) (b : Int) (v : Val C) : Prop :=
  fastCommitted S x v ∨ ∃ b0, b0 ≤ b ∧ slowChosen S x b0 v

theorem Ch.mono {S S' : Sys C} {x : InstId} {b : Int} {v : Val C} (h : Ch S x b v)
    (he : ∀ a ∈ S.evs, a ∈ S'.evs) : Ch S' x b v := by
  rcases h with h | ⟨b0, hb0, Q, h1, h2, h3⟩
  · exact Or.inl (he _ h)
  · exact Or.inr ⟨b0, hb0, Q, h1, h2, fun p hp => he _ (h3 p hp)⟩

theorem Ch.le {S : Sys C} {x : InstId} {b b' : Int} {v : Val C} (h : Ch S x b v) (hb : b ≤ b') :
    Ch S x b' v := by
  rcases h with h | ⟨b0, hb0, hs⟩
  · exact Or.inl h
  · exact Or.inr ⟨b0, Int.le_trans hb0 hb, hs⟩

theorem ch_apply {S T : Sys C} (hI : AChosen S) (hTs : T.sent = S.sent)
    (hTe : T.evs = S.evs) (i : Nat) (σ : RState C) (os : List (Out C))
    (hk : COK (Ch (T.apply i σ os)) i os) : AChosen (T.apply i σ os) := by
  have lift : ∀ a ∈ S.evs, a ∈ (T.apply i σ os).evs := fun a h => by
    simp only [Sys.apply_evs]; exact List.mem_append_left _ (hTe ▸ h)
  have hnew : ∀ x b v, (Ch (T.apply i σ os) x b v ∨ FA i os x v) → Ch (T.apply i σ os) x b v := by
    intro x b v h
    rcases h with h | ⟨hq, ho⟩
    · exact h
    · exact Or.inl (mem_apply_evs.mpr (Or.inr ⟨hq, ho⟩))
  intro x b v h
  rcases h with ⟨l, fr, to, hm⟩ | ⟨p, he⟩
  · rcases mem_apply_sent.mp hm with hm | ⟨-, ho⟩
    · rw [hTs] at hm
      exact Ch.mono (hI x b v (Or.inl ⟨l, fr, to, hm⟩)) lift
    · exact hnew x b v (hk _ ho)
  · rcases mem_apply_evs.mp he with he | ⟨-, ho⟩
    · rw [hTe] at he
      exact Ch.mono (hI x b v (Or.inr ⟨p, he⟩)) lift
    · exact hnew x b v (hk _ ho)

/-- The replies the replicas hold at the step's start: A-rok 1, `VB` and the induction
hypothesis. -/
theorem cst_pre {S S' : Sys C} (hR : Reachable S) (hI : AChosen S)
    (lift : ∀ a ∈ S.evs, a ∈ S'.evs) (i : Nat) : CSt (Ch S') (S.rs i) := by
  intro x r lb hr hl e hem hs
  obtain ⟨h1, -⟩ := (repInv_reachable S hR).st i x r lb hr hl
  obtain ⟨hx, hb, hprov⟩ := h1 e hem
  have hrec : recReply S e := by
    rcases hprov with ⟨-, h⟩ | h
    · exact Or.inr ⟨i, h⟩
    · exact Or.inl ⟨_, _, h⟩
  have h2 := (rok_reachable S hR e hrec).2.1 hs
  rw [hx] at h2
  rw [← hb]
  exact (Ch.mono (hI x _ _ h2) lift).le (vb_reachable S hR e hrec)

/-- **The slow commit** (`hAcceptReply`, l. 35-36): the coordinator's ACCEPTED bookkeeping with
`acceptOKs + 1` other AcceptOKs at `β` (the delivered `a` the last) is slow-chosen at `β`, or
its value was committed earlier and is then chosen there. -/
theorem acc_chosen {S : Sys C} (hR : Reachable S) (hI : AChosen S) (hc : chosenSafe S)
    (hf : fastSafe S) {fr to : Nat} {a : AcceptReply} (hhead : Msg.acceptReply a ∈ S.net fr to)
    {r : InstRec C} {lb : LbRec C} (hr : (S.rs to).inst a.x = some r) (hl : r.lb = some lb)
    (hs : lb.status = stACCEPTED) (hb : lb.lastTriedBallot = a.ballot)
    (hq : slowQuorum ≤ lb.acceptOKs + 1 + 1) :
    Ch S a.x lb.lastTriedBallot ⟨lb.cmds.getD [], lb.seq, lb.deps⟩ := by
  obtain ⟨-, hev, -⟩ := lbAcc_reachable S hR to a.x r lb hr hl hs
  obtain ⟨L, hlen, hnd, hL⟩ := lbAccCount_reachable S hR to a.x r lb hr hl hs
  have hsentA : (fr, to, Msg.acceptReply a) ∈ S.sent := (ballotInv_reachable S hR).net fr to _ hhead
  have hfrto : fr ≠ to := (no_self_sends S hR _ _ _ hsentA).1
  have hfrL : fr ∉ L := by
    intro hm
    have h0 := (hL fr hm).2.2
    have h1 : 0 < (S.net fr to).countP (LbCnt.isAOK a.x lb.lastTriedBallot) :=
      List.countP_pos_iff.mpr ⟨_, hhead, by simp [LbCnt.isAOK, hb]⟩
    omega
  have hsent : ∀ p ∈ fr :: L, (p, to, Msg.acceptReply ⟨a.x, lb.lastTriedBallot⟩) ∈ S.sent := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [hb]; exact hsentA
    · exact (hL p hp).2.1
  rcases Classical.em (∃ p ∈ fr :: L, ∃ b' v'', b' ≤ lb.lastTriedBallot ∧
      evAt S p (.committed a.x b' v'')) with ⟨p, -, b', v'', hle, hcm⟩ | hno
  · have hci : commitIssued S a.x b' v'' := Or.inr ⟨p, hcm⟩
    have heq := commitDom_of hc hf hI a.x b' lb.lastTriedBallot v'' _ hci hle (Or.inr ⟨to, hev⟩)
    rw [heq]
    exact Ch.le (hI a.x b' v'' hci) hle
  · right
    refine ⟨lb.lastTriedBallot, Int.le_refl _, to :: fr :: L, ?_, ?_, fun p hp => ?_⟩
    · refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨hfrL, hnd⟩⟩
      rcases List.mem_cons.mp hm with h | h
      · exact hfrto h.symm
      · exact (hL to h).1 rfl
    · simp only [List.length_cons, hlen]; omega
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact hev
      · rcases ackWeak_reachable S hR p to a.x lb.lastTriedBallot (hsent p hp) with
          ⟨v', hv'⟩ | ⟨b', v'', hle, hcm⟩
        · have := acceptIssued_unique S hR a.x _ _ _ (Or.inr ⟨p, hv'⟩) (Or.inr ⟨to, hev⟩)
          rw [this] at hv'; exact hv'
        · exact absurd ⟨p, hp, b', v'', hle, hcm⟩ hno

theorem ch_step {S S' : Sys C} (hR : Reachable S) (hI : AChosen S) (hc : chosenSafe S)
    (hf : fastSafe S) (hs : Step S S') : AChosen S' := by
  have hG := hs.grows
  have lift : ∀ a ∈ S.evs, a ∈ S'.evs := fun a h => hG.evs.subset h
  have hpre : ∀ x b v, commitIssued S x b v → Ch S' x b v :=
    fun x b v h => Ch.mono (hI x b v h) lift
  have hZ : ∀ j, CSt (Ch S') (S.rs j) := cst_pre hR hI lift
  cases hs with
  | propose i alive props _ _ _ => exact ch_apply hI rfl rfl i _ _ (hPropose_c _ alive props)
  | deliver fr to alive m rest _ hnet =>
    have hhead : m ∈ S.net fr to := by rw [hnet]; exact List.mem_cons_self ..
    have hmem : (fr, to, m) ∈ S.sent := (ballotInv_reachable S hR).net fr to m hhead
    refine ch_apply (T := ({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C)) hI
      rfl rfl to _ _ ?_
    show COK _ to (hMsg (S.rs to) alive m).2
    cases m with
    | prepare pm => exact hPrepare_c _ pm
    | prepareReply pm =>
      refine hPrepareReply_c (hZ to) alive pm (fun hst => ?_)
      have hrec : recReply S pm := Or.inl ⟨fr, to, hmem⟩
      exact (hpre _ _ _ ((rok_reachable S hR pm hrec).2.1 hst)).le (vb_reachable S hR pm hrec)
    | preAccept pm => exact hPreAccept_c _ pm
    | preAcceptReply pm =>
      refine hPreAcceptReply_c (hZ to) alive pm (fun v hfc => ?_)
      obtain ⟨-, r, lb, hr, hl, -, hpaL, -⟩ := hfc
      exact (lbPA_reachable S hR to pm.x r lb hr hl hpaL).2.1
    | accept am => exact hAccept_c _ am
    | acceptReply am =>
      refine hAcceptReply_c (hZ to) alive am (fun r lb hr hl hst hcm hbal hb hq => ?_)
      obtain ⟨hball, -, hrec⟩ := lbAcc_reachable S hR to am.x r lb hr hl hst
      obtain ⟨hvb, hv⟩ := hrec hbal hcm
      have h := Ch.mono (acc_chosen hR hI hc hf hhead hr hl hst hb hq) lift
      refine ⟨?_, ?_⟩
      · rw [hvb]
        show Ch _ am.x _ (valOf r)
        rw [hv]; exact h
      · rw [hball]; exact h
    | commit am =>
      exact hCommit_c (hZ to) alive am (hpre _ _ _ (Or.inl ⟨am.leaderId, fr, to, hmem⟩))
    | validate am => exact hValidate_c _ am
    | validateOK vm => exact hValidateOK_c (hZ to) alive vm
    | waiting w => exact hWaiting_c (hZ to) alive w
  | lose fr to m rest _ => exact hI
  | recover i alive x _ _ _ => exact ch_apply hI rfl rfl i _ _ (hRecover_c _ alive x)
  | beLeader i _ => exact hI

theorem ch_init (t : Bool) : AChosen (Sys.init (C := C) t) := by
  intro x b v h
  rcases h with ⟨l, fr, to, hm⟩ | ⟨p, he⟩
  · simp [Sys.init] at hm
  · simp [Sys.init, evAt] at he

end AC

open AC in
/-- **A-chosen is preserved** (plan §11.2) by every step of a reachable system that is Paxos-safe
(`chosenSafe`, `fastSafe`): a commit's value was fast-committed, or slow-chosen at a ballot at most
the commit's. -/
theorem aChosen_step {S S' : Sys C} (hR : Reachable S) (hI : AChosen S) (hc : chosenSafe S)
    (hf : fastSafe S) (hs : Step S S') : AChosen S' :=
  ch_step hR hI hc hf hs

open AC in
theorem aChosen_init (t : Bool) : AChosen (Sys.init (C := C) t) := ch_init t

open AC in
/-- **A RecoverOK reports `vballot ≤ ballot`** (a promise is above the replier's `vbal`). -/
theorem recReply_vballot_le (S : Sys C) (hR : Reachable S) (m : PrepareReply C)
    (hm : recReply S m) : m.vballot ≤ m.ballot :=
  vb_reachable S hR m hm

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

/-
A-lb, the ACCEPTED phase's counting (notes/epaxos-optimized-quorum-plan.md §11.2): an ACCEPTED
bookkeeping of `x` at `l` at ballot `β` counts `acceptOKs` distinct repliers `p ≠ l`, each of which sent
`l` an AcceptOK `(x, β)`, delivered (none left in `net p l`).

Per handler, `AK τ σ`: every ACCEPTED bookkeeping of `σ` has `acceptOKs = 0` (a new acceptance: the slow
path, `recoveryAccept`) or was an ACCEPTED one of `τ`'s with the same ballot and count; `hAcceptReply`
apart (`hAcceptReply_cnt`: its `m` counted). The building blocks are `LbAcc.lean`'s, with the value
replaced by the count. `AccCnt`: a list `L` of `acceptOKs` distinct repliers, each with fewer
AcceptOKs `(x, β)` in its stream to `l` than it sent (one was consumed). A replier sends at most one
(`aok_le_one`, from `LbNet.lean`'s `AokTok` and `AccOnce`, and One's `Held`: `l` sent no Accept for
`x` above `β`), so a counted one has none left, and a newly counted one is not in `L`.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.LbNet

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

namespace LbCnt

/-- The ballot and the count kept. -/
def AF (lb lb0 : LbRec C) : Prop :=
  lb.lastTriedBallot = lb0.lastTriedBallot ∧ lb.acceptOKs = lb0.acceptOKs

theorem af_refl (lb : LbRec C) : AF lb lb := ⟨rfl, rfl⟩

theorem AF.trans {a b c : LbRec C} (h : AF a b) (h' : AF b c) : AF a c :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

/-- Every ACCEPTED bookkeeping of `σ` counts nothing yet, or was an ACCEPTED one of `τ`'s with the
same ballot and count. -/
def AK (τ σ : RState C) : Prop :=
  ∀ x r lb, σ.inst x = some r → r.lb = some lb → lb.status = stACCEPTED →
    lb.acceptOKs = 0 ∨
      ∃ r0 lb0, τ.inst x = some r0 ∧ r0.lb = some lb0 ∧ lb0.status = stACCEPTED ∧ AF lb lb0

/-- `AK` on a handler's result (its outputs do not matter). -/
def AKP (τ : RState C) (p : RState C × List (Out C)) : Prop := AK τ p.1

theorem comm_ne_acc : stCOMMITTED ≠ stACCEPTED := by decide
theorem none_ne_acc : stNONE ≠ stACCEPTED := by decide
theorem pa_ne_acc : stPREACCEPTED ≠ stACCEPTED := by decide

namespace AK

variable {τ σ υ : RState C}

theorem refl (σ : RState C) : AK σ σ := fun _ r lb hr hl hs => Or.inr ⟨r, lb, hr, hl, hs, af_refl lb⟩

theorem trans (h : AK τ σ) (h' : AK σ υ) : AK τ υ := by
  intro x r lb hr hl hs
  rcases h' x r lb hr hl hs with hz | ⟨r1, lb1, hr1, hl1, hs1, hf1⟩
  · exact Or.inl hz
  · rcases h x r1 lb1 hr1 hl1 hs1 with hz | ⟨r0, lb0, hr0, hl0, hs0, hf0⟩
    · exact Or.inl (hf1.2.trans hz)
    · exact Or.inr ⟨r0, lb0, hr0, hl0, hs0, hf1.trans hf0⟩

theorem of_inst (h : AK τ σ) {σ' : RState C} (he : σ'.inst = σ.inst) : AK τ σ' := by
  intro x r lb hr hl hs; rw [he] at hr; exact h x r lb hr hl hs

theorem bumpRecv (h : AK τ σ) (b : Int) : AK τ (σ.bumpRecv b) := h.of_inst (by simp)
theorem bumpCrt (h : AK τ σ) (q : Nat) (n : Int) : AK τ (σ.bumpCrt q n) := h.of_inst (by simp)
theorem updateConflicts (h : AK τ σ) (cmds : List C) (x : InstId) (seq : Int) :
    AK τ (model.updateConflicts σ cmds x seq) := h.of_inst rfl
theorem waitingRecoveries (h : AK τ σ) (l : List InstId) :
    AK τ { σ with waitingRecoveries := l } := h.of_inst rfl
theorem crtSet (h : AK τ σ) (f : Nat → Int) : AK τ { σ with crtInstance := f } := h.of_inst rfl

theorem setInst (h : AK τ σ) (x : InstId) (r' : InstRec C)
    (hr : ∀ lb', r'.lb = some lb' → lb'.status = stACCEPTED → lb'.acceptOKs = 0 ∨
      ∃ r0 lb0, σ.inst x = some r0 ∧ r0.lb = some lb0 ∧ lb0.status = stACCEPTED ∧ AF lb' lb0) :
    AK τ (σ.setInst x r') := by
  refine AK.trans h (fun y r lb hy hl hs => ?_)
  by_cases hyx : y = x
  · subst hyx
    simp only [setInst_inst, upd_same, Option.some.injEq] at hy
    subst hy
    exact hr lb hl hs
  · simp only [setInst_inst, upd_other _ _ _ _ hyx] at hy
    exact Or.inr ⟨r, lb, hy, hl, hs, af_refl lb⟩

theorem setInst_na (h : AK τ σ) (x : InstId) (r' : InstRec C)
    (hr : ∀ lb', r'.lb = some lb' → lb'.status ≠ stACCEPTED) : AK τ (σ.setInst x r') :=
  h.setInst x r' (fun lb' h1 h2 => absurd h2 (hr lb' h1))

theorem setInst_zero (h : AK τ σ) (x : InstId) (r' : InstRec C)
    (hr : ∀ lb', r'.lb = some lb' → lb'.status = stACCEPTED → lb'.acceptOKs = 0) :
    AK τ (σ.setInst x r') :=
  h.setInst x r' (fun lb' h1 h2 => Or.inl (hr lb' h1 h2))

theorem setInst_lb (h : AK τ σ) {x : InstId} {r0 : InstRec C} {lb0 : LbRec C}
    (hx : σ.inst x = some r0) (hl0 : r0.lb = some lb0) (r' : InstRec C) (lb' : LbRec C)
    (hl : r'.lb = some lb') (hs : lb'.status = lb0.status)
    (hb : lb'.lastTriedBallot = lb0.lastTriedBallot) (hk : lb'.acceptOKs = lb0.acceptOKs) :
    AK τ (σ.setInst x r') :=
  h.setInst x r' (fun lb2 e2 hs2 => by
    rw [hl] at e2; cases e2
    exact Or.inr ⟨r0, lb0, hx, hl0, hs.symm.trans hs2, hb, hk⟩)

theorem setInst_keep (h : AK τ σ) {x : InstId} {r0 : InstRec C}
    (hx : σ.inst x = some r0) (r' : InstRec C) (hl : r'.lb = r0.lb) : AK τ (σ.setInst x r') :=
  h.setInst x r' (fun lb2 e2 hs2 => Or.inr ⟨r0, lb2, hx, hl ▸ e2, hs2, af_refl _⟩)

theorem getOrDefault (h : AK τ σ) (x : InstId) : AK τ (model.getOrDefault σ x).1 := by
  unfold model.getOrDefault
  split
  · exact h
  · exact h.setInst_na _ _ (fun lb h' => by simp [newInstanceDefault] at h')

theorem modLb (h : AK τ σ) (x : InstId) (f : LbRec C → LbRec C)
    (hf : ∀ r lb, σ.inst x = some r → r.lb = some lb → (f lb).status = lb.status ∧ AF (f lb) lb) :
    AK τ (model.modLb σ x f) := by
  unfold model.modLb
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      obtain ⟨h1, h2, h3⟩ := hf r lb hr hlb
      exact h.setInst_lb hr hlb _ _ rfl h1 h2 h3
    · exact h
  · exact h

theorem modLb_flags (h : AK τ σ) (x : InstId) (f : LbRec C → LbRec C)
    (hf : ∀ lb, (f lb).status = lb.status ∧ AF (f lb) lb) : AK τ (model.modLb σ x f) :=
  h.modLb x f (fun _ lb _ _ => hf lb)

theorem modLb_na (h : AK τ σ) (x : InstId) (f : LbRec C → LbRec C)
    (hf : ∀ r lb, σ.inst x = some r → r.lb = some lb → (f lb).status ≠ stACCEPTED) :
    AK τ (model.modLb σ x f) := by
  unfold model.modLb
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      exact h.setInst_na _ _ (fun lb' h' => by
        simp only [Option.some.injEq] at h'; subst h'; exact hf r lb hr hlb)
    · exact h
  · exact h

end AK

namespace AKP

variable {τ σ : RState C}

theorem ofK (h : AK τ σ) {os : List (Out C)} : AKP τ (σ, os) := h

theorem of (h : AK τ σ) {p : RState C × List (Out C)} (hk : AKP σ p) : AKP τ p := AK.trans h hk

theorem post {σ' : RState C} {os : List (Out C)} (h : AKP τ (σ, os)) (h' : AK σ σ') :
    AKP τ (σ', os) := AK.trans h h'

theorem seq {σ1 σ2 : RState C} {o1 o2 : List (Out C)} (h1 : AKP τ (σ1, o1))
    (h2 : AKP σ1 (σ2, o2)) : AKP τ (σ2, o1 ++ o2) := AK.trans h1 h2

theorem chain {σ1 : RState C} (hS : AK τ σ1) {p : RState C × List (Out C)}
    (hp : AKP σ1 p) {os : List (Out C)} (_hos : ∀ o ∈ p.2, o ∈ os) : AKP τ (p.1, os) :=
  AK.trans hS hp

theorem of_inst {σ' : RState C} {os : List (Out C)} (h : AKP τ (σ, os))
    (he : σ'.inst = σ.inst) : AKP τ (σ', os) := AK.of_inst h he

theorem bumpCrt {os : List (Out C)} (h : AKP τ (σ, os)) (q : Nat) (n : Int) :
    AKP τ (σ.bumpCrt q n, os) := h.of_inst (by simp)
theorem updateConflicts {os : List (Out C)} (h : AKP τ (σ, os)) (cmds : List C) (x : InstId)
    (seq : Int) : AKP τ (model.updateConflicts σ cmds x seq, os) := h.of_inst rfl

theorem setInst_zero (h : AK τ σ) (x : InstId) (r' : InstRec C) {os : List (Out C)}
    (hr : ∀ lb', r'.lb = some lb' → lb'.status = stACCEPTED → lb'.acceptOKs = 0) :
    AKP τ (σ.setInst x r', os) := AK.setInst_zero h x r' hr

end AKP

/-! ## The building blocks -/

theorem committedHere_ak (τ : RState C) (x : InstId) : AKP τ (committedHere τ x) := by
  unfold committedHere
  repeat' split
  all_goals first
    | exact AKP.ofK (AK.refl τ)
    | skip
  rename_i r hr _ _ lb hlb _ ps _
  exact AKP.ofK ((AK.refl τ).setInst_lb hr hlb _ _ (by rfl) (by rfl) (by rfl) (by rfl))

theorem recoveryAccept_ak (τ : RState C) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) (fv : Bool) :
    AKP τ (recoveryAccept τ alive x cmds seq deps fv) := by
  unfold recoveryAccept
  split
  · split
    · dsimp only
      refine ((AKP.setInst_zero (AK.refl τ) _ _ ?hev).bumpCrt _ _).updateConflicts _ _ _
      case hev =>
        intro lb' h' _
        simp only [Option.some.injEq] at h'; subst h'; rfl
    · exact AKP.ofK (AK.refl τ)
  · exact AKP.ofK (AK.refl τ)

/-- `recoveryCommit`'s tail, from the state `σ1` after its write. -/
theorem rc_tail_ak {τ σ1 : RState C} (hS : AK τ σ1) (x : InstId)
    (alive : Nat → Bool) (e : Ev C) (lb : LbRec C) :
    AKP τ ((committedHere σ1 x).1,
      [.ev e] ++ (committedHere σ1 x).2 ++ bcastCommitOf (committedHere σ1 x).1 alive x lb) :=
  AKP.chain hS (committedHere_ak σ1 x)
    (fun _ ho => List.mem_append_left _ (List.mem_append_right _ ho))

theorem recoveryCommit_ak (τ : RState C) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) :
    AKP τ (recoveryCommit τ alive x cmds seq deps) := by
  unfold recoveryCommit
  split
  · split
    · dsimp only
      exact rc_tail_ak ((((AK.refl τ).setInst_na _ _ (fun lb' h' => by
          simp only [Option.some.injEq] at h'; subst h'; exact comm_ne_acc)).bumpCrt _ _).updateConflicts
        _ _ _) x alive _ _
    · exact AKP.ofK (AK.refl τ)
  · exact AKP.ofK (AK.refl τ)

theorem endWait_ak (τ : RState C) (alive : Nat → Bool) (x : InstId)
    {p : RState C × List (Out C)} (he : endWait τ alive x = some p) : AKP τ p := by
  unfold endWait at he
  dsimp only at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (injection he with he; subst he
       first | exact recoveryCommit_ak τ alive x _ _ _ | exact recoveryAccept_ak τ alive x _ _ _ _)

theorem recoveryLB_ak (τ : RState C) (x : InstId) (b : Int) : AK τ (recoveryLB τ x b).1 := by
  rcases hh : recoveryLB τ x b with ⟨τ', _ | lb⟩
  · rcases recoveryLB_none hh with h | ⟨r, lb, hr, hlb, h⟩
    · rw [h]; exact AK.refl τ
    · rw [h]; exact (AK.refl τ).setInst_lb hr hlb _ _ (by rfl) (by rfl) (by rfl) (by rfl)
  · rw [(recoveryLB_some hh).1]; exact AK.refl τ

theorem recoveryLB_ak_of {τ τ' : RState C} {x : InstId} {b : Int} {o : Option (LbRec C)}
    (hh : recoveryLB τ x b = (τ', o)) : AK τ τ' := by
  have := recoveryLB_ak τ x b; rw [hh] at this; exact this

theorem checkWaitingPass_ak (τ : RState C) (alive : Nat → Bool) :
    AKP τ ((checkWaitingPass τ alive).1, (checkWaitingPass τ alive).2.1) := by
  unfold checkWaitingPass
  dsimp only
  have key := foldl_inv
    (fun acc : RState C × List (Out C) × List InstId × Bool => AKP τ (acc.1, acc.2.1))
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
    τ.waitingRecoveries (τ, [], [], false) (AKP.ofK (AK.refl τ)) ?_
  · exact AKP.of_inst key rfl
  · intro acc iid _ hacc
    rcases acc with ⟨σ1, outs, still, pr⟩
    dsimp only at hacc ⊢
    split
    · exact hacc
    · split
      · exact hacc
      · rcases hr : recoveryLB σ1 iid _ with ⟨σ2, _ | lb⟩
        · dsimp only
          exact hacc.post (recoveryLB_ak_of hr)
        · dsimp only
          have he2 := (recoveryLB_some hr).1
          subst he2
          rcases he : endWait σ2 alive iid with _ | ⟨σ3, o⟩
          · exact hacc
          · dsimp only
            have hk := AKP.seq hacc (endWait_ak σ2 alive iid he)
            exact hk.post ((AK.refl σ3).modLb_flags iid
              (fun lb => { lb with waiting := false }) (fun _ => ⟨rfl, af_refl _⟩))

theorem checkWaitingN_ak (alive : Nat → Bool) (k : Nat) (τ : RState C) :
    AKP τ (checkWaitingN alive k τ) := by
  induction k generalizing τ with
  | zero => exact AKP.ofK (AK.refl τ)
  | succ k ih =>
    unfold checkWaitingN
    dsimp only
    split
    · exact AKP.seq (checkWaitingPass_ak τ alive) (ih _)
    · have := checkWaitingPass_ak τ alive
      simpa using this

theorem checkWaiting_ak (τ : RState C) (alive : Nat → Bool) : AKP τ (checkWaiting τ alive) :=
  checkWaitingN_ak alive _ τ

/-- `committedHere` then `checkWaiting` from `σ1`, with the outputs `os` containing theirs. -/
theorem commit_chain_ak {τ σ1 : RState C} (hS : AK τ σ1) (x : InstId) (alive : Nat → Bool)
    {os : List (Out C)}
    (hos : ∀ o, o ∈ (committedHere σ1 x).2 ∨ o ∈ (checkWaiting (committedHere σ1 x).1 alive).2 →
      o ∈ os) :
    AKP τ ((checkWaiting (committedHere σ1 x).1 alive).1, os) := by
  have hcw := AKP.seq (committedHere_ak σ1 x) (checkWaiting_ak (committedHere σ1 x).1 alive)
  exact AKP.chain hS hcw (fun o ho => hos o (List.mem_append.mp ho))

theorem validateHere_ak (τ : RState C) (x : InstId) (b : Int) (cmds : List C)
    (seq : Int) (deps : List Int) : AK τ (validateHere τ x b cmds seq deps).1 := by
  unfold validateHere
  dsimp only
  exact (((AK.refl τ).getOrDefault x).setInst_keep (Mono.getOrDefault_snd_eq τ x) _ (by rfl)
    |>.bumpCrt _ _).updateConflicts _ _ _

theorem wK_ak {τ σ : RState C} (h : AK τ σ) (x : InstId) (k : Int) : AK τ (wK σ x k) := by
  unfold wK
  split
  · rename_i r hr
    split
    · exact h.setInst_keep hr _ rfl
    · exact h
  · exact h

theorem wait_tail_ak {τ σ : RState C} (h : AK τ σ) (alive : Nat → Bool) (x : InstId) (k : Int)
    (ws : List (Out C)) (l : List InstId) :
    AKP τ ((checkWaiting { wK σ x k with waitingRecoveries := l } alive).1,
      [.ev (.waitingSent x k)] ++ ws ++
        (checkWaiting { wK σ x k with waitingRecoveries := l } alive).2) :=
  AKP.chain ((wK_ak h x k).waitingRecoveries l) (checkWaiting_ak _ alive)
    (fun _ ho => List.mem_append_right _ ho)

theorem hValidateOK_ak (τ : RState C) (alive : Nat → Bool) (m : ValidateOK) :
    AKP τ (hValidateOK τ alive m) := by
  unfold hValidateOK
  dsimp only
  have h0 := (AK.refl τ).bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact AKP.ofK (h0.trans (recoveryLB_ak_of hr))
  · obtain ⟨he, r, hrr, hlb, -, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hm := h0.modLb m.x (fun _ => { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv })
      (fun r0 lb0 h1 h2 => by
        rw [hrr] at h1; cases h1; rw [hlb] at h2; cases h2; exact ⟨rfl, af_refl _⟩)
    split
    · exact AKP.ofK h0
    split
    · exact AKP.ofK h0
    split
    · exact AKP.ofK hm
    have hm2 := hm.modLb_flags m.x (fun lb => { lb with validating := false })
      (fun _ => ⟨rfl, af_refl _⟩)
    split
    · exact AKP.of hm2 (recoveryAccept_ak _ alive m.x _ _ _ _)
    split
    · exact AKP.of hm2 (recoveryAccept_ak _ alive m.x _ _ _ _)
    have hm3 := hm2.modLb_flags m.x (fun lb => { lb with waiting := true })
      (fun _ => ⟨rfl, af_refl _⟩)
    exact wait_tail_ak hm3 alive m.x _ _ _

theorem rfq_core_ak {τ σa : RState C} (hS : AK τ σa) (alive : Nat → Bool)
    (x : InstId) (b : Int) (cmd : List C) (seq : Int) (deps : List Int) (sends : List (Out C)) :
    AKP τ ((hValidateOK (validateHere σa x b cmd seq deps).1 alive
          (validateHere σa x b cmd seq deps).2.1).1,
      (validateHere σa x b cmd seq deps).2.2 ++ sends ++
        (hValidateOK (validateHere σa x b cmd seq deps).1 alive
          (validateHere σa x b cmd seq deps).2.1).2) :=
  AKP.chain (hS.trans (validateHere_ak σa x b cmd seq deps))
    (hValidateOK_ak _ alive (validateHere σa x b cmd seq deps).2.1)
    (fun _ ho => List.mem_append_right _ ho)

/-- `x`'s bookkeeping in `σ` (if any) is not ACCEPTED. -/
def NA (σ : RState C) (x : InstId) : Prop :=
  ∀ r lb, σ.inst x = some r → r.lb = some lb → lb.status ≠ stACCEPTED

theorem na_modLb {σ : RState C} {x : InstId} (h : NA σ x) (f : LbRec C → LbRec C)
    (hf : ∀ lb, lb.status ≠ stACCEPTED → (f lb).status ≠ stACCEPTED) :
    NA (model.modLb σ x f) x := by
  intro r lb hr hl
  unfold model.modLb at hr
  split at hr
  · rename_i r0 hr0
    split at hr
    · rename_i lb0 hlb0
      simp only [setInst_inst, upd_same, Option.some.injEq] at hr
      subst hr
      simp only [Option.some.injEq] at hl
      subst hl
      exact hf lb0 (h r0 lb0 hr0 hlb0)
    · exact h r lb hr hl
  · exact h r lb hr hl

/-- `recoverFromQuorum` on a bookkeeping that is not ACCEPTED. -/
theorem recoverFromQuorum_ak (τ : RState C) (alive : Nat → Bool) (x : InstId) (hna : NA τ x) :
    AKP τ (recoverFromQuorum τ alive x) := by
  unfold recoverFromQuorum
  split
  · exact AKP.ofK (AK.refl τ)
  · rename_i lb hlb
    obtain ⟨r, hr, hrl⟩ := bind_lb_some hlb
    dsimp only
    split
    · exact recoveryCommit_ak τ alive x _ _ _
    split
    · exact recoveryAccept_ak τ alive x _ _ _ _
    split
    · exact recoveryAccept_ak τ alive x _ _ _ _
    split
    · exact recoveryAccept_ak τ alive x _ _ _ _
    split
    · exact recoveryAccept_ak τ alive x _ _ _ _
    refine rfq_core_ak ?hSq alive x _ _ _ _ _
    case hSq =>
      exact (AK.refl τ).modLb_na x _ (fun r1 lb1 h1 h2 => by
        rw [hr] at h1; cases h1; rw [hrl] at h2; cases h2; exact hna r lb hr hrl)

/-! ## The handlers -/

theorem hPreAcceptReply_ak (τ : RState C) (alive : Nat → Bool) (m : PreAcceptReply) :
    AKP τ (hPreAcceptReply τ alive m) := by
  unfold hPreAcceptReply
  split
  · exact AKP.ofK (AK.refl τ)
  · rename_i r hr
    split
    · exact AKP.ofK (AK.refl τ)
    · rename_i lb hlb
      have h0 := (AK.refl τ).bumpRecv m.ballot
      dsimp only
      split
      · exact AKP.ofK h0
      split
      · exact AKP.ofK h0
      split
      · exact AKP.ofK h0
      split
      · exact AKP.ofK h0
      split
      · exact AKP.ofK h0
      rename_i hg5
      split
      · refine commit_chain_ak (h0.setInst_na _ _ (fun lb' h' => by
          simp only [Option.some.injEq] at h'; subst h'; exact comm_ne_acc)) m.x alive
          (fun o ho => ?_)
        rcases ho with ho | ho <;> simp [ho]
      split
      · refine AKP.setInst_zero h0 _ _ (fun lb' h' _ => ?_)
        simp only [Option.some.injEq] at h'; subst h'; rfl
      · refine AKP.ofK (h0.setInst_na _ _ (fun lb' h' => ?_))
        simp only [Option.some.injEq] at h'; subst h'
        intro hacc
        have hacc' : lb.status = stACCEPTED := hacc
        exact hg5 (by rw [hacc']; decide)

theorem hPrepareReply_ak (τ : RState C) (alive : Nat → Bool) (m : PrepareReply C)
    (hfl : One.Fl τ) : AKP τ (hPrepareReply τ alive m) := by
  unfold hPrepareReply
  dsimp only
  have h0 := (AK.refl τ).bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact AKP.ofK (h0.trans (recoveryLB_ak_of hr))
  · obtain ⟨he, r, hrr, hlb, -, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hm := h0.modLb m.x (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] })
      (fun r0 lb0 h1 h2 => by
        rw [hrr] at h1; cases h1; rw [hlb] at h2; cases h2; exact ⟨rfl, af_refl _⟩)
    split
    · exact AKP.ofK h0
    split
    · exact AKP.ofK h0
    split
    · exact AKP.of hm (checkWaiting_ak _ alive)
    split
    · exact AKP.ofK hm
    rename_i hprep
    have hp : lb.preparing = true := by
      revert hprep; cases lb.preparing <;> simp
    have hna0 : NA (τ.bumpRecv m.ballot) m.x := by
      intro r1 lb1 h1 h2
      rw [hrr] at h1; cases h1; rw [hlb] at h2; cases h2
      rw [hfl m.x r lb (by simpa using hrr) hlb (Or.inl hp)]
      exact none_ne_acc
    have hm2 := hm.modLb_flags m.x
      (fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length })
      (fun _ => ⟨rfl, af_refl _⟩)
    have hna2 := na_modLb (na_modLb hna0 (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] })
      (fun _ _ => hna0 r lb hrr hlb))
      (fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length }) (fun _ h => h)
    exact AKP.seq (AKP.of hm2 (recoverFromQuorum_ak _ alive m.x hna2)) (checkWaiting_ak _ alive)

theorem hRecover_ak (τ : RState C) (alive : Nat → Bool) (x : InstId) :
    AKP τ (hRecover τ alive x) := by
  unfold hRecover
  have key : ∀ (τ0 : RState C) (r0 : InstRec C) (stop : Bool), AK τ τ0 →
      AKP τ (if stop = true then (τ0, ([] : List (Out C))) else
        match nextBallot τ0 r0.bal 0 with
        | none => (τ0, [])
        | some b =>
          (τ0.setInst x { r0 with bal := b, lb := some { (lbDefault : LbRec C) with
              clientProposals := r0.lb.bind (·.clientProposals), lastTriedBallot := b,
              prepareReplies := [recoverOK τ0 { r0 with bal := b } x], preparing := true } },
            [Out.ev (.selfReply (recoverOK τ0 { r0 with bal := b } x))] ++
              bcastPrepare τ0 alive x b)) := by
    intro τ0 r0 stop h0
    split
    · exact AKP.ofK h0
    · split
      · exact AKP.ofK h0
      · exact AKP.ofK (h0.setInst_na _ _ (fun lb' h' => by
          simp only [Option.some.injEq] at h'; subst h'; exact none_ne_acc))
  rcases hh : τ.inst x with _ | r0
  · exact key _ newInstanceDefault false ((AK.refl τ).setInst_na _ _ (fun lb h' => by
      simp [newInstanceDefault] at h'))
  · exact key _ _ _ (AK.refl τ)

theorem startPhase1_ak {τ σ : RState C} (h : AK τ σ) (alive : Nat → Bool) (cmds : List C)
    (x : InstId) (props : List (Proposal C)) : AKP τ (startPhase1 σ alive cmds x props) := by
  unfold startPhase1
  dsimp only
  exact AKP.ofK ((h.setInst_na _ _ (fun lb' h' => by
    simp only [Option.some.injEq] at h'; subst h'; exact pa_ne_acc)).updateConflicts _ _ _)

theorem hPropose_ak (τ : RState C) (alive : Nat → Bool) (props : List (Proposal C)) :
    AKP τ (hPropose τ alive props) := by
  unfold hPropose
  split
  · exact AKP.ofK (AK.refl τ)
  · exact startPhase1_ak ((AK.refl τ).crtSet _) alive _ _ _

theorem hMsg_ak (τ : RState C) (alive : Nat → Bool) (m : Msg C) (hfl : One.Fl τ)
    (hm : ∀ a, m ≠ .acceptReply a) : AKP τ (hMsg τ alive m) := by
  have h := AK.refl τ
  cases m with
  | prepareReply p => exact hPrepareReply_ak τ alive p hfl
  | preAcceptReply a => exact hPreAcceptReply_ak τ alive a
  | acceptReply a => exact absurd rfl (hm a)
  | validateOK a => exact hValidateOK_ak τ alive a
  | prepare m =>
    unfold hMsg hPrepare; dsimp only; split
    · exact AKP.ofK (h.bumpRecv _ |>.getOrDefault _)
    · exact AKP.ofK ((h.bumpRecv _ |>.getOrDefault _).setInst_keep (Mono.getOrDefault_snd_eq _ _)
        _ (by rfl))
  | preAccept m =>
    unfold hMsg hPreAccept; dsimp only; split
    · exact AKP.ofK ((h.bumpRecv _ |>.bumpCrt _ _).getOrDefault _)
    · exact AKP.ofK ((((h.bumpRecv _ |>.bumpCrt _ _).getOrDefault _).setInst_keep
        (Mono.getOrDefault_snd_eq _ _) _ (by rfl)).updateConflicts _ _ _)
  | accept m =>
    unfold hMsg hAccept; dsimp only; split
    · exact AKP.ofK ((h.bumpRecv _ |>.bumpCrt _ _).getOrDefault _)
    · split
      · exact AKP.ofK ((h.bumpRecv _ |>.bumpCrt _ _).getOrDefault _)
      · exact AKP.ofK (((h.bumpRecv _ |>.bumpCrt _ _).getOrDefault _ |>.setInst_keep
          (Mono.getOrDefault_snd_eq _ _) _ (by rfl)).updateConflicts _ _ _)
  | commit m =>
    unfold hMsg hCommit; dsimp only; split
    · exact AKP.ofK ((h.bumpCrt _ _ |>.bumpRecv _).getOrDefault _)
    · split
      · exact AKP.ofK ((h.bumpCrt _ _ |>.bumpRecv _).getOrDefault _)
      · refine commit_chain_ak (((h.bumpCrt _ _ |>.bumpRecv _).getOrDefault _ |>.setInst_keep
          (Mono.getOrDefault_snd_eq _ _) _ (by rfl)).updateConflicts _ _ _) _ alive (fun o ho => ?_)
        rcases ho with ho | ho <;> simp [ho]
  | validate m =>
    unfold hMsg hValidate; dsimp only; split
    · exact AKP.ofK (h.bumpRecv _ |>.getOrDefault _)
    · exact AKP.ofK ((h.bumpRecv _ |>.getOrDefault _).trans (validateHere_ak _ m.x m.ballot
        m.command m.seq m.deps))
  | waiting m =>
    unfold hMsg hWaiting; dsimp only; split
    · exact AKP.ofK h
    · refine AKP.of ?_ (checkWaiting_ak _ alive)
      split
      · exact (h.getOrDefault _).setInst_keep (Mono.getOrDefault_snd_eq _ _) _ rfl
      · exact h.getOrDefault _

/-- `hAcceptReply`: every ACCEPTED bookkeeping is new, kept, or `m`'s instance's counted once more,
at `m`'s ballot. -/
theorem hAcceptReply_cnt (τ : RState C) (alive : Nat → Bool) (m : AcceptReply) :
    ∀ x r lb, (hAcceptReply τ alive m).1.inst x = some r → r.lb = some lb →
      lb.status = stACCEPTED → lb.acceptOKs = 0 ∨
      (∃ r0 lb0, τ.inst x = some r0 ∧ r0.lb = some lb0 ∧ lb0.status = stACCEPTED ∧ AF lb lb0) ∨
      (x = m.x ∧ ∃ r0 lb0, τ.inst x = some r0 ∧ r0.lb = some lb0 ∧ lb0.status = stACCEPTED ∧
        lb.lastTriedBallot = lb0.lastTriedBallot ∧ m.ballot = lb0.lastTriedBallot ∧
        lb.acceptOKs = lb0.acceptOKs + 1) := by
  have conv : ∀ σ : RState C, AK τ σ → ∀ x r lb, σ.inst x = some r → r.lb = some lb →
      lb.status = stACCEPTED → lb.acceptOKs = 0 ∨
      (∃ r0 lb0, τ.inst x = some r0 ∧ r0.lb = some lb0 ∧ lb0.status = stACCEPTED ∧ AF lb lb0) ∨
      (x = m.x ∧ ∃ r0 lb0, τ.inst x = some r0 ∧ r0.lb = some lb0 ∧ lb0.status = stACCEPTED ∧
        lb.lastTriedBallot = lb0.lastTriedBallot ∧ m.ballot = lb0.lastTriedBallot ∧
        lb.acceptOKs = lb0.acceptOKs + 1) := by
    intro σ h x r lb hr hl hs
    rcases h x r lb hr hl hs with hz | hk
    · exact Or.inl hz
    · exact Or.inr (Or.inl hk)
  unfold hAcceptReply
  split
  · exact conv _ (AK.refl τ)
  · rename_i r hr
    split
    · exact conv _ (AK.refl τ)
    · rename_i lb hlb
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have h0 := (AK.refl τ).bumpRecv m.ballot
      dsimp only
      split
      · exact conv _ h0
      rename_i hc1
      split
      · exact conv _ h0
      split
      · exact conv _ h0
      rename_i hc3
      split
      · exact conv _ (commit_chain_ak (h0.setInst_na _ _ (fun lb' h' => by
          simp only [Option.some.injEq] at h'; subst h'; exact comm_ne_acc)) m.x alive
          (fun o ho => by rcases ho with ho | ho <;> simp [ho]))
      · intro y r2 lb2 hy hl hs
        by_cases hyx : y = m.x
        · subst hyx
          simp only [setInst_inst, upd_same, Option.some.injEq] at hy
          subst hy
          simp only [Option.some.injEq] at hl
          subst hl
          have hs0 : lb.status = stACCEPTED := hs
          exact Or.inr (Or.inr ⟨rfl, r, lb, hr, hlb, hs0, rfl, (Decidable.of_not_not hc3).symm, rfl⟩)
        · simp only [setInst_inst, upd_other _ _ _ _ hyx, bumpRecv_inst] at hy
          exact Or.inr (Or.inl ⟨r2, lb2, hy, hl, hs, af_refl _⟩)

/-! ## The system invariant -/

/-- **A-lb, ACCEPTED phase (count)**: an ACCEPTED bookkeeping of `x` at `l` at ballot `β` has a list of
`acceptOKs` distinct repliers, each of which has fewer AcceptOKs `(x, β)` left in its stream to `l`
than it sent. -/
def AccCnt (S : Sys C) : Prop :=
  ∀ l x r lb, (S.rs l).inst x = some r → r.lb = some lb → lb.status = stACCEPTED →
    ∃ L : List Nat, L.length = lb.acceptOKs ∧ L.Nodup ∧
      ∀ p ∈ L, (S.net p l).countP (isAOK x lb.lastTriedBallot) <
        (stream S p l).countP (isAOK x lb.lastTriedBallot)

theorem cnt_keep {S S1 : Sys C} (hsent : S1.sent = S.sent)
    (hnet : ∀ fr to, List.Sublist (S1.net fr to) (S.net fr to)) (i : Nat) (σ : RState C)
    (os : List (Out C)) {p l : Nat} {x : InstId} {b : Int}
    (h : (S.net p l).countP (isAOK x b) < (stream S p l).countP (isAOK x b)) :
    ((S1.apply i σ os).net p l).countP (isAOK x b) <
      (stream (S1.apply i σ os) p l).countP (isAOK x b) := by
  have hs : stream S1 p l = stream S p l := by unfold stream; rw [hsent]
  rw [Sys.apply_net, stream_apply, hs, List.countP_append, List.countP_append]
  have := (hnet p l).countP_le (p := isAOK x b)
  omega

theorem AccCnt.apply {S S1 : Sys C} (hI : AccCnt S) (hrs : S1.rs = S.rs) (hsent : S1.sent = S.sent)
    (hnet : ∀ fr to, List.Sublist (S1.net fr to) (S.net fr to)) (i : Nat) (σ : RState C)
    (os : List (Out C))
    (hst : ∀ x r lb, σ.inst x = some r → r.lb = some lb → lb.status = stACCEPTED →
      ∃ L : List Nat, L.length = lb.acceptOKs ∧ L.Nodup ∧
        ∀ p ∈ L, ((S1.apply i σ os).net p i).countP (isAOK x lb.lastTriedBallot) <
          (stream (S1.apply i σ os) p i).countP (isAOK x lb.lastTriedBallot)) :
    AccCnt (S1.apply i σ os) := by
  intro l x r lb hr hl hs
  simp only [Sys.apply_rs, upd_apply] at hr
  split at hr
  · rename_i hli; subst hli; exact hst x r lb hr hl hs
  · rw [hrs] at hr
    obtain ⟨L, h1, h2, h3⟩ := hI l x r lb hr hl hs
    exact ⟨L, h1, h2, fun p hp => cnt_keep hsent hnet i σ os (h3 p hp)⟩

theorem keepK {S S1 : Sys C} (hI : AccCnt S) (hsent : S1.sent = S.sent)
    (hnet : ∀ fr to, List.Sublist (S1.net fr to) (S.net fr to)) (i : Nat) (σ : RState C)
    (os : List (Out C)) (hk : AK (S.rs i) σ) :
    ∀ x r lb, σ.inst x = some r → r.lb = some lb → lb.status = stACCEPTED →
      ∃ L : List Nat, L.length = lb.acceptOKs ∧ L.Nodup ∧
        ∀ p ∈ L, ((S1.apply i σ os).net p i).countP (isAOK x lb.lastTriedBallot) <
          (stream (S1.apply i σ os) p i).countP (isAOK x lb.lastTriedBallot) := by
  intro x r lb hr hl hs
  rcases hk x r lb hr hl hs with hz | ⟨r0, lb0, h1, h2, h3, hb, hk'⟩
  · exact ⟨[], hz.symm, List.nodup_nil, fun p hp => by cases hp⟩
  · obtain ⟨L, g1, g2, g3⟩ := hI i x r0 lb0 h1 h2 h3
    refine ⟨L, g1.trans hk'.symm, g2, fun p hp => ?_⟩
    rw [hb]; exact cnt_keep hsent hnet i σ os (g3 p hp)

/-- A replier sends `l` at most one AcceptOK `(x, β)` for `l`'s bookkeeping at `β`. -/
theorem aok_le_one {S : Sys C} (hR : Reachable S) {l : Nat} {x : InstId} {r : InstRec C}
    {lb : LbRec C} (hr : (S.rs l).inst x = some r) (hl : r.lb = some lb) (p : Nat) :
    (stream S p l).countP (isAOK x lb.lastTriedBallot) ≤ 1 := by
  have h1 := aokTok_reachable S hR l p x lb.lastTriedBallot
  have h3 := accOnce_reachable S hR l p x lb.lastTriedBallot
  have hH := hst_sentPairs hR l
  have h2 : (stream S l p).countP (isAccGe x lb.lastTriedBallot) ≤
      (stream S l p).countP (isAccXB x lb.lastTriedBallot) := by
    refine List.countP_mono_left (fun m hm hg => ?_)
    rw [mem_stream] at hm
    cases m with
    | accept a =>
      simp only [isAccGe, decide_eq_true_eq] at hg
      obtain ⟨r', lb', e1, e2, e3, -⟩ := hH.2 _ (mem_sentPairs.mpr ⟨p, a, hm, rfl⟩)
      have e1' : (S.rs l).inst a.x = some r' := e1
      have e3' : a.ballot ≤ lb'.lastTriedBallot := e3
      rw [hg.1, hr] at e1'; cases e1'; rw [hl] at e2; cases e2
      simp only [isAccXB, decide_eq_true_eq]
      exact ⟨hg.1, by omega⟩
    | _ => simp [isAccGe] at hg
  omega

theorem accCnt_step {S S' : Sys C} (hR : Reachable S) (hI : AccCnt S) (hs : Step S S') :
    AccCnt S' := by
  have hO := oneInv_reachable S hR
  have hB := ballotInv_reachable S hR
  have hfl : ∀ l, One.Fl (S.rs l) := fun l => (hO.st l).1
  cases hs with
  | propose i alive props _ _ _ =>
    exact hI.apply rfl rfl (fun _ _ => List.Sublist.refl _) i _ _
      (keepK hI rfl (fun _ _ => List.Sublist.refl _) i _ _ (hPropose_ak (S.rs i) alive props))
  | deliver fr to alive m rest _ hnet =>
    have hsub := LbPA.net_shrink_sub S fr to m rest hnet
    by_cases hm : ∃ a, m = .acceptReply a
    · obtain ⟨a, rfl⟩ := hm
      have hk := hAcceptReply_cnt (S.rs to) alive a
      refine AccCnt.apply (S1 := { S with net := upd S.net fr (upd (S.net fr) to rest) }) hI rfl rfl
        hsub to _ _ (fun x r lb hr hl hs => ?_)
      rcases hk x r lb hr hl hs with hz | ⟨r0, lb0, h1, h2, h3, hb, hk'⟩ |
          ⟨rfl, r0, lb0, h1, h2, h3, hb, hab, hcnt⟩
      · exact ⟨[], hz.symm, List.nodup_nil, fun p hp => by cases hp⟩
      · obtain ⟨L, g1, g2, g3⟩ := hI to x r0 lb0 h1 h2 h3
        refine ⟨L, g1.trans hk'.symm, g2, fun p hp => ?_⟩
        rw [hb]; exact cnt_keep (S := S) (S1 := ({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C)) rfl hsub to _ _ (g3 p hp)
      · obtain ⟨L, g1, g2, g3⟩ := hI to a.x r0 lb0 h1 h2 h3
        have hhead : Msg.acceptReply a ∈ S.net fr to := by rw [hnet]; exact List.mem_cons_self ..
        have hsentA : (fr, to, Msg.acceptReply a) ∈ S.sent := hB.net fr to _ hhead
        have hfrto : fr ≠ to := (no_self_sends S hR _ _ _ hsentA).1
        have hpx : isAOK (C := C) a.x lb0.lastTriedBallot (Msg.acceptReply a) = true := by
          simp [isAOK, hab]
        have hnew : fr ∉ L := by
          intro hmem
          have hlt := g3 fr hmem
          have hle := aok_le_one hR h1 h2 fr
          rw [hnet, List.countP_cons] at hlt
          simp only [hpx, ↓reduceIte] at hlt
          omega
        refine ⟨L ++ [fr], by simp [g1, hcnt], ?_, fun p hp => ?_⟩
        · exact (List.perm_append_singleton _ _).nodup_iff.mpr (List.nodup_cons.mpr ⟨hnew, g2⟩)
        · rw [hb]
          rcases List.mem_append.mp hp with hp | hp
          · exact cnt_keep (S := S) (S1 := ({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C)) rfl hsub to _ _ (g3 p hp)
          · rw [List.mem_singleton] at hp; subst hp
            rw [Sys.apply_net, stream_apply]
            simp only [hfrto, ↓reduceIte, List.append_nil]
            show (upd S.net p (upd (S.net p) to rest) p to).countP _ < (stream S p to).countP _
            simp only [upd_same]
            have hns := (netSub_reachable S hR p to).countP_le (p := isAOK a.x lb0.lastTriedBallot)
            rw [hnet, List.countP_cons] at hns
            simp only [hpx, ↓reduceIte] at hns
            omega
    · have hm' : ∀ a, m ≠ .acceptReply a := fun a h => hm ⟨a, h⟩
      exact AccCnt.apply (S1 := { S with net := upd S.net fr (upd (S.net fr) to rest) }) hI rfl rfl
        hsub to _ _ (keepK (S1 := ({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C)) hI rfl hsub to _ _ (hMsg_ak (S.rs to) alive m (hfl to) hm'))
  | lose fr to m rest hnet =>
    intro l x r lb hr hl hs
    obtain ⟨L, h1, h2, h3⟩ := hI l x r lb hr hl hs
    refine ⟨L, h1, h2, fun p hp => ?_⟩
    have h4 : (upd S.net fr (upd (S.net fr) to rest) p l).countP (isAOK x lb.lastTriedBallot) ≤
        (S.net p l).countP (isAOK x lb.lastTriedBallot) :=
      (LbPA.net_shrink_sub S fr to m rest hnet p l).countP_le
    have := h3 p hp
    show (upd S.net fr (upd (S.net fr) to rest) p l).countP _ < (stream S p l).countP _
    omega
  | recover i alive x _ _ _ =>
    exact hI.apply rfl rfl (fun _ _ => List.Sublist.refl _) i _ _
      (keepK hI rfl (fun _ _ => List.Sublist.refl _) i _ _ (hRecover_ak (S.rs i) alive x))
  | beLeader i _ =>
    intro l x r lb hr hl
    by_cases h : l = i
    · subst h; simp at hr; exact hI l x r lb hr hl
    · simp [upd_other _ _ _ _ h] at hr; exact hI l x r lb hr hl

theorem accCnt_init (t : Bool) : AccCnt (Sys.init (C := C) t) :=
  fun l x r lb h => by simp [Sys.init, RState.init] at h

theorem accCnt_reachable : ∀ S : Sys C, Reachable S → AccCnt S :=
  reachable_induction _ accCnt_init (fun _ _ hR hI hs => accCnt_step hR hI hs)

end LbCnt

open LbCnt in
/-- **A-lb, ACCEPTED phase, counting** (§11.2): an ACCEPTED bookkeeping of `x` at `l` at ballot `β`
counts `acceptOKs` distinct repliers, each another replica that sent `l` an AcceptOK `(x, β)`, none
of which is left in its stream to `l`. -/
theorem lbAccCount_reachable (S : Sys C) (hR : Reachable S) (l : Nat) (x : InstId) (r : InstRec C)
    (lb : LbRec C) (hr : (S.rs l).inst x = some r) (hl : r.lb = some lb)
    (hs : lb.status = stACCEPTED) :
    ∃ L : List Nat, L.length = lb.acceptOKs ∧ L.Nodup ∧
      ∀ p ∈ L, p ≠ l ∧ (p, l, Msg.acceptReply ⟨x, lb.lastTriedBallot⟩) ∈ S.sent ∧
        (S.net p l).countP (isAOK x lb.lastTriedBallot) = 0 := by
  obtain ⟨L, h1, h2, h3⟩ := accCnt_reachable S hR l x r lb hr hl hs
  refine ⟨L, h1, h2, fun p hp => ?_⟩
  have hlt := h3 p hp
  have hle := aok_le_one hR hr hl p
  obtain ⟨m, hm, hx⟩ := List.countP_pos_iff.mp (by omega :
    0 < (stream S p l).countP (isAOK x lb.lastTriedBallot))
  rw [mem_stream] at hm
  cases m with
  | acceptReply a =>
    simp only [isAOK, decide_eq_true_eq] at hx
    obtain ⟨ax, ab⟩ := a
    obtain ⟨rfl, rfl⟩ := hx
    exact ⟨(no_self_sends S hR _ _ _ hm).1, hm, by omega⟩
  | _ => simp [isAOK] at hx

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

/-
**`validateFinds`** (Lemma 9 in the code, notes/epaxos-optimized-quorum-plan.md §11.4): when a
replica validates `x` with deps `D`, the invalidating instances it reports (`invalidating`, l. 86)
include every instance `y` it pre-accepted or validated earlier with a conflicting payload, `y ∉ D`,
`x ∉ D'` (`y`'s initial deps), unless it holds `y` committed as a Nop or with `x` in its deps.

`invalidating` scans `D[q] + 1 .. crtInstance[q]` of the validating replica's state `σ0` at the call:
- `y.i ≤ crtInstance[y.q]`: every pre-accept/validation event's instance is within its replica's own
  `crtInstance` (**`CrtInv`**, below: `hPreAccept`/`validateHere` raise it, `hPropose` sets it,
  `crtInstance` only rises);
- `y` committed: A-commitEv logs the commit with `valOf`, `keepsPayload` makes its payload `c'` or a
  Nop, `conflict_symm`, and a Nop is `isNop` (**the hypothesis `isNop noop = true`**: Go's
  `state.NOOP()` has op NONE; `EpCmd` does not say so, and without it the lemma is false);
- otherwise its initial payload and deps are `y`'s (`Hd` of `Payload.lean`, **`ISInv`** below:
  a record with `initCmds` has `initDeps`, A-init, `initUnique`).

Only `validateHere` logs a validation; it runs first in its step (`hValidate`, and `recoverFromQuorum`
from `hPrepareReply`), and the rest of the step logs no pre-accept or validation (`NR`), so every
earlier event of the replica is in the pre-state, about which the facts above are stated (`core`).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.InitRec
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Cover

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

namespace VF

/-! ## A record with an initial payload has initial deps (`ISInv`) -/

def IOK (r : InstRec C) : Prop := r.initCmds ≠ none → r.initDeps ≠ none

def IS (σ : RState C) : Prop := ∀ x r, σ.inst x = some r → IOK r

theorem iok_default : IOK (newInstanceDefault : InstRec C) := fun hc => (hc rfl).elim

namespace IS

variable {σ τ : RState C}

theorem of_inst (h : IS σ) {σ' : RState C} (he : σ'.inst = σ.inst) : IS σ' := by
  intro x r hr; rw [he] at hr; exact h x r hr

theorem bumpRecv (h : IS σ) (b : Int) : IS (σ.bumpRecv b) := h.of_inst (by simp)
theorem bumpCrt (h : IS σ) (q : Nat) (n : Int) : IS (σ.bumpCrt q n) := h.of_inst (by simp)
theorem updateConflicts (h : IS σ) (cmds : List C) (x : InstId) (seq : Int) :
    IS (model.updateConflicts σ cmds x seq) := h.of_inst rfl
theorem waitingRecoveries (h : IS σ) (l : List InstId) : IS { σ with waitingRecoveries := l } :=
  h.of_inst rfl
theorem crtSet (h : IS σ) (f : Nat → Int) : IS { σ with crtInstance := f } := h.of_inst rfl

theorem setInst (h : IS σ) (x : InstId) (r : InstRec C) (hr : IOK r) : IS (σ.setInst x r) := by
  intro y r' hy
  simp only [setInst_inst, upd_apply] at hy
  split at hy
  · cases hy; exact hr
  · exact h y r' hy

theorem setInst_some (h : IS σ) (x : InstId) (r : InstRec C) (hd : r.initDeps ≠ none) :
    IS (σ.setInst x r) := h.setInst x r (fun _ => hd)

theorem getOrDefault (h : IS σ) (x : InstId) : IS (model.getOrDefault σ x).1 := by
  unfold model.getOrDefault
  split
  · exact h
  · exact h.setInst _ _ iok_default

theorem getOrDefault_snd (h : IS σ) (x : InstId) : IOK (model.getOrDefault σ x).2 := by
  rcases getOrDefault_cases σ x with h1 | ⟨_, h1⟩
  · exact h x _ h1
  · rw [h1]; exact iok_default

theorem modLb (h : IS σ) (x : InstId) (f : LbRec C → LbRec C) : IS (model.modLb σ x f) := by
  unfold model.modLb
  split
  · rename_i r hr
    split
    · exact h.setInst _ _ (by exact h _ r hr)
    · exact h
  · exact h

theorem recoveryLB_of (h : IS σ) {x : InstId} {b : Int} {σ' : RState C} {o : Option (LbRec C)}
    (hh : model.recoveryLB σ x b = (σ', o)) : IS σ' := by
  rcases o with _ | lb
  · rcases recoveryLB_none hh with h1 | ⟨r, lb, hr, _, h1⟩
    · rw [h1]; exact h
    · rw [h1]; exact h.setInst _ _ (by exact h _ r hr)
  · rw [(recoveryLB_some hh).1]; exact h

theorem wK (h : IS σ) (x : InstId) (k : Int) : IS (model.wK σ x k) := by
  unfold model.wK
  split
  · rename_i r hr
    split
    · exact h.setInst _ _ (by exact h _ r hr)
    · exact h
  · exact h

theorem committedHere (h : IS τ) (x : InstId) : IS (model.committedHere τ x).1 := by
  unfold model.committedHere
  repeat' split
  all_goals first
    | exact h
    | skip
  rename_i r hr _ _ lb hlb _ ps _
  exact h.setInst _ _ (by exact h _ r hr)

theorem recoveryAccept (h : IS τ) (alive : Nat → Bool) (x : InstId) (cmds : List C) (seq : Int)
    (deps : List Int) (fv : Bool) : IS (model.recoveryAccept τ alive x cmds seq deps fv).1 := by
  unfold model.recoveryAccept
  rcases hh : τ.inst x with _ | r
  · exact h
  · dsimp only
    rcases hl : r.lb with _ | lb
    · exact h
    · dsimp only
      exact ((h.setInst _ _ (by exact h _ r hh)).bumpCrt _ _).updateConflicts _ _ _

theorem recoveryCommit (h : IS τ) (alive : Nat → Bool) (x : InstId) (cmds : List C) (seq : Int)
    (deps : List Int) : IS (model.recoveryCommit τ alive x cmds seq deps).1 := by
  unfold model.recoveryCommit
  rcases hh : τ.inst x with _ | r
  · exact h
  · dsimp only
    rcases hl : r.lb with _ | lb
    · exact h
    · dsimp only
      exact (((h.setInst _ _ (by exact h _ r hh)).bumpCrt _ _).updateConflicts _ _ _).committedHere x

theorem endWait (h : IS τ) (alive : Nat → Bool) (x : InstId) {τ' : RState C}
    {o : List (Out C)} (he : model.endWait τ alive x = some (τ', o)) : IS τ' := by
  unfold model.endWait at he
  dsimp only at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (injection he with he; have e := congrArg Prod.fst he; simp only at e; subst e
       first | exact h.recoveryCommit alive x _ _ _ | exact h.recoveryAccept alive x _ _ _ _ |
         exact h.recoveryAccept alive x noop 0 nilDeps false)

theorem checkWaitingPass (h : IS τ) (alive : Nat → Bool) : IS (model.checkWaitingPass τ alive).1 := by
  unfold model.checkWaitingPass
  dsimp only
  apply IS.waitingRecoveries
  apply foldl_inv (fun acc : RState C × List (Out C) × List InstId × Bool => IS acc.1) _ _ _ h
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

theorem checkWaitingN (alive : Nat → Bool) (k : Nat) (h : IS τ) :
    IS (model.checkWaitingN alive k τ).1 := by
  induction k generalizing τ with
  | zero => exact h
  | succ k ih =>
    unfold model.checkWaitingN
    dsimp only
    split
    · exact ih (h.checkWaitingPass alive)
    · exact h.checkWaitingPass alive

theorem checkWaiting (h : IS τ) (alive : Nat → Bool) : IS (model.checkWaiting τ alive).1 :=
  checkWaitingN alive _ h

theorem validateHere (h : IS τ) (x : InstId) (b : Int) (cmds : List C) (seq : Int)
    (deps : List Int) : IS (model.validateHere τ x b cmds seq deps).1 := by
  unfold model.validateHere
  dsimp only
  exact (((h.getOrDefault x).setInst_some x _ (by simp)).bumpCrt _ _).updateConflicts _ _ _

theorem hPrepare (h : IS τ) (m : Prepare) : IS (model.hPrepare τ m).1 := by
  unfold model.hPrepare
  dsimp only
  have h0 := (h.bumpRecv m.ballot).getOrDefault m.x
  split
  · exact h0
  · exact h0.setInst _ _ (by exact (h.bumpRecv m.ballot).getOrDefault_snd m.x)

theorem hValidate (h : IS τ) (m : Accept C) : IS (model.hValidate τ m).1 := by
  unfold model.hValidate
  dsimp only
  have h0 := (h.bumpRecv m.ballot).getOrDefault m.x
  split
  · exact h0
  · dsimp only
    exact h0.validateHere _ _ _ _ _

theorem hWaiting (h : IS τ) (alive : Nat → Bool) (m : Waiting) : IS (model.hWaiting τ alive m).1 := by
  unfold model.hWaiting
  dsimp only
  split
  · exact h
  · have h1 := h.getOrDefault m.x
    have h3 : IS (if m.k > (model.getOrDefault τ m.x).2.waitingK then
        (model.getOrDefault τ m.x).1.setInst m.x { (model.getOrDefault τ m.x).2 with waitingK := m.k }
        else (model.getOrDefault τ m.x).1) := by
      split
      · exact h1.setInst _ _ (by exact h.getOrDefault_snd m.x)
      · exact h1
    exact h3.checkWaiting alive

theorem hCommit (h : IS τ) (alive : Nat → Bool) (m : Accept C) : IS (model.hCommit τ alive m).1 := by
  unfold model.hCommit
  dsimp only
  have h1 := (h.bumpCrt m.x.q m.x.i).bumpRecv m.ballot
  have h0 := h1.getOrDefault m.x
  split
  · exact h0
  · split
    · exact h0
    · exact (((h0.setInst _ _ (by exact h1.getOrDefault_snd m.x)).updateConflicts _ _ _).committedHere
        m.x).checkWaiting alive

theorem hAccept (h : IS τ) (m : Accept C) : IS (model.hAccept τ m).1 := by
  unfold model.hAccept
  dsimp only
  have h1 := (h.bumpRecv m.ballot).bumpCrt m.x.q m.x.i
  have h0 := h1.getOrDefault m.x
  split
  · exact h0
  · split
    · exact h0
    · exact (h0.setInst _ _ (by exact h1.getOrDefault_snd m.x)).updateConflicts _ _ _

theorem hAcceptReply (h : IS τ) (alive : Nat → Bool) (m : AcceptReply) :
    IS (model.hAcceptReply τ alive m).1 := by
  unfold model.hAcceptReply
  split
  · exact h
  · rename_i r hr
    split
    · exact h
    · have h0 := h.bumpRecv m.ballot
      dsimp only
      split
      · exact h0
      split
      · exact h0
      split
      · exact h0
      split
      · exact ((h0.setInst _ _ (by exact h _ r hr)).committedHere m.x).checkWaiting alive
      · exact h0.setInst _ _ (by exact h _ r hr)

theorem hPreAcceptReply (h : IS τ) (alive : Nat → Bool) (m : PreAcceptReply) :
    IS (model.hPreAcceptReply τ alive m).1 := by
  unfold model.hPreAcceptReply
  split
  · exact h
  · rename_i r hr
    split
    · exact h
    · have h0 := h.bumpRecv m.ballot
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
      · exact ((h0.setInst _ _ (by exact h _ r hr)).committedHere m.x).checkWaiting alive
      split
      · exact h0.setInst _ _ (by exact h _ r hr)
      · exact h0.setInst _ _ (by exact h _ r hr)

theorem hValidateOK (h : IS τ) (alive : Nat → Bool) (m : ValidateOK) :
    IS (model.hValidateOK τ alive m).1 := by
  unfold model.hValidateOK
  dsimp only
  have h0 := h.bumpRecv m.ballot
  rcases hr : model.recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact h0.recoveryLB_of hr
  · obtain ⟨he, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hm := h0.modLb m.x (fun _ => { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv })
    split
    · exact h0
    split
    · exact h0
    split
    · exact hm
    have hm2 := hm.modLb m.x (fun lb => { lb with validating := false })
    split
    · exact hm2.recoveryAccept _ _ _ _ _ _
    split
    · exact hm2.recoveryAccept _ _ _ _ _ _
    exact (((hm2.modLb m.x (fun lb => { lb with waiting := true })).wK m.x _).waitingRecoveries
      _).checkWaiting alive

theorem hPreAccept (h : IS τ) (m : PreAccept C) : IS (model.hPreAccept τ m).1 := by
  unfold model.hPreAccept
  dsimp only
  have h0 := ((h.bumpRecv m.ballot).bumpCrt m.x.q m.x.i).getOrDefault m.x
  split
  · exact h0
  · exact (h0.setInst_some _ _ (by simp)).updateConflicts _ _ _

theorem hPropose (h : IS τ) (alive : Nat → Bool) (props : List (Proposal C)) :
    IS (model.hPropose τ alive props).1 := by
  unfold model.hPropose
  split
  · exact h
  · unfold startPhase1
    dsimp only
    exact ((h.crtSet _).setInst_some _ _ (by simp)).updateConflicts _ _ _

theorem hRecover (h : IS τ) (alive : Nat → Bool) (x : InstId) :
    IS (model.hRecover τ alive x).1 := by
  unfold model.hRecover
  have key : ∀ (τ0 : RState C) (r0 : InstRec C) (stop : Bool), IS τ0 → IOK r0 →
      IS (if stop = true then (τ0, ([] : List (Out C))) else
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
      · exact h0.setInst _ _ (by exact hr0)
  rcases hh : τ.inst x with _ | r0
  · exact key _ _ _ (h.setInst _ _ iok_default) iok_default
  · exact key _ _ _ h (by exact h _ r0 hh)

theorem recoverFromQuorum (h : IS τ) (alive : Nat → Bool) (x : InstId) :
    IS (model.recoverFromQuorum τ alive x).1 := by
  unfold model.recoverFromQuorum
  rcases hl : (τ.inst x).bind (·.lb) with _ | lb0
  · exact h
  dsimp only
  split
  · exact h.recoveryCommit alive x _ _ _
  split
  · exact h.recoveryAccept alive x _ _ _ _
  split
  · exact h.recoveryAccept alive x _ _ _ _
  split
  · exact h.recoveryAccept alive x _ _ _ _
  split
  · exact h.recoveryAccept alive x _ _ _ _
  exact ((h.modLb x _).validateHere x _ _ _ _).hValidateOK alive _

theorem hPrepareReply (h : IS τ) (alive : Nat → Bool) (m : PrepareReply C) :
    IS (model.hPrepareReply τ alive m).1 := by
  unfold model.hPrepareReply
  dsimp only
  have h0 := h.bumpRecv m.ballot
  rcases hr : model.recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact h0.recoveryLB_of hr
  · obtain ⟨he, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hm := h0.modLb m.x (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] })
    split
    · exact h0
    split
    · exact h0
    split
    · exact hm.checkWaiting alive
    split
    · exact hm
    exact ((hm.modLb m.x (fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length
      })).recoverFromQuorum alive m.x).checkWaiting alive

theorem hMsg (h : IS τ) (alive : Nat → Bool) (m : Msg C) : IS (model.hMsg τ alive m).1 := by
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

end IS

/-- Every record of every replica with an initial payload has initial deps. -/
def ISInv (S : Sys C) : Prop := ∀ i, IS (S.rs i)

theorem ISInv.apply {S : Sys C} (hI : ISInv S) (i : Nat) {σ : RState C} (h : IS σ)
    (os : List (Out C)) : ISInv (S.apply i σ os) := by
  intro j
  rw [apply_rs_eq]
  split
  · exact h
  · exact hI j

theorem isInv_step {S S' : Sys C} (hI : ISInv S) (hs : Step S S') : ISInv S' := by
  cases hs with
  | propose i alive props _ _ => exact hI.apply i ((hI i).hPropose alive props) _
  | deliver fr to alive m rest _ _ =>
    have hI0 : ISInv ({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C) := hI
    exact hI0.apply to ((hI to).hMsg alive m) _
  | lose fr to m rest _ => exact hI
  | recover i alive x _ _ _ => exact hI.apply i ((hI i).hRecover alive x) _
  | beLeader i _ =>
    intro j
    by_cases h : j = i
    · subst h; exact (hI j).of_inst (by simp)
    · exact (hI j).of_inst (by simp [upd_other _ _ _ _ h])

theorem isInv_reachable : ∀ S : Sys C, Reachable S → ISInv S :=
  reachable_induction _ (fun t i x r h => by simp [Sys.init, RState.init] at h)
    (fun _ _ _ hI hs => isInv_step hI hs)

/-! ## A replica's pre-accepted or validated instance is within its own `crtInstance` (`CrtInv`) -/

def CrtOut (σ : RState C) (o : Out C) : Prop :=
  ∀ y c, o.regOf = some (y, c) → (y.i : Int) ≤ σ.crtInstance y.q

def RC (τ : RState C) (p : RState C × List (Out C)) : Prop := Mono τ p.1 ∧ ∀ o ∈ p.2, CrtOut p.1 o

theorem CrtOut.mono {σ σ' : RState C} (h : Mono σ σ') {o : Out C} (hc : CrtOut σ o) :
    CrtOut σ' o := fun y c hy => Int.le_trans (hc y c hy) (h.crt y.q)

theorem CrtOut.of_none {σ : RState C} {o : Out C} (h : o.regOf = none) : CrtOut σ o :=
  fun y c hc => by rw [h] at hc; cases hc

theorem RC.of_nr {τ σ : RState C} (hm : Mono τ σ) {os : List (Out C)} (h : NR os) : RC τ (σ, os) :=
  ⟨hm, fun o ho => CrtOut.of_none (h o ho)⟩

theorem RC.seq {τ σ1 σ2 : RState C} {o1 o2 : List (Out C)} (h1 : RC τ (σ1, o1))
    (h2 : RC σ1 (σ2, o2)) : RC τ (σ2, o1 ++ o2) :=
  ⟨h1.1.trans h2.1, fun o ho => (List.mem_append.mp ho).elim
    (fun h => (h1.2 o h).mono h2.1) (h2.2 o)⟩

theorem RC.of {τ σ : RState C} (hm : Mono τ σ) {p : RState C × List (Out C)} (hk : RC σ p) :
    RC τ p := ⟨hm.trans hk.1, hk.2⟩

theorem bumpCrt_ge (σ : RState C) (q : Nat) (n : Int) : n ≤ (σ.bumpCrt q n).crtInstance q := by
  unfold RState.bumpCrt
  split
  · simp
  · omega

theorem regOf_inst {e : Ev C} {y : InstId} {c : List C} (h : e.regOf = some (y, c)) : e.inst = y := by
  cases e <;> simp only [Ev.regOf, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
  all_goals exact h.1

theorem validateHere_rc (τ : RState C) (x : InstId) (b : Int) (cmds : List C) (seq : Int)
    (deps : List Int) :
    RC τ ((validateHere τ x b cmds seq deps).1, (validateHere τ x b cmds seq deps).2.2) := by
  refine ⟨(Mono.refl τ).validateHere x b cmds seq deps, fun o ho => ?_⟩
  unfold validateHere at ho ⊢
  dsimp only at ho ⊢
  simp only [List.mem_singleton] at ho; subst ho
  intro y c hc
  simp only [Out.regOf, Ev.regOf, Option.some.injEq, Prod.mk.injEq] at hc
  obtain ⟨rfl, rfl⟩ := hc
  simp only [updateConflicts_crt]
  exact bumpCrt_ge _ _ _

theorem hValidate_rc (τ : RState C) (m : Accept C) : RC τ (hValidate τ m) := by
  unfold hValidate
  dsimp only
  have h0 := ((Mono.refl τ).bumpRecv m.ballot).getOrDefault m.x
  split
  · exact RC.of_nr h0 NR.nil
  · have hv := validateHere_rc (getOrDefault (τ.bumpRecv m.ballot) m.x).1 m.x m.ballot m.command
      m.seq m.deps
    refine ⟨h0.trans hv.1, fun o ho => ?_⟩
    rcases List.mem_append.mp ho with ho | ho
    · exact hv.2 o ho
    · simp only [List.mem_singleton] at ho; subst ho; exact CrtOut.of_none rfl

theorem hPreAccept_rc (τ : RState C) (m : PreAccept C) : RC τ (hPreAccept τ m) := by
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
      simp only [updateConflicts_crt, setInst_crt]
      exact Int.le_trans (bumpCrt_ge _ _ _)
        ((Mono.refl ((τ.bumpRecv m.ballot).bumpCrt m.x.q m.x.i)).getOrDefault m.x |>.crt m.x.q)
    · exact CrtOut.of_none rfl

theorem hPropose_rc (τ : RState C) (alive : Nat → Bool) (props : List (Proposal C))
    (hlow : -1 ≤ τ.crtInstance τ.id) : RC τ (hPropose τ alive props) := by
  refine ⟨(Mono.refl τ).hPropose alive props, ?_⟩
  rcases hPropose_facts τ alive props hlow with h | ⟨x, hxq, hxi, hcrt, -, -, -, e, hev, hei⟩
  · rw [h]; intro o ho; cases ho
  · intro o ho y c hc
    cases o with
    | ev e' =>
      have hm : e' ∈ (hPropose τ alive props).2.filterMap Out.evOf :=
        List.mem_filterMap.mpr ⟨_, ho, rfl⟩
      rw [hev, List.mem_singleton] at hm
      subst hm
      have hy : y = x := by rw [← hei]; exact (regOf_inst hc).symm
      subst hy
      rw [hcrt, hxq, upd_same]
      exact Int.le_refl _
    | send _ _ => cases hc
    | repropose _ => cases hc

/-- The Validate phase's core (l. 58). -/
theorem rfq_tail_rc {τ σa : RState C} (hm : Mono τ σa) (alive : Nat → Bool) (x : InstId)
    (b : Int) (cmd : List C) (seq : Int) (deps : List Int) (sends : List (Out C)) (hs : NR sends) :
    RC τ
      ((hValidateOK (validateHere σa x b cmd seq deps).1 alive
        (validateHere σa x b cmd seq deps).2.1).1,
      (validateHere σa x b cmd seq deps).2.2 ++ sends ++
        (hValidateOK (validateHere σa x b cmd seq deps).1 alive
          (validateHere σa x b cmd seq deps).2.1).2) := by
  have hv := validateHere_rc σa x b cmd seq deps
  exact RC.seq (RC.seq ⟨hm.trans hv.1, hv.2⟩ (RC.of_nr (Mono.refl _) hs))
    (RC.of_nr ((Mono.refl _).hValidateOK ..) (hValidateOK_nr _ alive _))

theorem recoverFromQuorum_rc (τ : RState C) (alive : Nat → Bool) (x : InstId) :
    RC τ (recoverFromQuorum τ alive x) := by
  unfold recoverFromQuorum
  rcases hl : (τ.inst x).bind (·.lb) with _ | lb0
  · exact RC.of_nr (Mono.refl τ) NR.nil
  dsimp only
  split
  · exact RC.of_nr ((Mono.refl τ).recoveryCommit ..) (recoveryCommit_nr τ alive x _ _ _)
  split
  · exact RC.of_nr ((Mono.refl τ).recoveryAccept ..) (recoveryAccept_nr τ alive x _ _ _ _)
  split
  · exact RC.of_nr ((Mono.refl τ).recoveryAccept ..) (recoveryAccept_nr τ alive x _ _ _ _)
  split
  · exact RC.of_nr ((Mono.refl τ).recoveryAccept ..) (recoveryAccept_nr τ alive x _ _ _ _)
  split
  · exact RC.of_nr ((Mono.refl τ).recoveryAccept ..) (recoveryAccept_nr τ alive x _ _ _ _)
  refine rfq_tail_rc ((Mono.refl τ).modLb x _) alive x _ _ _ _ _ (fun o ho => ?_)
  simp only [List.mem_map] at ho
  obtain ⟨e, _, rfl⟩ := ho; rfl

theorem hPrepareReply_rc (τ : RState C) (alive : Nat → Bool) (m : PrepareReply C) :
    RC τ (hPrepareReply τ alive m) := by
  unfold hPrepareReply
  dsimp only
  have h0 := (Mono.refl τ).bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact RC.of_nr (h0.recoveryLB_of hr) NR.nil
  · obtain ⟨he, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hm := h0.modLb m.x (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] })
    split
    · exact RC.of_nr h0 NR.nil
    split
    · exact RC.of_nr h0 NR.nil
    split
    · exact RC.of_nr (hm.checkWaiting alive) (checkWaiting_nr _ alive)
    split
    · exact RC.of_nr hm NR.nil
    have hm2 := hm.modLb m.x (fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length })
    exact RC.seq (RC.of hm2 (recoverFromQuorum_rc _ alive m.x))
      (RC.of_nr ((Mono.refl _).checkWaiting alive) (checkWaiting_nr _ alive))

/-- Every pre-accept and validation event of a replica names an instance within the replica's own
`crtInstance` of its row. -/
def CrtInv (S : Sys C) : Prop :=
  ∀ p e y c, (p, e) ∈ S.evs → e.regOf = some (y, c) → (y.i : Int) ≤ (S.rs p).crtInstance y.q

theorem CrtInv.apply {S : Sys C} (hI : CrtInv S) (i : Nat) {p : RState C × List (Out C)}
    (hk : RC (S.rs i) p) : CrtInv (S.apply i p.1 p.2) := by
  intro q e y c he hr
  rcases mem_apply_evs.mp he with he0 | ⟨rfl, ho⟩
  · rw [apply_rs_eq]
    split
    · rename_i hqi; subst hqi; exact Int.le_trans (hI _ e y c he0 hr) (hk.1.crt y.q)
    · exact hI q e y c he0 hr
  · simp only [apply_rs_eq, ↓reduceIte]
    exact hk.2 _ ho y c hr

theorem crtInv_step {S S' : Sys C} (hR : Reachable S) (hI : CrtInv S) (hs : Step S S') :
    CrtInv S' := by
  cases hs with
  | propose i alive props _ _ =>
    have hN := namesInv_reachable S hR
    exact hI.apply i (hPropose_rc (S.rs i) alive props (by rw [hN.id i]; exact hN.low i i))
  | deliver fr to alive m rest _ _ =>
    have hI0 : CrtInv ({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C) := hI
    refine hI0.apply to ?_
    show RC (S.rs to) (hMsg (S.rs to) alive m)
    cases m with
    | prepare pm => exact RC.of_nr ((Mono.refl _).hPrepare pm) (hPrepare_nr _ pm)
    | prepareReply pm => exact hPrepareReply_rc _ alive pm
    | preAccept pm => exact hPreAccept_rc _ pm
    | preAcceptReply pm =>
      exact RC.of_nr ((Mono.refl _).hPreAcceptReply alive pm) (hPreAcceptReply_nr _ alive pm)
    | accept am => exact RC.of_nr ((Mono.refl _).hAccept am) (hAccept_nr _ am)
    | acceptReply am =>
      exact RC.of_nr ((Mono.refl _).hAcceptReply alive am) (hAcceptReply_nr _ alive am)
    | commit am => exact RC.of_nr ((Mono.refl _).hCommit alive am) (hCommit_nr _ alive am)
    | validate am => exact hValidate_rc _ am
    | validateOK vm =>
      exact RC.of_nr ((Mono.refl _).hValidateOK alive vm) (hValidateOK_nr _ alive vm)
    | waiting w => exact RC.of_nr ((Mono.refl _).hWaiting alive w) (hWaiting_nr _ alive w)
  | lose fr to m rest _ => exact hI
  | recover i alive x _ _ _ =>
    exact hI.apply i (RC.of_nr ((Mono.refl _).hRecover alive x) (hRecover_nr _ alive x))
  | beLeader i _ =>
    intro q e y c he hr
    by_cases h : q = i
    · subst h; simp only [upd_same]; exact hI q e y c he hr
    · simp only [upd_other _ _ _ _ h]; exact hI q e y c he hr

theorem crtInv_reachable : ∀ S : Sys C, Reachable S → CrtInv S :=
  reachable_induction _ (fun t p e y c h => by simp [Sys.init] at h)
    (fun _ _ hR hI hs => crtInv_step hR hI hs)


/-! ## The scan (`invalidating`) -/

/-- A state agreeing with `τ` off `x`: what `validateHere`'s callers do before it. -/
def Fx (x : InstId) (τ σ : RState C) : Prop :=
  (∀ y, y ≠ x → σ.inst y = τ.inst y) ∧ σ.crtInstance = τ.crtInstance

namespace Fx

variable {x : InstId} {τ σ : RState C}

theorem refl (τ : RState C) : Fx x τ τ := ⟨fun _ _ => rfl, rfl⟩

theorem setInst (h : Fx x τ σ) (r : InstRec C) : Fx x τ (σ.setInst x r) :=
  ⟨fun y hy => by simp only [setInst_inst, upd_other _ _ _ _ hy]; exact h.1 y hy,
   by simp only [setInst_crt]; exact h.2⟩

theorem bumpRecv (h : Fx x τ σ) (b : Int) : Fx x τ (σ.bumpRecv b) :=
  ⟨fun y hy => by simp only [bumpRecv_inst]; exact h.1 y hy, by simp only [bumpRecv_crt]; exact h.2⟩

theorem getOrDefault (h : Fx x τ σ) : Fx x τ (model.getOrDefault σ x).1 := by
  unfold model.getOrDefault
  split
  · exact h
  · exact h.setInst _

theorem modLb (h : Fx x τ σ) (f : LbRec C → LbRec C) : Fx x τ (model.modLb σ x f) := by
  unfold model.modLb
  split
  · split
    · exact h.setInst _
    · exact h
  · exact h

end Fx

theorem inDeps_false_ge {D : List Int} {y : InstId} (h : inDeps D y = false) :
    D.getD y.q (-1) + 1 ≤ (y.i : Int) := by
  unfold inDeps at h
  have e : D.getD y.q (-1) = (D[y.q]?).getD (-1) := by
    first | rfl | exact List.getD_eq_getElem?_getD ..
  rw [e]
  cases hd : D[y.q]? with
  | none => simp <;> omega
  | some d =>
    rw [hd] at h
    simp only [decide_eq_false_iff_not, Int.not_le] at h
    simp; omega

/-- `y` is reported by the scan of `σ` (the two branches of `invalidating`'s test). -/
theorem mem_invalidating {σ : RState C} {x y : InstId} {cmds : List C} {deps : List Int}
    {o : InstRec C} (hyq : y.q < nR) (hyc : (y.i : Int) ≤ σ.crtInstance y.q)
    (hD : inDeps deps y = false) (hxy : x ≠ y) (ho : σ.inst y = some o)
    (hadd : (stCOMMITTED ≤ o.status ∧ ∃ oc, o.cmds = some oc ∧ isNop oc = false ∧
        conflictBatch oc cmds = true ∧ inDeps o.deps x = false) ∨
      (¬ stCOMMITTED ≤ o.status ∧ ∃ ic, o.initCmds = some ic ∧ conflictBatch ic cmds = true ∧
        inDeps (o.initDeps.getD []) x = false)) :
    (y.q, y.i, o.status) ∈ invalidating σ x cmds deps := by
  have hge := inDeps_false_ge hD
  unfold invalidating
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap, List.mem_filter,
    decide_eq_true_eq]
  refine ⟨y.q, hyq, y.i, ⟨by omega, by omega⟩, ?_⟩
  have hne : ¬ (y.q = x.q ∧ y.i = x.i) := by
    rintro ⟨h1, h2⟩
    apply hxy
    cases x; cases y; simp_all
  have hy : (⟨y.q, y.i⟩ : InstId) = y := rfl
  simp only [hne, ↓reduceIte, hy, ho]
  rcases hadd with ⟨hs, oc, hoc, h1, h2, h3⟩ | ⟨hs, ic, hic, h2, h3⟩
  · simp [hs, hoc, h1, h2, h3]
  · simp [hs, hic, h2, h3]

/-- The scan's conclusion for one validation `(p, x, c, D, inv)` against the earlier events `L1`. -/
def VFC (S : Sys C) (p : Nat) (x : InstId) (c : List C) (D : List Int)
    (inv : List (Nat × Nat × Nat)) (L1 : List (Nat × Ev C)) : Prop :=
  ∀ y c' s' D', x ≠ y →
    ((∃ b' v', (p, Ev.preAccepted y b' c' s' D' v') ∈ L1) ∨
      ∃ b' inv', (p, Ev.validated y b' c' s' D' inv') ∈ L1) →
    conflictBatch c c' = true → inDeps D y = false → inDeps D' x = false →
    (∃ st, (y.q, y.i, st) ∈ inv) ∨
      ∃ b'' v, evAt S p (.committed y b'' v) ∧ (isNop v.cmds = true ∨ inDeps v.deps x = true)

/-- **The core**: a validation by `p` from a state `σ0` agreeing with `p`'s state of a reachable
`S` off `x` reports what `validateFinds` asks of every event of `S`. -/
theorem core [LawfulEpCmd C] (hnop : isNop (noop : List C) = true) {S : Sys C} (hR : Reachable S)
    {p : Nat} {x : InstId} {σ0 : RState C} (hF : Fx x (S.rs p) σ0) (c : List C) (D : List Int) :
    VFC S p x c D (invalidating σ0 x c D) S.evs := by
  intro y c' s' D' hxy hev hcf hD hD'
  have hpv : (∃ v, preAcc S p y c' s' D' v) ∨ validatedBy S p y c' s' D' := by
    rcases hev with ⟨b', v', h⟩ | ⟨b', inv', h⟩
    · exact Or.inl ⟨v', b', h⟩
    · exact Or.inr ⟨b', inv', h⟩
  obtain ⟨e, he, hreg, hyq⟩ : ∃ e, (p, e) ∈ S.evs ∧ e.regOf = some (y, c') ∧ y.q < nR := by
    rcases hev with ⟨b', v', h⟩ | ⟨b', inv', h⟩
    · exact ⟨_, h, rfl, ev_row_lt hR h⟩
    · exact ⟨_, h, rfl, ev_row_lt hR h⟩
  have hyc : (y.i : Int) ≤ σ0.crtInstance y.q := by
    rw [hF.2]; exact crtInv_reachable S hR p e y c' he hreg
  obtain ⟨o, ho, hpay⟩ := keepsPayload_reachable S hR p y c' s' D' hpv
  have ho0 : σ0.inst y = some o := by rw [hF.1 y (Ne.symm hxy)]; exact ho
  by_cases hs : stCOMMITTED ≤ o.status
  · have hcom := (commitEv_reachable S hR p y o ho).2 hs
    by_cases hn : isNop (o.cmds.getD []) = true
    · exact Or.inr ⟨_, _, hcom, Or.inl hn⟩
    by_cases hi : inDeps o.deps x = true
    · exact Or.inr ⟨_, _, hcom, Or.inr hi⟩
    have hoc : o.cmds = some c' := by
      rcases hpay with h | ⟨h, -⟩
      · exact h
      · rw [h] at hn; exact absurd hnop hn
    rw [hoc] at hn
    refine Or.inl ⟨o.status, mem_invalidating hyq hyc hD hxy ho0 (Or.inl ⟨hs, c', hoc, ?_, ?_, ?_⟩)⟩
    · simpa using hn
    · rw [conflictBatch_symm]; exact hcf
    · simpa using hi
  · have hK : KOf S p y := ⟨e, c', he, hreg⟩
    obtain ⟨o', ho', hic⟩ := ((payInv_reachable S hR).st p).2 y hK
    rw [ho] at ho'; cases ho'
    obtain ⟨d, hd⟩ := opt_some_of_ne (isInv_reachable S hR p y o ho hic)
    obtain ⟨ic, hic', hpv'⟩ := initRec_reachable S hR p y o d ho hd
    obtain ⟨h1, -, h3⟩ := initUnique_reachable S hR p p y ic c' o.initSeq s' d D' hpv' hpv
    refine Or.inl ⟨o.status, mem_invalidating hyq hyc hD hxy ho0 (Or.inr ⟨hs, ic, hic', ?_, ?_⟩)⟩
    · rw [h1, conflictBatch_symm]; exact hcf
    · rw [hd, h3]; exact hD'

/-! ## The steps: one validation, first, and no other pre-accept or validation in its step -/

def Ev.isV : Ev C → Bool
  | .validated .. => true
  | _ => false

/-- No validation among the outputs. -/
def NV (os : List (Out C)) : Prop := ∀ e, Out.ev e ∈ os → Ev.isV e = false

/-- The outputs are `A ++ [validation of x from σ0] ++ B`, `A` and `B` without pre-accepts or
validations, `σ0` agreeing with `τ` off `x`. -/
def VOx (τ : RState C) (x : InstId) (os : List (Out C)) : Prop :=
  ∃ (A B : List (Out C)) (b : Int) (c : List C) (s : Int) (D : List Int) (σ0 : RState C),
    Fx x τ σ0 ∧ os = A ++ Out.ev (.validated x b c s D (invalidating σ0 x c D)) :: B ∧ NR A ∧ NR B

def VO (τ : RState C) (os : List (Out C)) : Prop := NV os ∨ ∃ x, VOx τ x os

theorem NV.of_nr {os : List (Out C)} (h : NR os) : NV os := by
  intro e he
  have := h _ he
  cases e <;> first | rfl | (simp [Out.regOf, Ev.regOf] at this)

theorem NV.append {o1 o2 : List (Out C)} (h1 : NV o1) (h2 : NV o2) : NV (o1 ++ o2) :=
  fun e he => (List.mem_append.mp he).elim (h1 e) (h2 e)

theorem VOx.pre {x : InstId} {τ τ' : RState C} {os : List (Out C)} (hF : Fx x τ τ')
    (h : VOx τ' x os) : VOx τ x os := by
  obtain ⟨A, B, b, c, s, D, σ0, hF0, hos, hA, hB⟩ := h
  exact ⟨A, B, b, c, s, D, σ0, ⟨fun y hy => (hF0.1 y hy).trans (hF.1 y hy), hF0.2.trans hF.2⟩,
    hos, hA, hB⟩

theorem VOx.app {x : InstId} {τ : RState C} {os os2 : List (Out C)} (h : VOx τ x os)
    (h2 : NR os2) : VOx τ x (os ++ os2) := by
  obtain ⟨A, B, b, c, s, D, σ0, hF0, hos, hA, hB⟩ := h
  refine ⟨A, B ++ os2, b, c, s, D, σ0, hF0, by rw [hos]; simp, hA, NR.append hB h2⟩

theorem VO.of_nr {τ : RState C} {os : List (Out C)} (h : NR os) : VO τ os := Or.inl (NV.of_nr h)

theorem hValidate_vo (τ : RState C) (m : Accept C) : VO τ (hValidate τ m).2 := by
  unfold hValidate
  dsimp only
  split
  · exact Or.inl (fun e he => by cases he)
  · right
    refine ⟨m.x, [], _, m.ballot, m.command, m.seq, m.deps,
      (getOrDefault (τ.bumpRecv m.ballot) m.x).1, ((Fx.refl τ).bumpRecv _).getOrDefault, rfl,
      NR.nil, ?_⟩
    intro o ho
    simp only [List.append_eq, List.nil_append, List.mem_singleton] at ho
    subst ho; rfl

theorem hPreAccept_nv (τ : RState C) (m : PreAccept C) : NV (hPreAccept τ m).2 := by
  unfold hPreAccept
  dsimp only
  split
  · intro e he; cases he
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | he <;> cases he
    rfl

theorem hPropose_nv (τ : RState C) (alive : Nat → Bool) (props : List (Proposal C)) :
    NV (hPropose τ alive props).2 := by
  unfold hPropose
  split
  · intro e he; cases he
  · unfold startPhase1
    dsimp only
    intro e he
    simp only [List.cons_append, List.nil_append, List.mem_cons] at he
    rcases he with he | he
    · cases he; rfl
    · obtain ⟨q, _, hq⟩ := mem_sendAll.mp he; cases hq

theorem recoverFromQuorum_vo (τ : RState C) (alive : Nat → Bool) (x : InstId) :
    NV (recoverFromQuorum τ alive x).2 ∨ VOx τ x (recoverFromQuorum τ alive x).2 := by
  unfold recoverFromQuorum
  rcases hl : (τ.inst x).bind (·.lb) with _ | lb0
  · exact Or.inl (fun e he => by cases he)
  dsimp only
  split
  · exact Or.inl (NV.of_nr (recoveryCommit_nr τ alive x _ _ _))
  split
  · exact Or.inl (NV.of_nr (recoveryAccept_nr τ alive x _ _ _ _))
  split
  · exact Or.inl (NV.of_nr (recoveryAccept_nr τ alive x _ _ _ _))
  split
  · exact Or.inl (NV.of_nr (recoveryAccept_nr τ alive x _ _ _ _))
  split
  · exact Or.inl (NV.of_nr (recoveryAccept_nr τ alive x _ _ _ _))
  right
  refine ⟨[], _, _, _, _, _, _, (Fx.refl τ).modLb _, rfl, NR.nil, ?_⟩
  refine NR.append (fun o ho => ?_) (hValidateOK_nr _ alive _)
  simp only [List.append_eq, List.nil_append, List.mem_map] at ho
  obtain ⟨e, _, rfl⟩ := ho; rfl

theorem rfq_tail_vo {τ τ' : RState C} (x : InstId) (hF : Fx x τ τ') (alive : Nat → Bool) :
    VO τ ((recoverFromQuorum τ' alive x).2 ++
      (checkWaiting (recoverFromQuorum τ' alive x).1 alive).2) := by
  rcases recoverFromQuorum_vo τ' alive x with h | h
  · exact Or.inl (NV.append h (NV.of_nr (checkWaiting_nr _ alive)))
  · exact Or.inr ⟨x, (h.pre hF).app (checkWaiting_nr _ alive)⟩

theorem hPrepareReply_vo (τ : RState C) (alive : Nat → Bool) (m : PrepareReply C) :
    VO τ (hPrepareReply τ alive m).2 := by
  unfold hPrepareReply
  dsimp only
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact VO.of_nr NR.nil
  · obtain ⟨he, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    split
    · exact VO.of_nr NR.nil
    split
    · exact VO.of_nr NR.nil
    split
    · exact VO.of_nr (checkWaiting_nr _ alive)
    split
    · exact VO.of_nr NR.nil
    exact rfq_tail_vo m.x ((((Fx.refl τ).bumpRecv _).modLb _).modLb _) alive

/-! ## The system invariant -/

/-- `validateFinds` on list splits: every validation `(p, x, c, D, inv)` and the events before it. -/
def VFP (S : Sys C) : Prop :=
  ∀ L1 L2 p x b c s D inv, S.evs = L1 ++ (p, Ev.validated x b c s D inv) :: L2 →
    VFC S p x c D inv L1

def PVp (pe : Nat × Ev C) : Bool := (pe.2.regOf).isSome

theorem fm_mem {os : List (Out C)} {i q : Nat} {e : Ev C} :
    (q, e) ∈ os.filterMap (fun o => (Out.evOf o).map (i, ·)) ↔ q = i ∧ Out.ev e ∈ os := by
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨o, ho, h⟩
    cases o with
    | ev e' =>
      simp only [Out.evOf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, ho⟩
    | send _ _ => simp [Out.evOf] at h
    | repropose _ => simp [Out.evOf] at h
  · rintro ⟨rfl, h⟩; exact ⟨_, h, rfl⟩

theorem fm_cons_ev (e : Ev C) (B : List (Out C)) (i : Nat) :
    (Out.ev e :: B).filterMap (fun o => (Out.evOf o).map (i, ·)) =
      (i, e) :: B.filterMap (fun o => (Out.evOf o).map (i, ·)) := rfl

theorem fm_nr_count {A : List (Out C)} (h : NR A) (i : Nat) :
    (A.filterMap (fun o => (Out.evOf o).map (i, ·))).countP PVp = 0 := by
  rw [List.countP_eq_zero]
  rintro ⟨q, e⟩ hm
  obtain ⟨-, he⟩ := fm_mem.mp hm
  have := h _ he
  simp only [Out.regOf] at this
  simp [PVp, this]

theorem VFP.apply [LawfulEpCmd C] (hnop : isNop (noop : List C) = true) {S T : Sys C}
    (hR : Reachable S) (hI : VFP S) (hTe : T.evs = S.evs) (i : Nat) (σ : RState C)
    (os : List (Out C)) (hvo : VO (S.rs i) os) : VFP (T.apply i σ os) := by
  intro L1 L2 p x b c s D inv heq
  have hev : (T.apply i σ os).evs = S.evs ++ os.filterMap (fun o => (Out.evOf o).map (i, ·)) := by
    rw [Sys.apply_evs, hTe]
  have hmono : ∀ a ∈ S.evs, a ∈ (T.apply i σ os).evs := by
    intro a ha; rw [hev]; exact List.mem_append_left _ ha
  have transport : ∀ L, VFC S p x c D inv L → VFC (T.apply i σ os) p x c D inv L := by
    intro L h y c' s' D' a1 a2 a3 a4 a5
    rcases h y c' s' D' a1 a2 a3 a4 a5 with h | ⟨b'', v, hv, hh⟩
    · exact Or.inl h
    · exact Or.inr ⟨b'', v, hmono _ hv, hh⟩
  rw [hev] at heq
  -- the new part of the history: `M` (before the validation) and the rest
  have hnew : ∀ M, L1 = S.evs ++ M →
      os.filterMap (fun o => (Out.evOf o).map (i, ·)) = M ++ (p, Ev.validated x b c s D inv) :: L2 →
      VFC (T.apply i σ os) p x c D inv L1 := by
    intro M hL1 hN
    have hin : (p, Ev.validated x b c s D inv) ∈ os.filterMap (fun o => (Out.evOf o).map (i, ·)) := by
      rw [hN]; simp
    obtain ⟨rfl, hin2⟩ := fm_mem.mp hin
    rcases hvo with hnv | ⟨x0, A, B, b0, c0, s0, D0, σ0, hF, hos, hA, hB⟩
    · exact absurd (hnv _ hin2) (by simp [Ev.isV])
    have hmid : Ev.validated x b c s D inv =
        Ev.validated x0 b0 c0 s0 D0 (invalidating σ0 x0 c0 D0) := by
      rw [hos] at hin2
      rcases List.mem_append.mp hin2 with h | h
      · have := hA _ h; simp [Out.regOf, Ev.regOf] at this
      · rcases List.mem_cons.mp h with h | h
        · cases h; rfl
        · have := hB _ h; simp [Out.regOf, Ev.regOf] at this
    cases hmid
    have hcore := core hnop hR hF c D
    intro y c' s' D' a1 a2 a3 a4 a5
    refine transport S.evs hcore y c' s' D' a1 ?_ a3 a4 a5
    -- an event of `L1` in the new part `M` would be a second pre-accept or validation of the step
    have hcnt : (os.filterMap (fun o => (Out.evOf o).map (p, ·))).countP PVp = 1 := by
      rw [hos, List.filterMap_append, List.countP_append, fm_nr_count hA, fm_cons_ev,
        List.countP_cons, fm_nr_count hB]
      simp [PVp, Ev.regOf]
    have hold : ∀ e, (p, e) ∈ L1 → PVp (p, e) = true → (p, e) ∈ S.evs := by
      intro e he hpv
      rw [hL1] at he
      rcases List.mem_append.mp he with he | he
      · exact he
      · exfalso
        rw [hN, List.countP_append, List.countP_cons] at hcnt
        have : 0 < M.countP PVp := List.countP_pos_iff.mpr ⟨_, he, hpv⟩
        simp [PVp, Ev.regOf] at hcnt
        omega
    rcases a2 with ⟨b', v', h⟩ | ⟨b', inv', h⟩
    · exact Or.inl ⟨b', v', hold _ h rfl⟩
    · exact Or.inr ⟨b', inv', hold _ h rfl⟩
  rcases List.append_eq_append_iff.mp heq with ⟨a', hL1, hN⟩ | ⟨c'', hS, hN⟩
  · exact hnew a' hL1 hN
  · cases c'' with
    | nil =>
      simp only [List.nil_append] at hN
      simp only [List.append_nil] at hS
      exact hnew [] (by simp [hS]) hN.symm
    | cons a c3 =>
      simp only [List.cons_append, List.cons.injEq] at hN
      obtain ⟨rfl, rfl⟩ := hN
      exact transport L1 (hI L1 _ p x b c s D inv hS)

theorem vfp_step [LawfulEpCmd C] (hnop : isNop (noop : List C) = true) {S S' : Sys C}
    (hR : Reachable S) (hI : VFP S) (hs : Step S S') : VFP S' := by
  cases hs with
  | propose i alive props _ _ =>
    exact VFP.apply hnop hR hI rfl i _ _ (Or.inl (hPropose_nv (S.rs i) alive props))
  | deliver fr to alive m rest _ _ =>
    refine VFP.apply hnop hR hI (T := { S with net := upd S.net fr (upd (S.net fr) to rest) }) rfl
      to _ _ ?_
    show VO (S.rs to) (hMsg (S.rs to) alive m).2
    cases m with
    | prepare pm => exact VO.of_nr (hPrepare_nr _ pm)
    | prepareReply pm => exact hPrepareReply_vo _ alive pm
    | preAccept pm => exact Or.inl (hPreAccept_nv _ pm)
    | preAcceptReply pm => exact VO.of_nr (hPreAcceptReply_nr _ alive pm)
    | accept am => exact VO.of_nr (hAccept_nr _ am)
    | acceptReply am => exact VO.of_nr (hAcceptReply_nr _ alive am)
    | commit am => exact VO.of_nr (hCommit_nr _ alive am)
    | validate am => exact hValidate_vo _ am
    | validateOK vm => exact VO.of_nr (hValidateOK_nr _ alive vm)
    | waiting w => exact VO.of_nr (hWaiting_nr _ alive w)
  | lose fr to m rest _ => exact hI
  | recover i alive x _ _ _ => exact VFP.apply hnop hR hI rfl i _ _ (VO.of_nr (hRecover_nr _ alive x))
  | beLeader i _ => exact hI

theorem vfp_reachable [LawfulEpCmd C] (hnop : isNop (noop : List C) = true) :
    ∀ S : Sys C, Reachable S → VFP S :=
  reachable_induction _ (fun t L1 L2 p x b c s D inv h => by simp [Sys.init] at h)
    (fun _ _ hR hI hs => vfp_step hnop hR hI hs)

theorem vfp_validateFinds {S : Sys C} (h : VFP S) : validateFinds S := by
  intro p x y b c s D inv c' s' D' i j hxy hij hj hi hcf hD hD'
  obtain ⟨hjl, hjv⟩ := List.getElem?_eq_some_iff.mp hj
  have hsplit : S.evs = S.evs.take j ++ (p, Ev.validated x b c s D inv) :: S.evs.drop (j + 1) := by
    conv => lhs; rw [← List.take_append_drop j S.evs]
    rw [List.drop_eq_getElem_cons hjl, hjv]
  have hmem : ∀ a, S.evs[i]? = some a → a ∈ S.evs.take j := by
    intro a ha
    have : (S.evs.take j)[i]? = some a := by rw [List.getElem?_take_of_lt hij]; exact ha
    exact List.mem_of_getElem? this
  refine h _ _ p x b c s D inv hsplit y c' s' D' hxy ?_ hcf hD hD'
  rcases hi with ⟨b', v', h1⟩ | ⟨b', inv', h1⟩
  · exact Or.inl ⟨b', v', hmem _ h1⟩
  · exact Or.inr ⟨b', inv', hmem _ h1⟩

end VF

open VF in
/-- **`validateFinds`** (Lemma 9, an `Inv` conjunct) holds of every reachable system, for a command
type whose `noop` is a Nop (`isNop`, as Go's `state.NOOP()`). -/
theorem validateFinds_reachable [LawfulEpCmd C] (hnop : isNop (noop : List C) = true) (S : Sys C)
    (hR : Reachable S) : validateFinds S :=
  vfp_validateFinds (vfp_reachable hnop S hR)

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

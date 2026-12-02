/-
Pure facts about the EPaxos* model's handlers (`Model/State.lean`) that the heap proofs use (the part
`EpaxosStar/`'s own; `Epaxos/`'s `ModelFacts.lean` redone for the new model, plan §12.12): the
primitives as record updates (`getOrDefault_eq`, `bumpRecv_eq`, `bumpCrt_eq`, `modLb_eq`, ...), and
each delivery handler's result as a record update of its input, branch by branch: its prologue (the
`maxRecvBallot`/`crtInstance` bumps and `getOrDefault`), its early exits, and its main branch up to the
calls the Iris proofs take as specs of their own (`committedHere`, `checkWaiting`, `validateHere`,
`recoveryLB`, `recoverFromQuorum`). (`Model/Proof/Prim.lean` has each primitive's effect field by field.)
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Prim

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

/-! ## The primitives as record updates -/

/-- The record `getOrDefault` returns: the instance, or `newInstanceDefault`. -/
def instOr (σ : RState C) (x : InstId) : InstRec C := (σ.inst x).getD newInstanceDefault

theorem RState.eta_inst (σ : RState C) : { σ with inst := σ.inst } = σ := rfl

theorem upd_self {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) (h : f a = b) :
    upd f a b = f := by rw [← h]; exact upd_eta f a

theorem getOrDefault_eq (σ : RState C) (x : InstId) :
    getOrDefault σ x = ({ σ with inst := upd σ.inst x (some (instOr σ x)) }, instOr σ x) := by
  unfold getOrDefault instOr
  cases h : σ.inst x with
  | none => rfl
  | some r => simp only [Option.getD_some]; rw [upd_self _ _ _ h]

theorem instOr_of_inst {σ σ' : RState C} (h : σ'.inst = σ.inst) (x : InstId) :
    instOr σ' x = instOr σ x := by unfold instOr; rw [h]

@[simp] theorem instOr_bumpRecv (σ : RState C) (b : Int) (x : InstId) :
    instOr (σ.bumpRecv b) x = instOr σ x := instOr_of_inst (bumpRecv_inst σ b) x
@[simp] theorem instOr_bumpCrt (σ : RState C) (q : Nat) (n : Int) (x : InstId) :
    instOr (σ.bumpCrt q n) x = instOr σ x := instOr_of_inst (bumpCrt_inst σ q n) x

theorem bumpRecv_eq (σ : RState C) (b : Int) :
    σ.bumpRecv b = { σ with maxRecvBallot := if b > σ.maxRecvBallot then b else σ.maxRecvBallot } := by
  unfold RState.bumpRecv; split <;> rfl

theorem bumpCrt_eq (σ : RState C) (q : Nat) (n : Int) :
    σ.bumpCrt q n =
      { σ with crtInstance := if n > σ.crtInstance q then upd σ.crtInstance q n else σ.crtInstance } := by
  unfold RState.bumpCrt; split <;> rfl

theorem updateConflicts_eq (σ : RState C) (cmds : List C) (x : InstId) (seq : Int) :
    updateConflicts σ cmds x seq = { σ with regs := σ.regs ++ cmds.map (fun c => ⟨x, c, seq⟩) } := rfl

theorem setInst_setInst (σ : RState C) (x : InstId) (r r' : InstRec C) :
    (σ.setInst x r).setInst x r' = σ.setInst x r' := by
  simp only [RState.setInst, upd_upd_same]

theorem setInst_with (σ : RState C) (x : InstId) (r r' : InstRec C) :
    ({ σ with inst := upd σ.inst x (some r) } : RState C).setInst x r' = σ.setInst x r' := by
  simp only [RState.setInst, upd_upd_same]

/-- `modLb` on an instance with a bookkeeping. -/
theorem modLb_eq {σ : RState C} {x : InstId} {r : InstRec C} {lb : LbRec C} (hr : σ.inst x = some r)
    (hlb : r.lb = some lb) (f : LbRec C → LbRec C) :
    modLb σ x f = σ.setInst x { r with lb := some (f lb) } := by
  unfold modLb; rw [hr]; simp only [hlb]

/-- `modLb` without a bookkeeping is the identity. -/
theorem modLb_none {σ : RState C} {x : InstId} (h : (σ.inst x).bind (·.lb) = none)
    (f : LbRec C → LbRec C) : modLb σ x f = σ := by
  unfold modLb
  cases hx : σ.inst x with
  | none => rfl
  | some r =>
    rw [hx] at h
    simp only [Option.bind_some] at h
    simp only [h]

/-- `recoverOK` reads only the replica's id. -/
theorem recoverOK_id {σ σ' : RState C} (h : σ'.id = σ.id) (r : InstRec C) (x : InstId) :
    recoverOK σ' r x = recoverOK σ r x := by unfold recoverOK; rw [h]

/-! ## `handlePrepare` -/

/-- **`hPrepare`**: after the `maxRecvBallot` bump and `getOrDefault`, either the ballot is not
higher (nothing more), or the promise and the RecoverOK. -/
theorem hPrepare_eq (σ : RState C) (m : Prepare) :
    hPrepare σ m =
      let σ1 := σ.bumpRecv m.ballot
      let w := instOr σ m.x
      if m.ballot ≤ w.bal then ({ σ1 with inst := upd σ1.inst m.x (some w) }, [])
      else (σ1.setInst m.x { w with bal := m.ballot },
            [.send m.leaderId (.prepareReply (recoverOK σ { w with bal := m.ballot } m.x))]) := by
  unfold hPrepare
  simp only [getOrDefault_eq, instOr_bumpRecv]
  split
  · rfl
  · simp only [RState.setInst, upd_upd_same, recoverOK, bumpRecv_id]

/-! ## `handlePreAccept` -/

/-- The state after `handlePreAccept`'s (and `handleAccept`'s) bumps and `getOrDefault`. -/
def paPre (σ : RState C) (b : Int) (x : InstId) : RState C :=
  let σ1 := (σ.bumpRecv b).bumpCrt x.q x.i
  { σ1 with inst := upd σ1.inst x (some (instOr σ x)) }

theorem hPreAccept_eq (σ : RState C) (m : PreAccept C) :
    hPreAccept σ m =
      let σ2 := paPre σ m.ballot m.x
      let r := instOr σ m.x
      if isInitialBallot m.ballot m.x = false ∨ isInitial r.bal = false ∨ r.status ≠ stNONE then
        (σ2, [])
      else
        let (seq, deps) := updateAttributes σ2 m.command m.seq m.deps
        let st := if seq = m.seq ∧ sameDeps deps m.deps = true then stPREACCEPTED_EQ else stPREACCEPTED
        let r' := { r with cmds := some m.command, initCmds := some m.command, initSeq := m.seq,
                           initDeps := some m.deps, seq := seq, deps := deps, bal := m.ballot,
                           vbal := m.ballot, status := st }
        (updateConflicts (σ2.setInst m.x r') m.command m.x m.seq,
         [.ev (.preAccepted m.x m.ballot m.command m.seq m.deps ⟨m.command, seq, deps⟩),
          .send m.leaderId (.preAcceptReply ⟨m.x, m.ballot, m.ballot, seq, deps, st⟩)]) := by
  unfold hPreAccept paPre
  simp only [getOrDefault_eq, instOr_bumpRecv, instOr_bumpCrt]

/-- `handlePreAccept`'s early exit: the state after its prologue. -/
theorem hPreAccept_early (σ : RState C) (m : PreAccept C)
    (h : isInitialBallot m.ballot m.x = false ∨ isInitial (instOr σ m.x).bal = false ∨
      (instOr σ m.x).status ≠ stNONE) :
    hPreAccept σ m = (paPre σ m.ballot m.x, []) := by
  rw [hPreAccept_eq]; simp only [h, ite_true]

/-! ## `handleAccept` -/

theorem hAccept_eq (σ : RState C) (m : Accept C) :
    hAccept σ m =
      let σ2 := paPre σ m.ballot m.x
      let r := instOr σ m.x
      if m.ballot < r.bal then (σ2, []) else
      if r.status ≥ stCOMMITTED then (σ2, [.send m.leaderId (.acceptReply ⟨m.x, r.bal⟩)]) else
      let r' := { r with cmds := some m.command, deps := m.deps, seq := m.seq, bal := m.ballot,
                         vbal := m.ballot, status := stACCEPTED }
      (updateConflicts (σ2.setInst m.x r') m.command m.x m.seq,
       [.ev (.accepted m.x m.ballot ⟨m.command, m.seq, m.deps⟩),
        .send m.leaderId (.acceptReply ⟨m.x, m.ballot⟩)]) := by
  unfold hAccept paPre
  simp only [getOrDefault_eq, instOr_bumpRecv, instOr_bumpCrt]
  split
  · rfl
  · split <;> rfl

/-! ## `handleCommit` -/

/-- The state after `handleCommit`'s bumps (in the code's order: `crtInstance`, then
`maxRecvBallot`) and `getOrDefault`. -/
def commitPre (σ : RState C) (m : Accept C) : RState C :=
  let σ1 := (σ.bumpCrt m.x.q m.x.i).bumpRecv m.ballot
  { σ1 with inst := upd σ1.inst m.x (some (instOr σ m.x)) }

/-- The committed record. -/
def commitInst (σ : RState C) (m : Accept C) : InstRec C :=
  { instOr σ m.x with bal := m.ballot, vbal := m.ballot, cmds := some m.command, seq := m.seq,
                      deps := m.deps, status := stCOMMITTED }

theorem hCommit_eq (σ : RState C) (alive : Nat → Bool) (m : Accept C) :
    hCommit σ alive m =
      if (instOr σ m.x).status ≥ stCOMMITTED ∨ m.ballot < (instOr σ m.x).bal then
        (commitPre σ m, [])
      else
        let σ3 := updateConflicts ((commitPre σ m).setInst m.x (commitInst σ m)) m.command m.x m.seq
        let (σ4, o1) := committedHere σ3 m.x
        let (σ5, o2) := checkWaiting σ4 alive
        (σ5, [.ev (.committed m.x m.ballot ⟨m.command, m.seq, m.deps⟩)] ++ o1 ++ o2) := by
  unfold hCommit commitPre commitInst
  simp only [getOrDefault_eq, instOr_bumpRecv, instOr_bumpCrt]
  by_cases h1 : (instOr σ m.x).status ≥ stCOMMITTED
  · simp only [h1, true_or, ite_true]
  · by_cases h2 : m.ballot < (instOr σ m.x).bal
    · simp only [h1, h2, or_true, ite_true, ite_false]
    · simp only [h1, h2, or_false, ite_false]

/-- The committed record installed: what `committedHere` sees at `m.x`. -/
theorem commit_inst (σ : RState C) (m : Accept C) :
    (updateConflicts ((commitPre σ m).setInst m.x (commitInst σ m)) m.command m.x m.seq).inst =
      upd σ.inst m.x (some (commitInst σ m)) := by
  simp [commitPre, RState.setInst]

/-! ## `handleValidate`, `handleWaiting` -/

/-- The state after `handleValidate`'s bump and `getOrDefault`. -/
def valPre (σ : RState C) (m : Accept C) : RState C :=
  let σ1 := σ.bumpRecv m.ballot
  { σ1 with inst := upd σ1.inst m.x (some (instOr σ m.x)) }

theorem hValidate_eq (σ : RState C) (m : Accept C) :
    hValidate σ m =
      if (instOr σ m.x).bal ≠ m.ballot then (valPre σ m, []) else
      let (σ', ok, o) := validateHere (valPre σ m) m.x m.ballot m.command m.seq m.deps
      (σ', o ++ [.send m.leaderId (.validateOK ok)]) := by
  unfold hValidate valPre
  simp only [getOrDefault_eq, instOr_bumpRecv]

/-- The state after `handleWaiting`'s `getOrDefault` and the `waitingK` update. -/
def waitPre (σ : RState C) (m : Waiting) : RState C :=
  let r := instOr σ m.x
  if m.k > r.waitingK then σ.setInst m.x { r with waitingK := m.k }
  else { σ with inst := upd σ.inst m.x (some r) }

theorem hWaiting_eq (σ : RState C) (alive : Nat → Bool) (m : Waiting) :
    hWaiting σ alive m =
      if m.x.q ≥ nR ∨ m.x.i ≥ MAX_INSTANCE then (σ, []) else checkWaiting (waitPre σ m) alive := by
  unfold hWaiting waitPre
  simp only [getOrDefault_eq]
  split
  · rfl
  · simp only [setInst_with]

/-! ## The replies' early exits -/

theorem hPreAcceptReply_none (σ : RState C) (alive : Nat → Bool) (m : PreAcceptReply)
    (h : (σ.inst m.x).bind (·.lb) = none) : hPreAcceptReply σ alive m = (σ, []) := by
  unfold hPreAcceptReply
  cases hx : σ.inst m.x with
  | none => rfl
  | some r =>
    rw [hx] at h; simp only [Option.bind_some] at h
    simp only [h]

theorem hAcceptReply_none (σ : RState C) (alive : Nat → Bool) (m : AcceptReply)
    (h : (σ.inst m.x).bind (·.lb) = none) : hAcceptReply σ alive m = (σ, []) := by
  unfold hAcceptReply
  cases hx : σ.inst m.x with
  | none => rfl
  | some r =>
    rw [hx] at h; simp only [Option.bind_some] at h
    simp only [h]

/-- `handleValidateOK` and `handlePrepareReply` on an overtaken (or absent) recovery: the state
`recoveryLB` leaves after the bump. -/
theorem hValidateOK_none (σ σ' : RState C) (alive : Nat → Bool) (m : ValidateOK)
    (h : recoveryLB (σ.bumpRecv m.ballot) m.x m.ballot = (σ', none)) :
    hValidateOK σ alive m = (σ', []) := by
  unfold hValidateOK; simp only [h]

theorem hPrepareReply_none (σ σ' : RState C) (alive : Nat → Bool) (m : PrepareReply C)
    (h : recoveryLB (σ.bumpRecv m.ballot) m.x m.ballot = (σ', none)) :
    hPrepareReply σ alive m = (σ', []) := by
  unfold hPrepareReply; simp only [h]

/-! ## `committedHere` -/

/-- `committedHere`: the re-proposal of a Nop-committed batch of this replica's, or nothing. -/
theorem committedHere_eq (σ : RState C) (x : InstId) :
    committedHere σ x =
      match σ.inst x with
      | some r =>
        match r.lb.bind (·.clientProposals) with
        | some ps =>
          if x.q = σ.id ∧ isNop (r.cmds.getD []) = true then
            (σ.setInst x { r with lb := r.lb.map (fun lb => { lb with clientProposals := none }) },
             ps.map .repropose)
          else (σ, [])
        | none => (σ, [])
      | none => (σ, []) := by
  unfold committedHere
  cases hx : σ.inst x with
  | none => rfl
  | some r =>
    simp only
    cases hlb : r.lb with
    | none => simp only [Option.bind_none]; split <;> rfl
    | some lb =>
      simp only [Option.bind_some, Option.map_some]
      cases hp : lb.clientProposals with
      | none => split <;> rfl
      | some ps => rfl

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

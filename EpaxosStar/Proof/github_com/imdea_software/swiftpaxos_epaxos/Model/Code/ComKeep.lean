/-
Committed records are kept (notes/epaxos-optimized-quorum-plan.md §12.4; what the executor needs of
the protocol besides Agreement and Visibility): every protocol step keeps every record at status
COMMITTED or above at COMMITTED or above, with the same `cmds`, `seq` and `deps` (`CK`), for every
reachable system. (Its bookkeeping may change: `committedHere` drops `clientProposals`, `hRecover`
installs a new one.)

Why: every write of a record's value or status is guarded by "not committed" (`hPreAccept`: status
NONE; `hAccept`, `hCommit`, `hPreAcceptReply`, `hAcceptReply`: the explicit test; the recovery
helpers `recoveryAccept[Nop]`/`recoveryCommit`/`validateHere` of a recovery: `recoveryLB` returned
a live bookkeeping, so not committed; `startPhase1`: a fresh instance, `ownRowFresh`), except
`hValidate`'s `validateHere`, which writes `cmds` of a record at the promised ballot: there the
record is undecided (`VInv.vm`, `Valid.lean`). Every other write keeps status, value and `vbal`
(`hPrepare`, `hRecover`, `committedHere`, `modLb`, `waitingK`). In the style of `Status.lean`.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Recorded

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

/-- `r` is committed with `r0`'s value. -/
def comRec (r0 r : InstRec C) : Prop :=
  stCOMMITTED ≤ r.status ∧ r.cmds = r0.cmds ∧ r.seq = r0.seq ∧ r.deps = r0.deps

/-- `x` is held committed. -/
def isCom (σ : RState C) (x : InstId) : Prop := ∃ r, σ.inst x = some r ∧ stCOMMITTED ≤ r.status

/-- Every committed record of `τ` is in `σ`, committed with the same value. -/
def CK (τ σ : RState C) : Prop :=
  ∀ x r0, τ.inst x = some r0 → stCOMMITTED ≤ r0.status → ∃ r, σ.inst x = some r ∧ comRec r0 r

namespace CK

variable {τ σ υ : RState C}

theorem refl (σ : RState C) : CK σ σ := fun _ r0 h hs => ⟨r0, h, hs, rfl, rfl, rfl⟩

theorem trans (h : CK τ σ) (h' : CK σ υ) : CK τ υ := by
  intro x r0 hx hs
  obtain ⟨r1, h1, hs1, c1, s1, d1⟩ := h x r0 hx hs
  obtain ⟨r2, h2, hs2, c2, s2, d2⟩ := h' x r1 h1 hs1
  exact ⟨r2, h2, hs2, c2.trans c1, s2.trans s1, d2.trans d1⟩

theorem of_inst (h : CK τ σ) {σ' : RState C} (hi : σ'.inst = σ.inst) : CK τ σ' := by
  intro x r0 hx hs; rw [hi]; exact h x r0 hx hs

theorem bumpRecv (h : CK τ σ) (b : Int) : CK τ (σ.bumpRecv b) := h.of_inst (by simp)
theorem bumpCrt (h : CK τ σ) (q : Nat) (n : Int) : CK τ (σ.bumpCrt q n) := h.of_inst (by simp)
theorem updateConflicts (h : CK τ σ) (cmds : List C) (x : InstId) (seq : Int) :
    CK τ (model.updateConflicts σ cmds x seq) := h.of_inst rfl
theorem waitingRecoveries (h : CK τ σ) (l : List InstId) :
    CK τ { σ with waitingRecoveries := l } := h.of_inst rfl
theorem crtSet (h : CK τ σ) (f : Nat → Int) : CK τ { σ with crtInstance := f } := h.of_inst rfl

theorem setInst (h : CK τ σ) (x : InstId) (r : InstRec C)
    (hs : ∀ r0, σ.inst x = some r0 → stCOMMITTED ≤ r0.status → comRec r0 r) :
    CK τ (σ.setInst x r) := by
  intro y r0 hy hs0
  obtain ⟨r1, h1, hc1⟩ := h y r0 hy hs0
  by_cases he : y = x
  · subst he
    obtain ⟨hc, hcm, hsq, hdp⟩ := hs r1 h1 hc1.1
    exact ⟨r, by simp, hc, hcm.trans hc1.2.1, hsq.trans hc1.2.2.1, hdp.trans hc1.2.2.2⟩
  · exact ⟨r1, by simp [he, h1], hc1⟩

theorem setInst_keep (h : CK τ σ) {x : InstId} {r0 : InstRec C} (hx : σ.inst x = some r0)
    (r : InstRec C) (hst : r.status = r0.status) (hc : r.cmds = r0.cmds) (hq : r.seq = r0.seq)
    (hd : r.deps = r0.deps) : CK τ (σ.setInst x r) :=
  h.setInst x r (fun r1 h1 hs => by
    rw [hx] at h1; cases h1; exact ⟨by rw [hst]; exact hs, hc, hq, hd⟩)

theorem setInst_ncom (h : CK τ σ) (x : InstId) (r : InstRec C) (hu : ¬ isCom σ x) :
    CK τ (σ.setInst x r) :=
  h.setInst x r (fun r1 h1 hs => absurd ⟨r1, h1, hs⟩ hu)

theorem getOrDefault (h : CK τ σ) (x : InstId) : CK τ (model.getOrDefault σ x).1 := by
  unfold model.getOrDefault
  split
  · exact h
  · rename_i hn
    exact h.setInst_ncom _ _ (fun ⟨r, hr, _⟩ => by rw [hn] at hr; cases hr)

theorem modLb (h : CK τ σ) (x : InstId) (f : LbRec C → LbRec C) : CK τ (model.modLb σ x f) := by
  unfold model.modLb
  split
  · rename_i r hr
    split
    · exact h.setInst_keep hr _ rfl rfl rfl rfl
    · exact h
  · exact h

theorem waitingK (h : CK τ σ) (x : InstId) (k : Int) :
    CK τ (match σ.inst x with
      | some r => if k > r.waitingK then σ.setInst x { r with waitingK := k } else σ
      | none => σ) := by
  split
  · rename_i r hr
    split
    · exact h.setInst_keep hr _ rfl rfl rfl rfl
    · exact h
  · exact h

end CK

/-! ## "Not committed" across the primitives -/

theorem ncom_of_inst {σ σ' : RState C} {x : InstId} (hu : ¬ isCom σ x)
    (h : ∀ r, σ'.inst x = some r → ∃ r0, σ.inst x = some r0 ∧ r0.status = r.status) :
    ¬ isCom σ' x := by
  rintro ⟨r, hr, hs⟩
  obtain ⟨r0, h0, he⟩ := h r hr
  exact hu ⟨r0, h0, by rw [he]; exact hs⟩

theorem ncom_modLb {σ : RState C} {x : InstId} (hu : ¬ isCom σ x) (y : InstId)
    (f : LbRec C → LbRec C) : ¬ isCom (modLb σ y f) x := by
  refine ncom_of_inst hu (fun r hr => ?_)
  unfold modLb at hr
  split at hr
  · rename_i r1 hr1
    split at hr
    · simp only [setInst_inst, upd_apply] at hr
      split at hr
      · cases hr; rename_i he; subst he; exact ⟨r1, hr1, rfl⟩
      · exact ⟨r, hr, rfl⟩
    · exact ⟨r, hr, rfl⟩
  · exact ⟨r, hr, rfl⟩

theorem ncom_getOrDefault {σ : RState C} {x : InstId} (hu : ¬ isCom σ x) (y : InstId) :
    ¬ isCom (getOrDefault σ y).1 x := by
  rintro ⟨r, hr, hs⟩
  unfold getOrDefault at hr
  split at hr
  · exact hu ⟨r, hr, hs⟩
  · simp only [setInst_inst, upd_apply] at hr
    split at hr
    · cases hr; simp [newInstanceDefault, stNONE, stCOMMITTED] at hs
    · exact hu ⟨r, hr, hs⟩

theorem recoveryLB_ncom {σ σ' : RState C} {x : InstId} {b : Int} {lb : LbRec C}
    (h : recoveryLB σ x b = (σ', some lb)) : ¬ isCom σ' x := by
  obtain ⟨he, r, hr, -, -, -, -, hlt⟩ := recoveryLB_some h
  subst he
  rintro ⟨r', hr', hs⟩
  rw [hr] at hr'; cases hr'; omega

/-! ## The building blocks -/

theorem committedHere_ck (τ : RState C) (x : InstId) : CK τ (committedHere τ x).1 := by
  unfold committedHere
  repeat' split
  all_goals first
    | exact CK.refl τ
    | skip
  rename_i r hr _ _ lb hlb _ ps _
  exact (CK.refl τ).setInst_keep hr _ rfl rfl rfl rfl

theorem recoveryAccept_ck {τ : RState C} {x : InstId} (hu : ¬ isCom τ x) (alive : Nat → Bool)
    (cmds : List C) (seq : Int) (deps : List Int) (fv : Bool) :
    CK τ (recoveryAccept τ alive x cmds seq deps fv).1 := by
  unfold recoveryAccept
  split
  · split
    · exact (((CK.refl τ).setInst_ncom _ _ hu).bumpCrt _ _).updateConflicts _ _ _
    · exact CK.refl τ
  · exact CK.refl τ

theorem recoveryAcceptNop_ck {τ : RState C} {x : InstId} (hu : ¬ isCom τ x) (alive : Nat → Bool) :
    CK τ (recoveryAcceptNop τ alive x).1 := recoveryAccept_ck hu alive _ _ _ _

theorem recoveryCommit_ck {τ : RState C} {x : InstId} (hu : ¬ isCom τ x) (alive : Nat → Bool)
    (cmds : List C) (seq : Int) (deps : List Int) :
    CK τ (recoveryCommit τ alive x cmds seq deps).1 := by
  unfold recoveryCommit
  split
  · split
    · dsimp only
      exact ((((CK.refl τ).setInst_ncom _ _ hu).bumpCrt _ _).updateConflicts _ _ _).trans
        (committedHere_ck _ x)
    · exact CK.refl τ
  · exact CK.refl τ

theorem endWait_ck {τ : RState C} {x : InstId} (hu : ¬ isCom τ x) (alive : Nat → Bool)
    {p : RState C × List (Out C)} (he : endWait τ alive x = some p) : CK τ p.1 := by
  unfold endWait at he
  dsimp only at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (injection he with he; subst he
       first
         | exact recoveryCommit_ck hu alive _ _ _
         | exact recoveryAccept_ck hu alive _ _ _ _
         | exact recoveryAcceptNop_ck hu alive)

theorem recoveryLB_ck (τ : RState C) (x : InstId) (b : Int) : CK τ (recoveryLB τ x b).1 := by
  rcases hh : recoveryLB τ x b with ⟨τ', _ | lb⟩
  · rcases recoveryLB_none hh with rfl | ⟨r, lb, hr, hlb, rfl⟩
    · exact CK.refl _
    · exact (CK.refl _).setInst_keep hr _ rfl rfl rfl rfl
  · rw [(recoveryLB_some hh).1]; exact CK.refl _

theorem recoveryLB_ck_of {τ τ' : RState C} {x : InstId} {b : Int} {o : Option (LbRec C)}
    (hh : recoveryLB τ x b = (τ', o)) : CK τ τ' := by
  have := recoveryLB_ck τ x b; rw [hh] at this; exact this

theorem checkWaitingPass_ck (τ : RState C) (alive : Nat → Bool) :
    CK τ (checkWaitingPass τ alive).1 := by
  unfold checkWaitingPass
  dsimp only
  have key := foldl_inv
    (fun acc : RState C × List (Out C) × List InstId × Bool => CK τ acc.1)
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
    τ.waitingRecoveries (τ, [], [], false) (CK.refl τ) ?_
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
          exact hacc.trans (recoveryLB_ck_of hr)
        · dsimp only
          have hu := recoveryLB_ncom hr
          have he2 := (recoveryLB_some hr).1
          subst he2
          rcases he : endWait σ2 alive iid with _ | ⟨σ3, o⟩
          · exact hacc
          · try dsimp only
            exact (hacc.trans (endWait_ck hu alive he)).modLb iid _

theorem checkWaitingN_ck (alive : Nat → Bool) (k : Nat) (τ : RState C) :
    CK τ (checkWaitingN alive k τ).1 := by
  induction k generalizing τ with
  | zero => exact CK.refl τ
  | succ k ih =>
    unfold checkWaitingN
    dsimp only
    split
    · exact (checkWaitingPass_ck τ alive).trans (ih _)
    · exact checkWaitingPass_ck τ alive

theorem checkWaiting_ck (τ : RState C) (alive : Nat → Bool) : CK τ (checkWaiting τ alive).1 :=
  checkWaitingN_ck alive _ τ

theorem validateHere_ck {τ : RState C} {x : InstId} (hu : ¬ isCom τ x) (b : Int) (cmds : List C)
    (seq : Int) (deps : List Int) : CK τ (validateHere τ x b cmds seq deps).1 := by
  unfold validateHere
  dsimp only
  exact ((((CK.refl τ).getOrDefault x).setInst_ncom _ _ (ncom_getOrDefault hu x)).bumpCrt _ _).updateConflicts _ _ _

/-! ## The handlers -/

theorem hPrepare_ck (τ : RState C) (m : Prepare) : CK τ (hPrepare τ m).1 := by
  unfold hPrepare
  dsimp only
  have h0 := ((CK.refl τ).bumpRecv m.ballot).getOrDefault m.x
  have h2 := Mono.getOrDefault_snd_eq (τ.bumpRecv m.ballot) m.x
  split
  · exact h0
  · exact h0.setInst_keep h2 _ rfl rfl rfl rfl

theorem hValidate_ck (τ : RState C) (m : Accept C)
    (hv : ∀ r, τ.inst m.x = some r → r.bal = m.ballot → r.status < stACCEPTED) :
    CK τ (hValidate τ m).1 := by
  unfold hValidate
  dsimp only
  have h0 := ((CK.refl τ).bumpRecv m.ballot).getOrDefault m.x
  have h2 := Mono.getOrDefault_snd_eq (τ.bumpRecv m.ballot) m.x
  split
  · exact h0
  · rename_i hb
    refine h0.trans (validateHere_ck ?_ m.ballot m.command m.seq m.deps)
    rintro ⟨r, hr, hs⟩
    rw [h2] at hr; cases hr
    rcases getOrDefault_cases (τ.bumpRecv m.ballot) m.x with h | ⟨_, h⟩
    · simp only [bumpRecv_inst] at h
      have := hv _ h (by simpa using hb)
      simp [stACCEPTED, stCOMMITTED] at this hs; omega
    · rw [h] at hs; simp [newInstanceDefault, stNONE, stCOMMITTED] at hs

theorem hWaiting_ck (τ : RState C) (alive : Nat → Bool) (m : Waiting) :
    CK τ (hWaiting τ alive m).1 := by
  unfold hWaiting
  dsimp only
  split
  · exact CK.refl τ
  · have h1 := (CK.refl τ).getOrDefault m.x
    have h2 := Mono.getOrDefault_snd_eq τ m.x
    have h3 : CK τ (if m.k > (getOrDefault τ m.x).2.waitingK then
        (getOrDefault τ m.x).1.setInst m.x { (getOrDefault τ m.x).2 with waitingK := m.k }
        else (getOrDefault τ m.x).1) := by
      split
      · exact h1.setInst_keep h2 _ rfl rfl rfl rfl
      · exact h1
    exact h3.trans (checkWaiting_ck _ alive)

theorem hCommit_ck (τ : RState C) (alive : Nat → Bool) (m : Accept C) :
    CK τ (hCommit τ alive m).1 := by
  unfold hCommit
  dsimp only
  have h0 := (((CK.refl τ).bumpCrt m.x.q m.x.i).bumpRecv m.ballot).getOrDefault m.x
  have h2 := Mono.getOrDefault_snd_eq ((τ.bumpCrt m.x.q m.x.i).bumpRecv m.ballot) m.x
  split
  · exact h0
  · rename_i hnc
    split
    · exact h0
    · have hu : ¬ isCom (getOrDefault ((τ.bumpCrt m.x.q m.x.i).bumpRecv m.ballot) m.x).1 m.x :=
        fun ⟨r1, h1, hs⟩ => by rw [h2] at h1; cases h1; exact hnc hs
      exact (((h0.setInst_ncom _ _ hu).updateConflicts _ _ _).trans (committedHere_ck _ _)).trans
        (checkWaiting_ck _ alive)

theorem hAccept_ck (τ : RState C) (m : Accept C) : CK τ (hAccept τ m).1 := by
  unfold hAccept
  dsimp only
  have h0 := (((CK.refl τ).bumpRecv m.ballot).bumpCrt m.x.q m.x.i).getOrDefault m.x
  have h2 := Mono.getOrDefault_snd_eq ((τ.bumpRecv m.ballot).bumpCrt m.x.q m.x.i) m.x
  split
  · exact h0
  · split
    · exact h0
    · rename_i hnc
      have hu : ¬ isCom (getOrDefault ((τ.bumpRecv m.ballot).bumpCrt m.x.q m.x.i) m.x).1 m.x :=
        fun ⟨r1, h1, hs⟩ => by rw [h2] at h1; cases h1; exact hnc hs
      exact (h0.setInst_ncom _ _ hu).updateConflicts _ _ _

theorem hAcceptReply_ck (τ : RState C) (alive : Nat → Bool) (m : AcceptReply) :
    CK τ (hAcceptReply τ alive m).1 := by
  unfold hAcceptReply
  split
  · exact CK.refl τ
  · rename_i r hr
    split
    · exact CK.refl τ
    · have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have h0 := (CK.refl τ).bumpRecv m.ballot
      dsimp only
      split
      · exact h0
      rename_i hnc
      have hu : ¬ isCom (τ.bumpRecv m.ballot) m.x :=
        fun ⟨r1, h1, hs⟩ => by rw [hr'] at h1; cases h1; exact hnc (Or.inr hs)
      split
      · exact h0
      split
      · exact h0
      split
      · exact ((h0.setInst_ncom _ _ hu).trans (committedHere_ck _ _)).trans
          (checkWaiting_ck _ alive)
      · exact h0.setInst_ncom _ _ hu

theorem hPreAcceptReply_ck (τ : RState C) (alive : Nat → Bool) (m : PreAcceptReply) :
    CK τ (hPreAcceptReply τ alive m).1 := by
  unfold hPreAcceptReply
  split
  · exact CK.refl τ
  · rename_i r hr
    split
    · exact CK.refl τ
    · have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have h0 := (CK.refl τ).bumpRecv m.ballot
      dsimp only
      split
      · exact h0
      rename_i hnc
      have hu : ¬ isCom (τ.bumpRecv m.ballot) m.x :=
        fun ⟨r1, h1, hs⟩ => by rw [hr'] at h1; cases h1; exact hnc hs
      split
      · exact h0
      split
      · exact h0
      split
      · exact h0
      split
      · exact h0
      split
      · exact ((h0.setInst_ncom _ _ hu).trans (committedHere_ck _ _)).trans
          (checkWaiting_ck _ alive)
      split
      · exact h0.setInst_ncom _ _ hu
      · exact h0.setInst_ncom _ _ hu

theorem hValidateOK_ck (τ : RState C) (alive : Nat → Bool) (m : ValidateOK) :
    CK τ (hValidateOK τ alive m).1 := by
  unfold hValidateOK
  dsimp only
  have h0 := (CK.refl τ).bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact h0.trans (recoveryLB_ck_of hr)
  · have hu := recoveryLB_ncom hr
    obtain ⟨he, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hm := h0.modLb m.x (fun _ => { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv })
    have hu1 := ncom_modLb hu m.x (fun _ => { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv })
    split
    · exact h0
    split
    · exact h0
    split
    · exact hm
    have hm2 := hm.modLb m.x (fun lb => { lb with validating := false })
    have hu2 := ncom_modLb hu1 m.x (fun lb => { lb with validating := false })
    split
    · first | exact hm2.trans (recoveryAccept_ck hu2 alive _ _ _ _) | exact hm2.trans (recoveryAcceptNop_ck hu2 alive)
    split
    · first | exact hm2.trans (recoveryAccept_ck hu2 alive _ _ _ _) | exact hm2.trans (recoveryAcceptNop_ck hu2 alive)
    have hm3 := hm2.modLb m.x (fun lb => { lb with waiting := true })
    exact ((hm3.waitingK m.x _).waitingRecoveries _).trans (checkWaiting_ck _ alive)

theorem recoverFromQuorum_ck {τ : RState C} {x : InstId} (hu : ¬ isCom τ x) (alive : Nat → Bool) :
    CK τ (recoverFromQuorum τ alive x).1 := by
  unfold recoverFromQuorum
  split
  · exact CK.refl τ
  · dsimp only
    split
    · exact recoveryCommit_ck hu alive _ _ _
    split
    · first | exact recoveryAccept_ck hu alive _ _ _ _ | exact recoveryAcceptNop_ck hu alive
    split
    · first | exact recoveryAccept_ck hu alive _ _ _ _ | exact recoveryAcceptNop_ck hu alive
    split
    · first | exact recoveryAccept_ck hu alive _ _ _ _ | exact recoveryAcceptNop_ck hu alive
    split
    · first | exact recoveryAccept_ck hu alive _ _ _ _ | exact recoveryAcceptNop_ck hu alive
    exact (((CK.refl τ).modLb x _).trans (validateHere_ck (ncom_modLb hu x _) _ _ _ _)).trans
      (hValidateOK_ck _ alive _)

theorem hPrepareReply_ck (τ : RState C) (alive : Nat → Bool) (m : PrepareReply C) :
    CK τ (hPrepareReply τ alive m).1 := by
  unfold hPrepareReply
  dsimp only
  have h0 := (CK.refl τ).bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact h0.trans (recoveryLB_ck_of hr)
  · have hu := recoveryLB_ncom hr
    obtain ⟨he, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hm := h0.modLb m.x (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] })
    have hu1 := ncom_modLb hu m.x (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] })
    split
    · exact h0
    split
    · exact h0
    split
    · exact hm.trans (checkWaiting_ck _ alive)
    split
    · exact hm
    have hm2 := hm.modLb m.x
      (fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length })
    have hu2 := ncom_modLb hu1 m.x
      (fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length })
    exact (hm2.trans (recoverFromQuorum_ck hu2 alive)).trans (checkWaiting_ck _ alive)

theorem hRecover_ck (τ : RState C) (alive : Nat → Bool) (x : InstId) :
    CK τ (hRecover τ alive x).1 := by
  unfold hRecover
  have key : ∀ (τ0 : RState C) (r0 : InstRec C) (stop : Bool), CK τ τ0 → τ0.inst x = some r0 →
      CK τ (if stop = true then (τ0, ([] : List (Out C))) else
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
      · exact h0.setInst_keep hr0 _ rfl rfl rfl rfl
  rcases hh : τ.inst x with _ | r0
  · exact key _ _ _ ((CK.refl τ).setInst_ncom _ _ (fun ⟨r, hr, _⟩ => by rw [hh] at hr; cases hr))
      (by simp)
  · exact key _ _ _ (CK.refl τ) hh

theorem hPreAccept_ck (τ : RState C) (m : PreAccept C) : CK τ (hPreAccept τ m).1 := by
  unfold hPreAccept
  dsimp only
  have h0 := (((CK.refl τ).bumpRecv m.ballot).bumpCrt m.x.q m.x.i).getOrDefault m.x
  have h2 := Mono.getOrDefault_snd_eq ((τ.bumpRecv m.ballot).bumpCrt m.x.q m.x.i) m.x
  split
  · exact h0
  · rename_i hc
    simp only [not_or, Bool.not_eq_false, ne_eq, Classical.not_not] at hc
    refine (h0.setInst_ncom _ _ ?_).updateConflicts _ _ _
    rintro ⟨r1, h1, hs⟩
    rw [h2] at h1; cases h1; rw [hc.2.2] at hs; simp [stCOMMITTED, stNONE] at hs

theorem hPropose_ck (τ : RState C) (alive : Nat → Bool) (props : List (Proposal C))
    (hlow : -1 ≤ τ.crtInstance τ.id)
    (hfr : ∀ i : Nat, (i : Int) > τ.crtInstance τ.id → τ.inst ⟨τ.id, i⟩ = none) :
    CK τ (hPropose τ alive props).1 := by
  unfold hPropose
  split
  · exact CK.refl τ
  · unfold startPhase1
    dsimp only
    have h1 : τ.inst ⟨τ.id, (τ.crtInstance τ.id + 1).toNat⟩ = none :=
      hfr _ (by rw [Int.toNat_of_nonneg (by omega)]; omega)
    exact (((CK.refl τ).crtSet _).setInst_ncom _ _
      (fun ⟨r, hr, _⟩ => by simp [h1] at hr)).updateConflicts _ _ _

theorem hMsg_ck (τ : RState C) (alive : Nat → Bool) (m : Msg C)
    (hv : ∀ a, m = .validate a → ∀ r, τ.inst a.x = some r → r.bal = a.ballot →
      r.status < stACCEPTED) : CK τ (hMsg τ alive m).1 := by
  cases m with
  | prepare m => exact hPrepare_ck τ m
  | prepareReply m => exact hPrepareReply_ck τ alive m
  | preAccept m => exact hPreAccept_ck τ m
  | preAcceptReply m => exact hPreAcceptReply_ck τ alive m
  | accept m => exact hAccept_ck τ m
  | acceptReply m => exact hAcceptReply_ck τ alive m
  | commit m => exact hCommit_ck τ alive m
  | validate m => exact hValidate_ck τ m (hv m rfl)
  | validateOK m => exact hValidateOK_ck τ alive m
  | waiting m => exact hWaiting_ck τ alive m

/-! ## Every step, every reachable system -/

theorem step_ck {S S' : Sys C} (hR : Reachable S) (hs : Step S S') (p : Nat) :
    CK (S.rs p) (S'.rs p) := by
  have hN := namesInv_reachable S hR
  cases hs with
  | propose i alive props hi _ _ =>
    simp only [Sys.apply_rs, upd_apply]
    split
    · rename_i he; subst he
      refine hPropose_ck _ alive props (by rw [hN.id p]; exact hN.low p p) (fun n hn => ?_)
      rw [hN.id p] at hn ⊢
      exact ownRowFresh_reachable S hR p n hi hn
    · exact CK.refl _
  | deliver fr to alive m rest _ hnet =>
    have hV := vInv_reachable S hR
    simp only [Sys.apply_rs, upd_apply]
    split
    · rename_i he; subst he
      exact hMsg_ck _ alive m (fun a ha r hr hb => by
        subst ha; exact hV.vm fr p a r (by rw [hnet]; exact List.mem_cons_self ..) hr hb)
    · exact CK.refl _
  | lose => exact CK.refl _
  | recover i alive x _ _ _ =>
    simp only [Sys.apply_rs, upd_apply]
    split
    · rename_i he; subst he; exact hRecover_ck _ alive x
    · exact CK.refl _
  | beLeader i _ =>
    by_cases h : p = i
    · subst h; exact (CK.refl _).of_inst (by simp)
    · simp only [upd_other _ _ _ _ h]; exact CK.refl _

theorem reachC_trans {S S' S'' : Sys C} (h : Reach S S') (h' : Reach S' S'') : Reach S S'' := by
  induction h' with
  | refl => exact h
  | step _ _ _ hs ih => exact Reach.step _ _ _ ih hs

/-- **Committed records are kept** along every run from a reachable system. -/
theorem reach_ck {S S' : Sys C} (hR : Reachable S) (h : Reach S S') (p : Nat) :
    CK (S.rs p) (S'.rs p) := by
  induction h with
  | refl => exact CK.refl _
  | step S1 S2 h12 hs ih =>
    obtain ⟨t, h0⟩ := hR
    exact ih.trans (step_ck ⟨t, reachC_trans h0 h12⟩ hs p)

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

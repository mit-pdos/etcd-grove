/-
**A-init** (notes/epaxos-optimized-quorum-plan.md §11.2): a replica's record of `x` with
`initDeps = some d` holds `initCmds = some c`, and the replica pre-accepted or validated `x` with
`(c, initSeq, d)`; a record at PREACCEPTED(_EQ) was pre-accepted by its replica with reported value
`valOf r` and initial attributes `(initSeq, initDeps)`.

Only `startPhase1`, `hPreAccept` and `validateHere` write the `init*` fields, each logging the event
with those values in the same atom; only the first two set PREACCEPTED(_EQ), with `valOf` of the new
record as the event's reported value. `validateHere` keeps the status, `seq` and `deps`, and at a
record at PREACCEPTED(_EQ) its triple is the record's (both are the owner's, `InitInv`'s `IRec`, and
the owner's is unique, `initUnique`), so the pre-accept event still describes the record.

Per block: `AR E σ` (every record's facts, events read through `E`, the final system's events of the
replica), as `Unique.lean`'s `IRecs`; the blocks that log a pre-accept or validation take their
events' membership in `E` (`AO`), and `validateHere`'s callers `IRecs P` with `P` unique.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Payload

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

/-- A record of `x` and its replica's events `E`. -/
def ARec (E : Ev C → Prop) (x : InstId) (r : InstRec C) : Prop :=
  (∀ d, r.initDeps = some d → ∃ c, r.initCmds = some c ∧
    ((∃ b v, E (.preAccepted x b c r.initSeq d v)) ∨ ∃ b inv, E (.validated x b c r.initSeq d inv))) ∧
  (isPreAccepted r.status = true → ∃ c d b, r.initCmds = some c ∧ r.initDeps = some d ∧
    E (.preAccepted x b c r.initSeq d (valOf r)))

def AR (E : Ev C → Prop) (σ : RState C) : Prop := ∀ x r, σ.inst x = some r → ARec E x r

/-- The block's events are in `E`. -/
def AO (E : Ev C → Prop) (os : List (Out C)) : Prop := ∀ e, Out.ev e ∈ os → E e

/-- `P` names at most one triple per instance. -/
def PUnique (P : InstId → List C → Int → List Int → Prop) : Prop :=
  ∀ x c s d c' s' d', P x c s d → P x c' s' d' → c = c' ∧ s = s' ∧ d = d'

section Basics

variable {E : Ev C → Prop}

theorem ARec.mono {E' : Ev C → Prop} (hE : ∀ e, E e → E' e) {x : InstId} {r : InstRec C}
    (h : ARec E x r) : ARec E' x r := by
  refine ⟨fun d hd => ?_, fun hp => ?_⟩
  · obtain ⟨c, hc, h1⟩ := h.1 d hd
    refine ⟨c, hc, ?_⟩
    rcases h1 with ⟨b, v, h1⟩ | ⟨b, inv, h1⟩
    · exact Or.inl ⟨b, v, hE _ h1⟩
    · exact Or.inr ⟨b, inv, hE _ h1⟩
  · obtain ⟨c, d, b, h1, h2, h3⟩ := h.2 hp
    exact ⟨c, d, b, h1, h2, hE _ h3⟩

theorem ARec.same {x : InstId} {r1 r : InstRec C} (h : ARec E x r1) (hs : r.status = r1.status)
    (hc : r.cmds = r1.cmds) (hseq : r.seq = r1.seq) (hdeps : r.deps = r1.deps)
    (hic : r.initCmds = r1.initCmds) (his : r.initSeq = r1.initSeq)
    (hid : r.initDeps = r1.initDeps) : ARec E x r := by
  have hv : valOf r = valOf r1 := by simp only [valOf, hc, hseq, hdeps]
  unfold ARec; rw [hs, hic, his, hid, hv]; exact h

theorem ARec.dec {x : InstId} {r1 r : InstRec C} (h : ARec E x r1)
    (hic : r.initCmds = r1.initCmds) (his : r.initSeq = r1.initSeq)
    (hid : r.initDeps = r1.initDeps) (hs : isPreAccepted r.status = false) : ARec E x r := by
  refine ⟨fun d hd => ?_, fun hp => by rw [hs] at hp; cases hp⟩
  rw [hid] at hd
  rw [hic, his]
  exact h.1 d hd

theorem arec_default (x : InstId) : ARec E x (newInstanceDefault : InstRec C) :=
  ⟨fun d hd => by simp [newInstanceDefault] at hd, fun hp => by
    simp [newInstanceDefault, isPreAccepted, stNONE, stPREACCEPTED, stPREACCEPTED_EQ] at hp⟩

namespace AR

variable {σ : RState C}

theorem mono {E' : Ev C → Prop} (hE : ∀ e, E e → E' e) (h : AR E σ) : AR E' σ :=
  fun x r hr => (h x r hr).mono hE

theorem of_inst (h : AR E σ) {σ' : RState C} (he : σ'.inst = σ.inst) : AR E σ' := by
  intro x r hr; rw [he] at hr; exact h x r hr

theorem bumpRecv (h : AR E σ) (b : Int) : AR E (σ.bumpRecv b) := h.of_inst (by simp)
theorem bumpCrt (h : AR E σ) (q : Nat) (n : Int) : AR E (σ.bumpCrt q n) := h.of_inst (by simp)
theorem updateConflicts (h : AR E σ) (cmds : List C) (x : InstId) (seq : Int) :
    AR E (model.updateConflicts σ cmds x seq) := h.of_inst rfl
theorem waitingRecoveries (h : AR E σ) (l : List InstId) :
    AR E { σ with waitingRecoveries := l } := h.of_inst rfl
theorem crtSet (h : AR E σ) (f : Nat → Int) : AR E { σ with crtInstance := f } := h.of_inst rfl

theorem setInst (h : AR E σ) (x : InstId) (r : InstRec C) (hr : ARec E x r) :
    AR E (σ.setInst x r) := by
  intro y r' hy
  simp only [setInst_inst, upd_apply] at hy
  split at hy
  · rename_i hyx; subst hyx; cases hy; exact hr
  · exact h y r' hy

theorem setInst_same (h : AR E σ) {x : InstId} {r1 : InstRec C} (hx : σ.inst x = some r1)
    (r : InstRec C) (hs : r.status = r1.status) (hc : r.cmds = r1.cmds) (hseq : r.seq = r1.seq)
    (hdeps : r.deps = r1.deps) (hic : r.initCmds = r1.initCmds) (his : r.initSeq = r1.initSeq)
    (hid : r.initDeps = r1.initDeps) : AR E (σ.setInst x r) :=
  h.setInst x r ((h x r1 hx).same hs hc hseq hdeps hic his hid)

theorem setInst_dec (h : AR E σ) {x : InstId} {r1 : InstRec C} (hx : σ.inst x = some r1)
    (r : InstRec C) (hic : r.initCmds = r1.initCmds) (his : r.initSeq = r1.initSeq)
    (hid : r.initDeps = r1.initDeps) (hs : isPreAccepted r.status = false) :
    AR E (σ.setInst x r) :=
  h.setInst x r ((h x r1 hx).dec hic his hid hs)

theorem getOrDefault (h : AR E σ) (x : InstId) : AR E (model.getOrDefault σ x).1 := by
  unfold model.getOrDefault
  split
  · exact h
  · exact h.setInst _ _ (arec_default x)

theorem modLb (h : AR E σ) (x : InstId) (f : LbRec C → LbRec C) : AR E (model.modLb σ x f) := by
  unfold model.modLb
  split
  · rename_i r hr
    split
    · exact h.setInst_same hr _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
    · exact h
  · exact h

end AR

theorem AO.left {o1 o2 : List (Out C)} (h : AO E (o1 ++ o2)) : AO E o1 :=
  fun e he => h e (List.mem_append_left _ he)

theorem AO.right {o1 o2 : List (Out C)} (h : AO E (o1 ++ o2)) : AO E o2 :=
  fun e he => h e (List.mem_append_right _ he)

end Basics

/-! ## The building blocks -/

section Blocks

variable {E : Ev C → Prop}

theorem committedHere_a {τ : RState C} (hA : AR E τ) (x : InstId) : AR E (committedHere τ x).1 := by
  unfold committedHere
  repeat' split
  all_goals first
    | exact hA
    | skip
  rename_i r hr _ _ lb hlb _ ps _
  exact hA.setInst_same hr _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)

theorem recoveryAccept_a {τ : RState C} (hA : AR E τ) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) (fv : Bool) :
    AR E (recoveryAccept τ alive x cmds seq deps fv).1 := by
  unfold recoveryAccept
  split
  · rename_i r hr
    split
    · dsimp only
      exact ((hA.setInst_dec hr _ (by rfl) (by rfl) (by rfl) np_acc).bumpCrt _ _).updateConflicts _ _ _
    · exact hA
  · exact hA

theorem recoveryCommit_a {τ : RState C} (hA : AR E τ) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) :
    AR E (recoveryCommit τ alive x cmds seq deps).1 := by
  unfold recoveryCommit
  split
  · rename_i r hr
    split
    · dsimp only
      exact committedHere_a (((hA.setInst_dec hr _ (by rfl) (by rfl) (by rfl) np_com).bumpCrt _ _).updateConflicts _ _ _) x
    · exact hA
  · exact hA

theorem endWait_a {τ : RState C} (hA : AR E τ) (alive : Nat → Bool) (x : InstId)
    {p : RState C × List (Out C)} (he : endWait τ alive x = some p) : AR E p.1 := by
  unfold endWait at he
  dsimp only at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (injection he with he; subst he
       first | exact recoveryCommit_a hA alive x _ _ _ | exact recoveryAccept_a hA alive x _ _ _ _)

theorem recoveryLB_a {τ τ' : RState C} (hA : AR E τ) {x : InstId} {b : Int}
    {o : Option (LbRec C)} (hh : recoveryLB τ x b = (τ', o)) : AR E τ' := by
  rcases o with _ | lb
  · rcases recoveryLB_none hh with h | ⟨r, lb, hr, hlb, h⟩
    · rw [h]; exact hA
    · rw [h]; exact hA.setInst_same hr _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
  · rw [(recoveryLB_some hh).1]; exact hA

theorem checkWaitingPass_a {τ : RState C} (hA : AR E τ) (alive : Nat → Bool) :
    AR E (checkWaitingPass τ alive).1 := by
  unfold checkWaitingPass
  dsimp only
  have key := foldl_inv
    (fun acc : RState C × List (Out C) × List InstId × Bool => AR E acc.1)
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
    τ.waitingRecoveries (τ, [], [], false) hA ?_
  · exact key.of_inst rfl
  · intro acc iid _ hacc
    rcases acc with ⟨σ1, outs, still, pr⟩
    dsimp only at hacc ⊢
    split
    · exact hacc
    · split
      · exact hacc
      · rcases hr : recoveryLB σ1 iid _ with ⟨σ2, _ | lb⟩
        · dsimp only
          exact recoveryLB_a hacc hr
        · dsimp only
          have he2 := (recoveryLB_some hr).1
          subst he2
          rcases he : endWait σ2 alive iid with _ | ⟨σ3, o⟩
          · exact hacc
          · dsimp only
            exact (endWait_a hacc alive iid he).modLb iid _

theorem checkWaitingN_a (alive : Nat → Bool) (k : Nat) {τ : RState C} (hA : AR E τ) :
    AR E (checkWaitingN alive k τ).1 := by
  induction k generalizing τ with
  | zero => exact hA
  | succ k ih =>
    unfold checkWaitingN
    dsimp only
    have h1 := checkWaitingPass_a hA alive
    split
    · exact ih h1
    · exact h1

theorem checkWaiting_a {τ : RState C} (hA : AR E τ) (alive : Nat → Bool) :
    AR E (checkWaiting τ alive).1 :=
  checkWaitingN_a alive _ hA

theorem wK_a {σ : RState C} (h : AR E σ) (x : InstId) (k : Int) : AR E (wK σ x k) := by
  unfold wK
  split
  · rename_i r hr
    split
    · exact h.setInst_same hr _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
    · exact h
  · exact h

theorem hValidateOK_a {τ : RState C} (hA : AR E τ) (alive : Nat → Bool) (m : ValidateOK) :
    AR E (hValidateOK τ alive m).1 := by
  unfold hValidateOK
  dsimp only
  have h0 := hA.bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact recoveryLB_a h0 hr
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
    · exact recoveryAccept_a hm2 alive m.x _ _ _ _
    split
    · exact recoveryAccept_a hm2 alive m.x _ _ _ _
    exact checkWaiting_a ((wK_a (hm2.modLb m.x (fun lb => { lb with waiting := true })) m.x _).waitingRecoveries _) alive

theorem hPrepare_a {τ : RState C} (hA : AR E τ) (m : Prepare) : AR E (hPrepare τ m).1 := by
  unfold hPrepare
  dsimp only
  have h0 := (hA.bumpRecv m.ballot).getOrDefault m.x
  have hg := Mono.getOrDefault_snd_eq (τ.bumpRecv m.ballot) m.x
  split
  · exact h0
  · exact h0.setInst_same hg _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)

theorem hRecover_a {τ : RState C} (hA : AR E τ) (alive : Nat → Bool) (x : InstId) :
    AR E (hRecover τ alive x).1 := by
  unfold hRecover
  have key : ∀ (τ0 : RState C) (r0 : InstRec C) (stop : Bool), AR E τ0 →
      τ0.inst x = some r0 →
      AR E (if stop = true then (τ0, ([] : List (Out C))) else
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
      · exact h0.setInst_same hr0 _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
  rcases hh : τ.inst x with _ | r0
  · exact key _ _ _ (hA.setInst _ _ (arec_default x)) (by simp)
  · exact key _ _ _ hA hh

theorem hWaiting_a {τ : RState C} (hA : AR E τ) (alive : Nat → Bool) (m : Waiting) :
    AR E (hWaiting τ alive m).1 := by
  unfold hWaiting
  dsimp only
  split
  · exact hA
  · have h1 := hA.getOrDefault m.x
    have h2 := Mono.getOrDefault_snd_eq τ m.x
    have h3 : AR E (if m.k > (getOrDefault τ m.x).2.waitingK then
        (getOrDefault τ m.x).1.setInst m.x { (getOrDefault τ m.x).2 with waitingK := m.k }
        else (getOrDefault τ m.x).1) := by
      split
      · exact h1.setInst_same h2 _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      · exact h1
    exact checkWaiting_a h3 alive

theorem hCommit_a {τ : RState C} (hA : AR E τ) (alive : Nat → Bool) (m : Accept C) :
    AR E (hCommit τ alive m).1 := by
  unfold hCommit
  dsimp only
  have h0 := ((hA.bumpCrt m.x.q m.x.i).bumpRecv m.ballot).getOrDefault m.x
  have hg := Mono.getOrDefault_snd_eq ((τ.bumpCrt m.x.q m.x.i).bumpRecv m.ballot) m.x
  split
  · exact h0
  · split
    · exact h0
    · exact checkWaiting_a (committedHere_a ((h0.setInst_dec hg _ (by rfl) (by rfl) (by rfl)
        np_com).updateConflicts _ _ _) m.x) alive

theorem hAccept_a {τ : RState C} (hA : AR E τ) (m : Accept C) : AR E (hAccept τ m).1 := by
  unfold hAccept
  dsimp only
  have h0 := ((hA.bumpRecv m.ballot).bumpCrt m.x.q m.x.i).getOrDefault m.x
  have hg := Mono.getOrDefault_snd_eq ((τ.bumpRecv m.ballot).bumpCrt m.x.q m.x.i) m.x
  split
  · exact h0
  · split
    · exact h0
    · exact (h0.setInst_dec hg _ (by rfl) (by rfl) (by rfl) np_acc).updateConflicts _ _ _

theorem hAcceptReply_a {τ : RState C} (hA : AR E τ) (alive : Nat → Bool) (m : AcceptReply) :
    AR E (hAcceptReply τ alive m).1 := by
  unfold hAcceptReply
  split
  · exact hA
  · rename_i r hr
    split
    · exact hA
    · have h0 := hA.bumpRecv m.ballot
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      dsimp only
      split
      · exact h0
      split
      · exact h0
      split
      · exact h0
      split
      · exact checkWaiting_a (committedHere_a (h0.setInst_dec hr' _ (by rfl) (by rfl) (by rfl)
          np_com) m.x) alive
      · exact h0.setInst_same hr' _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)

theorem hPreAcceptReply_a {τ : RState C} (hA : AR E τ) (alive : Nat → Bool) (m : PreAcceptReply) :
    AR E (hPreAcceptReply τ alive m).1 := by
  unfold hPreAcceptReply
  split
  · exact hA
  · rename_i r hr
    split
    · exact hA
    · have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have h0 := hA.bumpRecv m.ballot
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
      · exact checkWaiting_a (committedHere_a (h0.setInst_dec hr' _ (by rfl) (by rfl) (by rfl)
          np_com) m.x) alive
      split
      · exact h0.setInst_dec hr' _ (by rfl) (by rfl) (by rfl) np_acc
      · exact h0.setInst_same hr' _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)

/-! ### The blocks that write the initial fields -/

variable {P : InstId → List C → Int → List Int → Prop}

theorem validateHere_a {τ : RState C} (hA : AR E τ) (hI : IRecs P τ) (hU : PUnique P) (x : InstId)
    (b : Int) (cmds : List C) (seq : Int) (deps : List Int) (hp : P x cmds seq deps)
    (hE : AO E (validateHere τ x b cmds seq deps).2.2) :
    AR E (validateHere τ x b cmds seq deps).1 := by
  have hev := hE _ (by unfold validateHere; exact List.mem_singleton_self _)
  unfold validateHere at hev ⊢
  dsimp only at hev ⊢
  have h0 := hA.getOrDefault x
  have hI0 := hI.getOrDefault x
  have hg := Mono.getOrDefault_snd_eq τ x
  refine ((h0.setInst x _ ⟨fun d hd => ?_, fun hpa => ?_⟩).bumpCrt _ _).updateConflicts _ _ _
  · simp only [Option.some.injEq] at hd
    subst hd
    exact ⟨cmds, rfl, Or.inr ⟨b, _, hev⟩⟩
  · have hpa' : isPreAccepted (getOrDefault τ x).2.status = true := hpa
    obtain ⟨c0, d0, hc0, hic0, hid0, hp0⟩ := hI0 x _ hg hpa'
    obtain ⟨ec, es, ed⟩ := hU _ _ _ _ _ _ _ hp0 hp
    obtain ⟨c1, d1, b1, h1, h2, h3⟩ := (h0 x _ hg).2 hpa'
    have e1 : c1 = cmds := (Option.some.inj (hic0.symm.trans h1)).symm.trans ec
    have e2 : d1 = deps := (Option.some.inj (hid0.symm.trans h2)).symm.trans ed
    refine ⟨cmds, deps, b1, rfl, rfl, ?_⟩
    have key : ∀ r' : InstRec C, r'.cmds = some cmds → r'.seq = (getOrDefault τ x).2.seq →
        r'.deps = (getOrDefault τ x).2.deps → r'.initSeq = seq →
        E (.preAccepted x b1 cmds r'.initSeq deps (valOf r')) := by
      intro r' f1 f2 f3 f4
      have hv : valOf r' = valOf (getOrDefault τ x).2 := by simp only [valOf, f1, f2, f3, hc0, ec]
      rw [hv, f4, ← es, ← e1, ← e2]
      exact h3
    exact key _ rfl rfl rfl rfl

/-- A block that logs pre-accepts or validations: its state, given its events in `E`. -/
def AK (E : Ev C → Prop) (p : RState C × List (Out C)) : Prop := AO E p.2 → AR E p.1

theorem hValidate_a {τ : RState C} (hA : AR E τ) (hI : IRecs P τ) (hU : PUnique P) (m : Accept C)
    (hp : P m.x m.command m.seq m.deps) : AK E (hValidate τ m) := by
  unfold hValidate
  dsimp only
  have h0 := (hA.bumpRecv m.ballot).getOrDefault m.x
  have hI0 := (hI.bumpRecv m.ballot).getOrDefault m.x
  split
  · exact fun _ => h0
  · exact fun hE => validateHere_a h0 hI0 hU m.x m.ballot m.command m.seq m.deps hp hE.left

theorem hPreAccept_a {τ : RState C} (hA : AR E τ) (m : PreAccept C) : AK E (hPreAccept τ m) := by
  unfold hPreAccept
  dsimp only
  have h0 := ((hA.bumpRecv m.ballot).bumpCrt m.x.q m.x.i).getOrDefault m.x
  split
  · exact fun _ => h0
  · intro hE
    have hev := hE _ (List.mem_cons_self ..)
    refine (h0.setInst _ _ ⟨fun d hd => ?_, fun _ => ?_⟩).updateConflicts _ _ _
    · simp only [Option.some.injEq] at hd
      subst hd
      exact ⟨m.command, rfl, Or.inl ⟨_, _, hev⟩⟩
    · exact ⟨m.command, m.deps, _, rfl, rfl, hev⟩

theorem hPropose_a {τ : RState C} (hA : AR E τ) (alive : Nat → Bool) (props : List (Proposal C)) :
    AK E (hPropose τ alive props) := by
  unfold hPropose
  split
  · exact fun _ => hA
  · unfold startPhase1
    dsimp only
    intro hE
    have hev := hE _ (List.mem_append_left _ (List.mem_singleton_self _))
    refine ((hA.crtSet _).setInst _ _ ⟨fun d hd => ?_, fun _ => ?_⟩).updateConflicts _ _ _
    · simp only [Option.some.injEq] at hd
      subst hd
      exact ⟨_, rfl, Or.inl ⟨_, _, hev⟩⟩
    · exact ⟨_, _, _, rfl, rfl, hev⟩

/-- The Validate phase's core (l. 58). -/
theorem rfq_tail_a {σa : RState C} (hA : AR E σa) (hI : IRecs P σa) (hU : PUnique P)
    (alive : Nat → Bool) (x : InstId) (b : Int) (cmd : List C) (seq : Int) (deps : List Int)
    (sends : List (Out C)) (hp : P x cmd seq deps) :
    AK E ((hValidateOK (validateHere σa x b cmd seq deps).1 alive
        (validateHere σa x b cmd seq deps).2.1).1,
      (validateHere σa x b cmd seq deps).2.2 ++ sends ++
        (hValidateOK (validateHere σa x b cmd seq deps).1 alive
          (validateHere σa x b cmd seq deps).2.1).2) :=
  fun hE => hValidateOK_a (validateHere_a hA hI hU x b cmd seq deps hp hE.left.left) alive _

theorem recoverFromQuorum_a {τ : RState C} (hA : AR E τ) (hI : IRecs P τ) (hU : PUnique P)
    (alive : Nat → Bool) (x : InstId)
    (hrep : ∀ r lb, τ.inst x = some r → r.lb = some lb → ∀ e ∈ lb.prepareReplies,
      e.x = x ∧ IRep P e) : AK E (recoverFromQuorum τ alive x) := by
  unfold recoverFromQuorum
  rcases hl : (τ.inst x).bind (·.lb) with _ | lb0
  · exact fun _ => hA
  obtain ⟨r, hr, hrl⟩ := bind_lb_some hl
  dsimp only
  split
  · exact fun _ => recoveryCommit_a hA alive x _ _ _
  split
  · exact fun _ => recoveryAccept_a hA alive x _ _ _ _
  split
  · exact fun _ => recoveryAccept_a hA alive x _ _ _ _
  split
  · exact fun _ => recoveryAccept_a hA alive x _ _ _ _
  rename_i ch hch
  split
  · exact fun _ => recoveryAccept_a hA alive x _ _ _ _
  obtain ⟨hq, hpa, hs, hd⟩ := rset_head hch
  obtain ⟨hx, hi⟩ := hrep r lb0 hr hrl ch (List.mem_of_mem_take hq)
  have hp : P x ch.command ch.seq ch.deps := by
    rw [hs, hd, ← hx]; exact hi hpa
  exact rfq_tail_a (hA.modLb x _) (hI.modLb x _) hU alive x _ _ _ _ _ hp

theorem hPrepareReply_a {τ : RState C} (hA : AR E τ) (hI : IRecs P τ) (hU : PUnique P)
    (alive : Nat → Bool) (m : PrepareReply C) (hm : IRep P m)
    (hlbs : ∀ r lb, τ.inst m.x = some r → r.lb = some lb → ∀ e ∈ lb.prepareReplies,
      e.x = m.x ∧ IRep P e) : AK E (hPrepareReply τ alive m) := by
  unfold hPrepareReply
  dsimp only
  have h0 := hA.bumpRecv m.ballot
  have hI0 := hI.bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact fun _ => recoveryLB_a h0 hr
  · obtain ⟨he, r, hrr, hlb, -, -, -, -⟩ := recoveryLB_some hr
    subst he
    simp only [bumpRecv_inst] at hrr
    dsimp only
    have hm1 := h0.modLb m.x (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] })
    have hI1 := hI0.modLb m.x (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] })
    split
    · exact fun _ => h0
    split
    · exact fun _ => h0
    split
    · exact fun _ => checkWaiting_a hm1 alive
    split
    · exact fun _ => hm1
    have hm2 := hm1.modLb m.x (fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length })
    have hI2 := hI1.modLb m.x (fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length })
    have hl2 : ((model.modLb (model.modLb (τ.bumpRecv m.ballot) m.x (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] })) m.x (fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length })).inst m.x) = some { r with lb := some { lb with prepareReplies := lb.prepareReplies ++ [m], preparing := false, qSize := (lb.prepareReplies ++ [m]).length } } := by
      simp [model.modLb, hrr, hlb]
    intro hE
    have h1 := recoverFromQuorum_a hm2 hI2 hU alive m.x (fun r1 lb1 h1 h2 e he => by
      rw [hl2] at h1; cases h1; cases h2
      rcases List.mem_append.mp he with he | he
      · exact hlbs r lb hrr hlb e he
      · simp only [List.mem_singleton] at he; subst he; exact ⟨rfl, hm⟩) hE.left
    exact checkWaiting_a h1 alive

end Blocks

/-! ## The system invariant -/

/-- **A-init's invariant**: every replica's records, read against its own events. -/
def AInit (S : Sys C) : Prop := ∀ p, AR (fun e => (p, e) ∈ S.evs) (S.rs p)

theorem AInit.apply {S : Sys C} (hA : AInit S) (i : Nat) {p : RState C × List (Out C)}
    (hk : AR (fun e => (i, e) ∈ (S.apply i p.1 p.2).evs) p.1) : AInit (S.apply i p.1 p.2) := by
  intro j
  rw [show (S.apply i p.1 p.2).rs j = if j = i then p.1 else S.rs j from apply_rs_eq j]
  split
  · rename_i hji; subst hji; exact hk
  · exact (hA j).mono (fun e he => mem_apply_evs.mpr (Or.inl he))

theorem pUnique_ownInit (S : Sys C) (hR : Reachable S) : PUnique (OwnInit S) := by
  intro x c s d c' s' d' ⟨v, hv⟩ ⟨v', hv'⟩
  exact initUnique_reachable S hR x.q x.q x c c' s s' d d' (Or.inl ⟨v, x.q, hv⟩)
    (Or.inl ⟨v', x.q, hv'⟩)

theorem aInit_step {S S' : Sys C} (hR : Reachable S) (hB : BallotInv S) (hRp : RepInv S)
    (hI0 : InitInv S) (hA : AInit S) (hs : Step S S') : AInit S' := by
  have hR' : Reachable S' := by obtain ⟨t, h⟩ := hR; exact ⟨t, Reach.step _ _ _ h hs⟩
  have hU := pUnique_ownInit S' hR'
  have hG : Grows S S' := hs.grows
  have hmo : ∀ x c s d, OwnInit S x c s d → OwnInit S' x c s d :=
    ownInit_mono (fun a h => hG.evs.subset h)
  cases hs with
  | propose i alive props hi _ _ =>
    exact hA.apply i (hPropose_a ((hA i).mono (fun e he => mem_apply_evs.mpr (Or.inl he))) alive
      props (fun e ho => mem_apply_evs.mpr (Or.inr ⟨rfl, ho⟩)))
  | deliver fr to alive m rest _ hnet =>
    have hmem : (fr, to, m) ∈ S.sent := hB.net fr to m (by rw [hnet]; exact List.mem_cons_self ..)
    have hA0 : AInit ({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C) := hA
    refine hA0.apply to ?_
    have hAt := (hA to).mono (E' := fun e => (to, e) ∈ (({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C).apply to (hMsg (S.rs to) alive m).1 (hMsg (S.rs to) alive m).2).evs)
      (fun e he => mem_apply_evs.mpr (Or.inl he))
    have hIt := (hI0.st to).mono hmo
    have hM := (hI0.msg fr to m hmem).mono hmo
    have hEo : ∀ e, Out.ev e ∈ (hMsg (S.rs to) alive m).2 → (to, e) ∈ (({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C).apply to (hMsg (S.rs to) alive m).1 (hMsg (S.rs to) alive m).2).evs :=
      fun e ho => mem_apply_evs.mpr (Or.inr ⟨rfl, ho⟩)
    show AR _ (hMsg (S.rs to) alive m).1
    cases m with
    | prepare pm => exact hPrepare_a hAt pm
    | prepareReply pm =>
      refine hPrepareReply_a hAt hIt hU alive pm hM (fun r lb hr hl e he => ?_) hEo
      obtain ⟨hex, -, hprov⟩ := (hRp.st to pm.x r lb hr hl).1 e he
      refine ⟨hex, ?_⟩
      rcases hprov with ⟨-, hev⟩ | hsn
      · exact (hI0.ev to _ hev).mono hmo
      · exact (hI0.msg _ _ _ hsn).mono hmo
    | preAccept pm => exact hPreAccept_a hAt pm hEo
    | preAcceptReply pm => exact hPreAcceptReply_a hAt alive pm
    | accept am => exact hAccept_a hAt am
    | acceptReply am => exact hAcceptReply_a hAt alive am
    | commit am => exact hCommit_a hAt alive am
    | validate am => exact hValidate_a hAt hIt hU am hM hEo
    | validateOK vm => exact hValidateOK_a hAt alive vm
    | waiting w => exact hWaiting_a hAt alive w
  | lose fr to m rest hnet => exact hA
  | recover i alive x _ _ _ =>
    exact hA.apply i (hRecover_a ((hA i).mono (fun e he => mem_apply_evs.mpr (Or.inl he))) alive x)
  | beLeader i _ =>
    intro j
    by_cases h : j = i
    · subst h; exact (hA j).of_inst (by simp)
    · exact (hA j).of_inst (by simp [upd_other _ _ _ _ h])

theorem aInit_init (t : Bool) : AInit (Sys.init (C := C) t) :=
  fun p x r h => by simp [Sys.init, RState.init] at h

theorem aInit_reachable : ∀ S : Sys C, Reachable S → AInit S :=
  reachable_induction _ aInit_init (fun S _ hR hA hs =>
    aInit_step hR (ballotInv_reachable S hR) (repInv_reachable S hR) (initInv_reachable S hR) hA hs)

/-- **A-init**, first half: a record's initial attributes were pre-accepted or validated by its
replica, with the record's initial payload. -/
theorem initRec_reachable (S : Sys C) (hR : Reachable S) (p : Nat) (x : InstId) (r : InstRec C)
    (d : List Int) (hr : (S.rs p).inst x = some r) (hd : r.initDeps = some d) :
    ∃ c, r.initCmds = some c ∧ ((∃ v, preAcc S p x c r.initSeq d v) ∨ validatedBy S p x c r.initSeq d) := by
  obtain ⟨c, hc, h⟩ := (aInit_reachable S hR p x r hr).1 d hd
  refine ⟨c, hc, ?_⟩
  rcases h with ⟨b, v, h⟩ | ⟨b, inv, h⟩
  · exact Or.inl ⟨v, b, h⟩
  · exact Or.inr ⟨b, inv, h⟩

/-- **A-init**, second half: a record at PREACCEPTED(_EQ) was pre-accepted by its replica with
reported value `valOf r` and initial attributes `(r.initSeq, r.initDeps)`. -/
theorem preAccRec_reachable (S : Sys C) (hR : Reachable S) (p : Nat) (x : InstId) (r : InstRec C)
    (hr : (S.rs p).inst x = some r) (hp : isPreAccepted r.status = true) :
    ∃ c d, r.initCmds = some c ∧ r.initDeps = some d ∧ preAcc S p x c r.initSeq d (valOf r) := by
  obtain ⟨c, d, b, h1, h2, h3⟩ := (aInit_reachable S hR p x r hr).2 hp
  exact ⟨c, d, h1, h2, b, h3⟩

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

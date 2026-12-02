/-
**`initUnique`** (Inv. 6's premise across replicas, notes/epaxos-optimized-quorum-plan.md §11.4,
§11.5 item 4): every pre-accept and validation of `x` carries the payload and initial attributes of
the one pre-accept of `x` by its owner `x.q` at its initial ballot (`OwnInit`), and that one is
unique (`preAcceptOnce`, `Names.lean`).

Where the triples come from:
- `startPhase1` (`hPropose`) logs the owner's own pre-accept and sends PreAccepts with its triple;
- `hPreAccept` copies a PreAccept's triple into its event and its record
  (`cmds = initCmds`, `initSeq`, `initDeps`);
- a record at PREACCEPTED(_EQ) holds `cmds = initCmds = some c`, `initDeps = some d` with
  `(c, initSeq, d)` the owner's (`IRec`): only `hPreAccept`/`startPhase1` set those statuses, only
  they and `validateHere` write the `init*` fields;
- a RecoverOK (`recoverOK`, sent by `hPrepare` or the recovering replica's `selfReply`) of a record
  at PREACCEPTED(_EQ) reports that triple as `(command, initSeq, initDeps)` (`IRep`);
- the coordinator's Validate phase (l. 58) validates the head of `rset Q`, a RecoverOK at
  PREACCEPTED(_EQ) with `seq = initSeq`, `deps = initDeps` (from `prepareReplies`, whose provenance
  `Reps.lean` gives), and sends its Validates with that triple; `hValidate` copies one.

Proved in the style of `Regs.lean`: a state predicate `IRecs P` and output facts `IOut P`, for a
predicate `P` on triples (the final system's `OwnInit`); per block `IK P`.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Regs

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

/-- `x`'s owner pre-accepted `x` at its initial ballot with payload `c` and initial attributes
`(s, d)`. -/
def OwnInit (S : Sys C) (x : InstId) (c : List C) (s : Int) (d : List Int) : Prop :=
  ∃ v, (x.q, Ev.preAccepted x (x.q : Int) c s d v) ∈ S.evs

/-- A record at PREACCEPTED(_EQ) holds its initial payload as its payload, and its triple is `P`'s. -/
def IRec (P : InstId → List C → Int → List Int → Prop) (x : InstId) (r : InstRec C) : Prop :=
  isPreAccepted r.status = true → ∃ c d, r.cmds = some c ∧ r.initCmds = some c ∧
    r.initDeps = some d ∧ P x c r.initSeq d

def IRecs (P : InstId → List C → Int → List Int → Prop) (σ : RState C) : Prop :=
  ∀ x r, σ.inst x = some r → IRec P x r

/-- A RecoverOK at PREACCEPTED(_EQ) reports a triple of `P`'s. -/
def IRep (P : InstId → List C → Int → List Int → Prop) (e : PrepareReply C) : Prop :=
  isPreAccepted e.status = true → P e.x e.command e.initSeq e.initDeps

def IEv (P : InstId → List C → Int → List Int → Prop) : Ev C → Prop
  | .preAccepted x _ c s d _ => P x c s d
  | .validated x _ c s d _ => P x c s d
  | .selfReply e => IRep P e
  | _ => True

def IMsg (P : InstId → List C → Int → List Int → Prop) : Msg C → Prop
  | .preAccept m => P m.x m.command m.seq m.deps
  | .validate m => P m.x m.command m.seq m.deps
  | .prepareReply e => IRep P e
  | _ => True

def IOut (P : InstId → List C → Int → List Int → Prop) : Out C → Prop
  | .send _ m => IMsg P m
  | .ev e => IEv P e
  | .repropose _ => True

def IO (P : InstId → List C → Int → List Int → Prop) (os : List (Out C)) : Prop :=
  ∀ o ∈ os, IOut P o

def IK (P : InstId → List C → Int → List Int → Prop) (p : RState C × List (Out C)) : Prop :=
  IRecs P p.1 ∧ IO P p.2

section Basics

variable {P : InstId → List C → Int → List Int → Prop}

theorem IO.nil : IO P ([] : List (Out C)) := fun _ h => by cases h

theorem IO.append {o1 o2 : List (Out C)} (h1 : IO P o1) (h2 : IO P o2) : IO P (o1 ++ o2) :=
  fun o ho => (List.mem_append.mp ho).elim (h1 o) (h2 o)

theorem IO.single {o : Out C} (h : IOut P o) : IO P [o] := fun o' ho => by
  simp only [List.mem_singleton] at ho; subst ho; exact h

theorem io_sendAll {to : List Nat} {m : Msg C} (h : IMsg P m) : IO P (sendAll to m) := by
  intro o ho; obtain ⟨q, _, rfl⟩ := mem_sendAll.mp ho; exact h

theorem io_map_rep (ps : List (Proposal C)) : IO P (ps.map Out.repropose) := by
  intro o ho; simp only [List.mem_map] at ho; obtain ⟨p, _, rfl⟩ := ho; trivial

theorem IK.nil {σ : RState C} (h : IRecs P σ) : IK P (σ, []) := ⟨h, IO.nil⟩

theorem IK.seq {σ1 σ2 : RState C} {o1 o2 : List (Out C)} (h1 : IK P (σ1, o1)) (h2 : IK P (σ2, o2)) :
    IK P (σ2, o1 ++ o2) := ⟨h2.1, h1.2.append h2.2⟩

theorem IRec.congr {x : InstId} {r1 r : InstRec C} (h : IRec P x r1) (hs : r.status = r1.status)
    (hc : r.cmds = r1.cmds) (hic : r.initCmds = r1.initCmds) (his : r.initSeq = r1.initSeq)
    (hid : r.initDeps = r1.initDeps) : IRec P x r := by
  unfold IRec; rw [hs, hc, hic, his, hid]; exact h

theorem np_none : isPreAccepted stNONE = false := rfl
theorem np_acc : isPreAccepted stACCEPTED = false := rfl
theorem np_com : isPreAccepted stCOMMITTED = false := rfl

theorem irec_np {x : InstId} {r : InstRec C} (h : isPreAccepted r.status = false) : IRec P x r :=
  fun h' => by rw [h] at h'; cases h'

theorem irec_set {x : InstId} {r : InstRec C} {c : List C} {d : List Int} (hc : r.cmds = some c)
    (hic : r.initCmds = some c) (hid : r.initDeps = some d) (hp : P x c r.initSeq d) : IRec P x r :=
  fun _ => ⟨c, d, hc, hic, hid, hp⟩

namespace IRecs

variable {σ : RState C}

theorem of_inst (h : IRecs P σ) {σ' : RState C} (he : σ'.inst = σ.inst) : IRecs P σ' := by
  intro x r hr; rw [he] at hr; exact h x r hr

theorem bumpRecv (h : IRecs P σ) (b : Int) : IRecs P (σ.bumpRecv b) := h.of_inst (by simp)
theorem bumpCrt (h : IRecs P σ) (q : Nat) (n : Int) : IRecs P (σ.bumpCrt q n) := h.of_inst (by simp)
theorem updateConflicts (h : IRecs P σ) (cmds : List C) (x : InstId) (seq : Int) :
    IRecs P (model.updateConflicts σ cmds x seq) := h.of_inst rfl
theorem waitingRecoveries (h : IRecs P σ) (l : List InstId) :
    IRecs P { σ with waitingRecoveries := l } := h.of_inst rfl
theorem crtSet (h : IRecs P σ) (f : Nat → Int) : IRecs P { σ with crtInstance := f } :=
  h.of_inst rfl

theorem setInst (h : IRecs P σ) (x : InstId) (r : InstRec C) (hr : IRec P x r) :
    IRecs P (σ.setInst x r) := by
  intro y r' hy
  simp only [setInst_inst, upd_apply] at hy
  split at hy
  · rename_i hyx; subst hyx; cases hy; exact hr
  · exact h y r' hy

theorem setInst_same (h : IRecs P σ) {x : InstId} {r1 : InstRec C} (hx : σ.inst x = some r1)
    (r : InstRec C) (hs : r.status = r1.status) (hc : r.cmds = r1.cmds)
    (hic : r.initCmds = r1.initCmds) (his : r.initSeq = r1.initSeq)
    (hid : r.initDeps = r1.initDeps) : IRecs P (σ.setInst x r) :=
  h.setInst x r ((h x r1 hx).congr hs hc hic his hid)

theorem getOrDefault (h : IRecs P σ) (x : InstId) : IRecs P (model.getOrDefault σ x).1 := by
  unfold model.getOrDefault
  split
  · exact h
  · exact h.setInst _ _ (irec_np np_none)

theorem modLb (h : IRecs P σ) (x : InstId) (f : LbRec C → LbRec C) :
    IRecs P (model.modLb σ x f) := by
  unfold model.modLb
  split
  · rename_i r hr
    split
    · exact h.setInst_same hr _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
    · exact h
  · exact h

end IRecs

end Basics

/-! ## The building blocks -/

section Blocks

variable {P : InstId → List C → Int → List Int → Prop}

theorem committedHere_ik {τ : RState C} (hR : IRecs P τ) (x : InstId) : IK P (committedHere τ x) := by
  unfold committedHere
  repeat' split
  all_goals first
    | exact IK.nil hR
    | skip
  rename_i r hr _ _ lb hlb _ ps _
  exact ⟨hR.setInst_same hr _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl), io_map_rep ps⟩

theorem recoveryAccept_ik {τ : RState C} (hR : IRecs P τ) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) (fv : Bool) :
    IK P (recoveryAccept τ alive x cmds seq deps fv) := by
  unfold recoveryAccept
  split
  · split
    · dsimp only
      refine ⟨((hR.setInst x _ (irec_np np_acc)).bumpCrt _ _).updateConflicts _ _ _,
        IO.append (IO.append (IO.single trivial) ?_) (io_sendAll trivial)⟩
      split
      · exact IO.single trivial
      · exact IO.nil
    · exact IK.nil hR
  · exact IK.nil hR

theorem recoveryCommit_ik {τ : RState C} (hR : IRecs P τ) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) :
    IK P (recoveryCommit τ alive x cmds seq deps) := by
  unfold recoveryCommit
  split
  · split
    · dsimp only
      refine ⟨(committedHere_ik ?h1 x).1, IO.append (IO.append (IO.single trivial)
        (committedHere_ik ?h1 x).2) (io_sendAll trivial)⟩
      exact ((hR.setInst x _ (irec_np np_com)).bumpCrt _ _).updateConflicts _ _ _
    · exact IK.nil hR
  · exact IK.nil hR

theorem endWait_ik {τ : RState C} (hR : IRecs P τ) (alive : Nat → Bool) (x : InstId)
    {p : RState C × List (Out C)} (he : endWait τ alive x = some p) : IK P p := by
  unfold endWait at he
  dsimp only at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (injection he with he; subst he
       first | exact recoveryCommit_ik hR alive x _ _ _ | exact recoveryAccept_ik hR alive x _ _ _ _)

theorem recoveryLB_ik {τ τ' : RState C} (hR : IRecs P τ) {x : InstId} {b : Int}
    {o : Option (LbRec C)} (hh : recoveryLB τ x b = (τ', o)) : IRecs P τ' := by
  rcases o with _ | lb
  · rcases recoveryLB_none hh with h | ⟨r, lb, hr, hlb, h⟩
    · rw [h]; exact hR
    · rw [h]; exact hR.setInst_same hr _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
  · rw [(recoveryLB_some hh).1]; exact hR

theorem checkWaitingPass_ik {τ : RState C} (hR : IRecs P τ) (alive : Nat → Bool) :
    IK P ((checkWaitingPass τ alive).1, (checkWaitingPass τ alive).2.1) := by
  unfold checkWaitingPass
  dsimp only
  have key := foldl_inv
    (fun acc : RState C × List (Out C) × List InstId × Bool => IK P (acc.1, acc.2.1))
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
    τ.waitingRecoveries (τ, [], [], false) (IK.nil hR) ?_
  · exact ⟨key.1.of_inst rfl, key.2⟩
  · intro acc iid _ hacc
    rcases acc with ⟨σ1, outs, still, pr⟩
    dsimp only at hacc ⊢
    split
    · exact hacc
    · split
      · exact hacc
      · rcases hr : recoveryLB σ1 iid _ with ⟨σ2, _ | lb⟩
        · dsimp only
          exact ⟨recoveryLB_ik hacc.1 hr, hacc.2⟩
        · dsimp only
          have he2 := (recoveryLB_some hr).1
          subst he2
          rcases he : endWait σ2 alive iid with _ | ⟨σ3, o⟩
          · exact hacc
          · dsimp only
            have h3 := endWait_ik hacc.1 alive iid he
            exact ⟨h3.1.modLb iid _, hacc.2.append h3.2⟩

theorem checkWaitingN_ik (alive : Nat → Bool) (k : Nat) {τ : RState C} (hR : IRecs P τ) :
    IK P (checkWaitingN alive k τ) := by
  induction k generalizing τ with
  | zero => exact IK.nil hR
  | succ k ih =>
    unfold checkWaitingN
    dsimp only
    have h1 := checkWaitingPass_ik hR alive
    split
    · exact IK.seq h1 (ih h1.1)
    · exact h1

theorem checkWaiting_ik {τ : RState C} (hR : IRecs P τ) (alive : Nat → Bool) :
    IK P (checkWaiting τ alive) :=
  checkWaitingN_ik alive _ hR

/-- A commit's tail: `committedHere`, then `checkWaiting`. -/
theorem cw_ik {σ1 : RState C} (h1 : IRecs P σ1) (x : InstId) (alive : Nat → Bool) :
    IRecs P (checkWaiting (committedHere σ1 x).1 alive).1 ∧ IO P (committedHere σ1 x).2 ∧
      IO P (checkWaiting (committedHere σ1 x).1 alive).2 :=
  ⟨(checkWaiting_ik (committedHere_ik h1 x).1 alive).1, (committedHere_ik h1 x).2,
   (checkWaiting_ik (committedHere_ik h1 x).1 alive).2⟩

theorem validateHere_ik {τ : RState C} (hR : IRecs P τ) (x : InstId) (b : Int) (cmds : List C)
    (seq : Int) (deps : List Int) (hp : P x cmds seq deps) :
    IK P ((validateHere τ x b cmds seq deps).1, (validateHere τ x b cmds seq deps).2.2) := by
  unfold validateHere
  dsimp only
  exact ⟨(((hR.getOrDefault x).setInst x _ (irec_set rfl rfl rfl hp)).bumpCrt _ _).updateConflicts
    _ _ _, IO.single hp⟩

theorem wK_ik {σ : RState C} (h : IRecs P σ) (x : InstId) (k : Int) : IRecs P (wK σ x k) := by
  unfold wK
  split
  · rename_i r hr
    split
    · exact h.setInst_same hr _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
    · exact h
  · exact h

/-- `hValidateOK`'s wait (l. 67-68). -/
theorem wait_tail_ik {σ : RState C} (hS : IRecs P σ) (x : InstId) (k : Int)
    (alive : Nat → Bool) (e : Ev C) (he : IEv P e) :
    IK P ((checkWaiting { wK σ x k with waitingRecoveries := (wK σ x k).waitingRecoveries ++ [x] }
        alive).1,
      [.ev e] ++ ((List.range nR).filter (· ≠ (wK σ x k).id)).map
        (fun q => Out.send q (.waiting ⟨x, k⟩)) ++
      (checkWaiting { wK σ x k with waitingRecoveries := (wK σ x k).waitingRecoveries ++ [x] }
        alive).2) := by
  have hc := checkWaiting_ik ((wK_ik hS x k).waitingRecoveries ((wK σ x k).waitingRecoveries ++ [x]))
    alive
  refine ⟨hc.1, IO.append (IO.append (IO.single he) ?_) hc.2⟩
  intro o ho
  simp only [List.mem_map] at ho
  obtain ⟨q, _, rfl⟩ := ho
  trivial

theorem hValidateOK_ik {τ : RState C} (hR : IRecs P τ) (alive : Nat → Bool) (m : ValidateOK) :
    IK P (hValidateOK τ alive m) := by
  unfold hValidateOK
  dsimp only
  have h0 := hR.bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact IK.nil (recoveryLB_ik h0 hr)
  · obtain ⟨he, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hm := h0.modLb m.x (fun _ => { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv })
    split
    · exact IK.nil h0
    split
    · exact IK.nil h0
    split
    · exact IK.nil hm
    have hm2 := hm.modLb m.x (fun lb => { lb with validating := false })
    split
    · exact recoveryAccept_ik hm2 alive m.x _ _ _ _
    split
    · exact recoveryAccept_ik hm2 alive m.x _ _ _ _
    exact wait_tail_ik (hm2.modLb m.x (fun lb => { lb with waiting := true })) m.x _ alive _
      (by trivial)

/-- `recoverOK` of a record `IRec` holds of reports its triple. -/
theorem irep_recoverOK {σ : RState C} {x : InstId} {r : InstRec C} (h : IRec P x r) :
    IRep P (recoverOK σ r x) := by
  intro hs
  obtain ⟨c, d, h1, -, h3, h4⟩ := h hs
  simp only [recoverOK, h1, h3, Option.getD_some]
  exact h4

theorem rset_head {Q : List (PrepareReply C)} {ch : PrepareReply C}
    (h : (Q.filter (fun e => isPreAccepted e.status && e.seq == e.initSeq &&
      sameDeps e.deps e.initDeps)).head? = some ch) :
    ch ∈ Q ∧ isPreAccepted ch.status = true ∧ ch.seq = ch.initSeq ∧ ch.deps = ch.initDeps := by
  have hm := List.mem_of_mem_head? h
  rw [List.mem_filter] at hm
  obtain ⟨hq, hf⟩ := hm
  simp only [Bool.and_eq_true, beq_iff_eq, sameDeps] at hf
  exact ⟨hq, hf.1.1, hf.1.2, hf.2⟩

/-- The Validate phase's core (l. 58). -/
theorem rfq_tail_ik {σa : RState C} (hS : IRecs P σa) (alive : Nat → Bool) (x : InstId)
    (b : Int) (cmd : List C) (seq : Int) (deps : List Int) (sends : List (Out C)) (hs : IO P sends)
    (hp : P x cmd seq deps) :
    IK P
      ((hValidateOK (validateHere σa x b cmd seq deps).1 alive
        (validateHere σa x b cmd seq deps).2.1).1,
      (validateHere σa x b cmd seq deps).2.2 ++ sends ++
        (hValidateOK (validateHere σa x b cmd seq deps).1 alive
          (validateHere σa x b cmd seq deps).2.1).2) := by
  have h2 := validateHere_ik hS x b cmd seq deps hp
  have h3 := hValidateOK_ik h2.1 alive (validateHere σa x b cmd seq deps).2.1
  exact ⟨h3.1, IO.append (IO.append h2.2 hs) h3.2⟩

theorem recoverFromQuorum_ik {τ : RState C} (hR : IRecs P τ) (alive : Nat → Bool) (x : InstId)
    (lb0 : LbRec C) (hl : (τ.inst x).bind (·.lb) = some lb0)
    (hrep : ∀ e ∈ lb0.prepareReplies, e.x = x ∧ IRep P e) :
    IK P (recoverFromQuorum τ alive x) := by
  unfold recoverFromQuorum
  rw [hl]
  dsimp only
  split
  · exact recoveryCommit_ik hR alive x _ _ _
  split
  · exact recoveryAccept_ik hR alive x _ _ _ _
  split
  · exact recoveryAccept_ik hR alive x _ _ _ _
  split
  · exact recoveryAccept_ik hR alive x _ _ _ _
  rename_i ch hch
  split
  · exact recoveryAccept_ik hR alive x _ _ _ _
  obtain ⟨hq, hpa, hs, hd⟩ := rset_head hch
  obtain ⟨hx, hi⟩ := hrep ch (List.mem_of_mem_take hq)
  have hp : P x ch.command ch.seq ch.deps := by
    rw [hs, hd, ← hx]; exact hi hpa
  refine rfq_tail_ik (hR.modLb x _) alive x _ _ _ _ _ (fun o ho => ?_) hp
  simp only [List.mem_map] at ho
  obtain ⟨e, _, rfl⟩ := ho
  exact hp

theorem hPrepareReply_ik {τ : RState C} (hR : IRecs P τ) (alive : Nat → Bool) (m : PrepareReply C)
    (hm : IRep P m)
    (hlbs : ∀ r lb, τ.inst m.x = some r → r.lb = some lb → ∀ e ∈ lb.prepareReplies,
      e.x = m.x ∧ IRep P e) :
    IK P (hPrepareReply τ alive m) := by
  unfold hPrepareReply
  dsimp only
  have h0 := hR.bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact IK.nil (recoveryLB_ik h0 hr)
  · obtain ⟨he, r, hrr, hlb, -, -, -, -⟩ := recoveryLB_some hr
    subst he
    simp only [bumpRecv_inst] at hrr
    dsimp only
    have hm1 := h0.modLb m.x (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] })
    split
    · exact IK.nil h0
    split
    · exact IK.nil h0
    split
    · exact checkWaiting_ik hm1 alive
    split
    · exact IK.nil hm1
    have hm2 := hm1.modLb m.x (fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length })
    have hl2 : ((model.modLb (model.modLb (τ.bumpRecv m.ballot) m.x (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] })) m.x (fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length })).inst m.x).bind (·.lb) = some { lb with prepareReplies := lb.prepareReplies ++ [m], preparing := false, qSize := (lb.prepareReplies ++ [m]).length } := by
      simp [model.modLb, hrr, hlb]
    have h1 := recoverFromQuorum_ik hm2 alive m.x _ hl2 (fun e he => by
      rcases List.mem_append.mp he with he | he
      · exact hlbs r lb hrr hlb e he
      · simp only [List.mem_singleton] at he; subst he; exact ⟨rfl, hm⟩)
    exact IK.seq h1 (checkWaiting_ik h1.1 alive)

theorem hPrepare_ik {τ : RState C} (hR : IRecs P τ) (m : Prepare) : IK P (hPrepare τ m) := by
  unfold hPrepare
  dsimp only
  have h0 := (hR.bumpRecv m.ballot).getOrDefault m.x
  have hg := Mono.getOrDefault_snd_eq (τ.bumpRecv m.ballot) m.x
  split
  · exact IK.nil h0
  · refine ⟨h0.setInst_same hg _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl), IO.single ?_⟩
    exact irep_recoverOK ((h0 m.x _ hg).congr (by rfl) (by rfl) (by rfl) (by rfl) (by rfl))

theorem hRecover_ik {τ : RState C} (hR : IRecs P τ) (alive : Nat → Bool) (x : InstId) :
    IK P (hRecover τ alive x) := by
  unfold hRecover
  have key : ∀ (τ0 : RState C) (r0 : InstRec C) (stop : Bool), IRecs P τ0 →
      τ0.inst x = some r0 →
      IK P (if stop = true then (τ0, ([] : List (Out C))) else
        match nextBallot τ0 r0.bal 0 with
        | none => (τ0, [])
        | some b =>
          (τ0.setInst x { r0 with bal := b, lb := some { (lbDefault : LbRec C) with
              clientProposals := r0.lb.bind (·.clientProposals), lastTriedBallot := b,
              prepareReplies := [recoverOK τ0 { r0 with bal := b } x], preparing := true } },
            [Out.ev (.selfReply (recoverOK τ0 { r0 with bal := b } x))] ++
              bcastPrepare τ0 alive x b)) := by
    intro τ0 r0 stop h0 hr0
    split
    · exact IK.nil h0
    · split
      · exact IK.nil h0
      · refine ⟨h0.setInst_same hr0 _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl),
          IO.append (IO.single ?_) (by unfold bcastPrepare; exact io_sendAll trivial)⟩
        exact irep_recoverOK ((h0 x r0 hr0).congr (by rfl) (by rfl) (by rfl) (by rfl) (by rfl))
  rcases hh : τ.inst x with _ | r0
  · exact key _ _ _ (hR.setInst _ _ (irec_np np_none)) (by simp)
  · exact key _ _ _ hR hh

theorem hPreAccept_ik {τ : RState C} (hR : IRecs P τ) (m : PreAccept C)
    (hp : P m.x m.command m.seq m.deps) : IK P (hPreAccept τ m) := by
  unfold hPreAccept
  dsimp only
  have h0 := ((hR.bumpRecv m.ballot).bumpCrt m.x.q m.x.i).getOrDefault m.x
  split
  · exact IK.nil h0
  · refine ⟨(h0.setInst _ _ (irec_set rfl rfl rfl hp)).updateConflicts _ _ _, ?_⟩
    intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact hp
    · trivial

theorem hValidate_ik {τ : RState C} (hR : IRecs P τ) (m : Accept C)
    (hp : P m.x m.command m.seq m.deps) : IK P (hValidate τ m) := by
  unfold hValidate
  dsimp only
  have h0 := (hR.bumpRecv m.ballot).getOrDefault m.x
  split
  · exact IK.nil h0
  · have h1 := validateHere_ik h0 m.x m.ballot m.command m.seq m.deps hp
    exact ⟨h1.1, h1.2.append (IO.single trivial)⟩

theorem hWaiting_ik {τ : RState C} (hR : IRecs P τ) (alive : Nat → Bool) (m : Waiting) :
    IK P (hWaiting τ alive m) := by
  unfold hWaiting
  dsimp only
  split
  · exact IK.nil hR
  · have h1 := hR.getOrDefault m.x
    have h2 := Mono.getOrDefault_snd_eq τ m.x
    have h3 : IRecs P (if m.k > (getOrDefault τ m.x).2.waitingK then
        (getOrDefault τ m.x).1.setInst m.x { (getOrDefault τ m.x).2 with waitingK := m.k }
        else (getOrDefault τ m.x).1) := by
      split
      · exact h1.setInst_same h2 _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      · exact h1
    exact checkWaiting_ik h3 alive

theorem hCommit_ik {τ : RState C} (hR : IRecs P τ) (alive : Nat → Bool) (m : Accept C) :
    IK P (hCommit τ alive m) := by
  unfold hCommit
  dsimp only
  have h0 := ((hR.bumpCrt m.x.q m.x.i).bumpRecv m.ballot).getOrDefault m.x
  split
  · exact IK.nil h0
  · split
    · exact IK.nil h0
    · refine ⟨(cw_ik ?h1 m.x alive).1, IO.append (IO.append (IO.single trivial)
        (cw_ik ?h1 m.x alive).2.1) (cw_ik ?h1 m.x alive).2.2⟩
      exact (h0.setInst m.x _ (irec_np np_com)).updateConflicts _ _ _

theorem hAccept_ik {τ : RState C} (hR : IRecs P τ) (m : Accept C) : IK P (hAccept τ m) := by
  unfold hAccept
  dsimp only
  have h0 := ((hR.bumpRecv m.ballot).bumpCrt m.x.q m.x.i).getOrDefault m.x
  split
  · exact IK.nil h0
  · split
    · exact ⟨h0, IO.append IO.nil (IO.single trivial)⟩
    · exact ⟨(h0.setInst m.x _ (irec_np np_acc)).updateConflicts _ _ _,
        IO.append (IO.single trivial) (IO.single trivial)⟩

theorem hAcceptReply_ik {τ : RState C} (hR : IRecs P τ) (alive : Nat → Bool) (m : AcceptReply) :
    IK P (hAcceptReply τ alive m) := by
  unfold hAcceptReply
  split
  · exact IK.nil hR
  · rename_i r hr
    split
    · exact IK.nil hR
    · rename_i lb hlb
      have h0 := hR.bumpRecv m.ballot
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      dsimp only
      split
      · exact IK.nil h0
      split
      · exact IK.nil h0
      split
      · exact IK.nil h0
      split
      · refine ⟨(cw_ik ?h1 m.x alive).1, IO.append (IO.append (IO.append (IO.single trivial)
          (cw_ik ?h1 m.x alive).2.1) (io_sendAll trivial)) (cw_ik ?h1 m.x alive).2.2⟩
        exact h0.setInst m.x _ (irec_np np_com)
      · exact IK.nil (h0.setInst_same hr' _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl))

theorem hPreAcceptReply_ik {τ : RState C} (hR : IRecs P τ) (alive : Nat → Bool)
    (m : PreAcceptReply) : IK P (hPreAcceptReply τ alive m) := by
  unfold hPreAcceptReply
  split
  · exact IK.nil hR
  · rename_i r hr
    split
    · exact IK.nil hR
    · rename_i lb hlb
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have h0 := hR.bumpRecv m.ballot
      dsimp only
      split
      · exact IK.nil h0
      split
      · exact IK.nil h0
      split
      · exact IK.nil h0
      split
      · exact IK.nil h0
      split
      · exact IK.nil h0
      split
      · refine ⟨(cw_ik ?h1 m.x alive).1, IO.append (IO.append (IO.append (fun o ho => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
            rcases ho with rfl | rfl <;> trivial) (cw_ik ?h1 m.x alive).2.1)
          (cw_ik ?h1 m.x alive).2.2) (io_sendAll trivial)⟩
        exact h0.setInst m.x _ (irec_np np_com)
      split
      · exact ⟨h0.setInst m.x _ (irec_np np_acc),
          IO.append (IO.single trivial) (io_sendAll trivial)⟩
      · exact IK.nil (h0.setInst_same hr' _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl))

/-- `hPropose`'s pre-accept event is its replica's own, at its initial ballot. -/
theorem hPropose_pa (τ : RState C) (alive : Nat → Bool) (props : List (Proposal C)) :
    ∀ x b c s d v, Out.ev (.preAccepted x b c s d v) ∈ (hPropose τ alive props).2 →
      x.q = τ.id ∧ b = τ.id := by
  intro x b c s d v ho
  unfold hPropose at ho
  split at ho
  · cases ho
  · unfold startPhase1 at ho
    dsimp only at ho
    rcases List.mem_append.mp ho with ho | ho
    · simp only [List.mem_singleton, Out.ev.injEq, Ev.preAccepted.injEq] at ho
      obtain ⟨rfl, rfl, -⟩ := ho
      exact ⟨rfl, rfl⟩
    · obtain ⟨q, _, h⟩ := mem_sendAll.mp ho; cases h

theorem hPropose_ik {τ : RState C} (hR : IRecs P τ) (alive : Nat → Bool) (props : List (Proposal C))
    (hown : ∀ x b c s d v, Out.ev (.preAccepted x b c s d v) ∈ (hPropose τ alive props).2 →
      P x c s d) :
    IK P (hPropose τ alive props) := by
  have hown' := hown
  unfold hPropose at hown' ⊢
  split
  · exact IK.nil hR
  · rename_i hc
    simp only [hc, ↓reduceIte] at hown'
    unfold startPhase1 at hown' ⊢
    dsimp only at hown' ⊢
    have hp := hown' _ _ _ _ _ _ (List.mem_append_left _ (List.mem_singleton_self _))
    refine ⟨((hR.crtSet _).setInst _ _ (irec_set rfl rfl rfl hp)).updateConflicts _ _ _,
      IO.append (IO.single hp) (io_sendAll hp)⟩

end Blocks

/-! ## The system invariant -/

section Mono

variable {P P' : InstId → List C → Int → List Int → Prop}

theorem IRep.mono (hP : ∀ x c s d, P x c s d → P' x c s d) {e : PrepareReply C} (h : IRep P e) :
    IRep P' e := fun hs => hP _ _ _ _ (h hs)

theorem IRecs.mono (hP : ∀ x c s d, P x c s d → P' x c s d) {σ : RState C} (h : IRecs P σ) :
    IRecs P' σ := by
  intro x r hr hs
  obtain ⟨c, d, h1, h2, h3, h4⟩ := h x r hr hs
  exact ⟨c, d, h1, h2, h3, hP _ _ _ _ h4⟩

theorem IEv.mono (hP : ∀ x c s d, P x c s d → P' x c s d) {e : Ev C} (h : IEv P e) : IEv P' e := by
  cases e with
  | preAccepted => exact hP _ _ _ _ h
  | validated => exact hP _ _ _ _ h
  | selfReply e => exact IRep.mono hP h
  | _ => trivial

theorem IMsg.mono (hP : ∀ x c s d, P x c s d → P' x c s d) {m : Msg C} (h : IMsg P m) :
    IMsg P' m := by
  cases m with
  | preAccept => exact hP _ _ _ _ h
  | validate => exact hP _ _ _ _ h
  | prepareReply e => exact IRep.mono hP h
  | _ => trivial

end Mono

/-- **`initUnique`'s invariant**: every record, event and message carries the owner's triple. -/
structure InitInv (S : Sys C) : Prop where
  st : ∀ i, IRecs (OwnInit S) (S.rs i)
  ev : ∀ p e, (p, e) ∈ S.evs → IEv (OwnInit S) e
  msg : ∀ fr to m, (fr, to, m) ∈ S.sent → IMsg (OwnInit S) m

theorem ownInit_mono {S S' : Sys C} (he : ∀ a ∈ S.evs, a ∈ S'.evs) :
    ∀ x c s d, OwnInit S x c s d → OwnInit S' x c s d :=
  fun _ _ _ _ ⟨v, h⟩ => ⟨v, he _ h⟩

theorem InitInv.apply {S : Sys C} (hI : InitInv S) (i : Nat) {p : RState C × List (Out C)}
    (hk : IK (OwnInit (S.apply i p.1 p.2)) p) : InitInv (S.apply i p.1 p.2) := by
  have hmo := ownInit_mono (S := S) (S' := S.apply i p.1 p.2)
    (fun a h => by rcases a with ⟨q, e⟩; exact mem_apply_evs.mpr (Or.inl h))
  refine ⟨fun j => ?_, fun q e he => ?_, fun fr to m hm => ?_⟩
  · rw [show (S.apply i p.1 p.2).rs j = if j = i then p.1 else S.rs j from apply_rs_eq j]
    split
    · exact hk.1
    · exact (hI.st j).mono hmo
  · rcases mem_apply_evs.mp he with he0 | ⟨rfl, ho⟩
    · exact (hI.ev q e he0).mono hmo
    · exact hk.2 _ ho
  · rcases mem_apply_sent.mp hm with hm0 | ⟨rfl, ho⟩
    · exact (hI.msg fr to m hm0).mono hmo
    · exact hk.2 _ ho

theorem initInv_step {S S' : Sys C} (hN : NamesInv S) (hB : BallotInv S) (hRp : RepInv S)
    (hI : InitInv S) (hs : Step S S') : InitInv S' := by
  have hG : Grows S S' := hs.grows
  have hmo : ∀ x c s d, OwnInit S x c s d → OwnInit S' x c s d :=
    ownInit_mono (fun a h => hG.evs.subset h)
  cases hs with
  | propose i alive props hi _ _ =>
    refine hI.apply i (hPropose_ik ((hI.st i).mono hmo) alive props ?_)
    intro x b c s d v ho
    obtain ⟨hx, hb⟩ := hPropose_pa (S.rs i) alive props x b c s d v ho
    rw [hN.id i] at hx hb
    refine ⟨v, ?_⟩
    rw [hx, ← hb]
    exact mem_apply_evs.mpr (Or.inr ⟨rfl, ho⟩)
  | deliver fr to alive m rest _ hnet =>
    have hmem : (fr, to, m) ∈ S.sent := hB.net fr to m (by rw [hnet]; exact List.mem_cons_self ..)
    have hI0 : InitInv ({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C) :=
      ⟨hI.st, hI.ev, hI.msg⟩
    refine hI0.apply to ?_
    have hR := (hI.st to).mono hmo
    have hM := (hI.msg fr to m hmem).mono hmo
    show IK _ (hMsg (S.rs to) alive m)
    cases m with
    | prepare pm => exact hPrepare_ik hR pm
    | prepareReply pm =>
      refine hPrepareReply_ik hR alive pm hM (fun r lb hr hl e he => ?_)
      obtain ⟨hex, -, hprov⟩ := (hRp.st to pm.x r lb hr hl).1 e he
      refine ⟨hex, ?_⟩
      rcases hprov with ⟨-, hev⟩ | hsn
      · exact (hI.ev to _ hev).mono hmo
      · exact (hI.msg _ _ _ hsn).mono hmo
    | preAccept pm => exact hPreAccept_ik hR pm hM
    | preAcceptReply pm => exact hPreAcceptReply_ik hR alive pm
    | accept am => exact hAccept_ik hR am
    | acceptReply am => exact hAcceptReply_ik hR alive am
    | commit am => exact hCommit_ik hR alive am
    | validate am => exact hValidate_ik hR am hM
    | validateOK vm => exact hValidateOK_ik hR alive vm
    | waiting w => exact hWaiting_ik hR alive w
  | lose fr to m rest hnet => exact ⟨hI.st, hI.ev, hI.msg⟩
  | recover i alive x _ _ _ =>
    exact hI.apply i (hRecover_ik ((hI.st i).mono hmo) alive x)
  | beLeader i _ =>
    refine ⟨fun j => ?_, hI.ev, hI.msg⟩
    by_cases h : j = i
    · subst h; intro x r hr; simp at hr; exact hI.st j x r hr
    · intro x r hr; simp [upd_other _ _ _ _ h] at hr; exact hI.st j x r hr

theorem initInv_init (t : Bool) : InitInv (Sys.init (C := C) t) :=
  ⟨fun i x r h => by simp [Sys.init, RState.init] at h, fun p e h => by simp [Sys.init] at h,
   fun fr to m h => by simp [Sys.init] at h⟩

theorem initInv_reachable : ∀ S : Sys C, Reachable S → InitInv S :=
  reachable_induction _ initInv_init (fun S _ hR hI hs =>
    initInv_step (namesInv_reachable S hR) (ballotInv_reachable S hR) (repInv_reachable S hR) hI hs)

theorem mem_le_one_eq {α : Type} {l : List α} (hl : l.length ≤ 1) {a b : α} (ha : a ∈ l)
    (hb : b ∈ l) : a = b := by
  match l, hl with
  | [], _ => cases ha
  | [y], _ =>
    simp only [List.mem_singleton] at ha hb
    rw [ha, hb]

/-- Every pre-accept and validation of `x` carries the owner's triple. -/
theorem ownInit_of (S : Sys C) (hR : Reachable S) {p : Nat} {x : InstId} {c : List C} {s : Int}
    {d : List Int} (h : (∃ v, preAcc S p x c s d v) ∨ validatedBy S p x c s d) :
    OwnInit S x c s d := by
  have hI := initInv_reachable S hR
  rcases h with ⟨v, b, he⟩ | ⟨b, inv, he⟩
  · exact hI.ev p _ he
  · exact hI.ev p _ he

/-- **`initUnique`** (an `Inv` conjunct) holds of every reachable system. -/
theorem initUnique_reachable (S : Sys C) (hR : Reachable S) : initUnique S := by
  intro p p' x c c' s s' d d' h h'
  obtain ⟨v, hv⟩ := ownInit_of S hR h
  obtain ⟨v', hv'⟩ := ownInit_of S hR h'
  have hone := preAcceptOnce_reachable S hR x.q x
  have hf : ∀ c s d v, (x.q, Ev.preAccepted x (x.q : Int) c s d v) ∈ S.evs →
      (x.q, Ev.preAccepted x (x.q : Int) c s d v) ∈ S.evs.filter (fun pe => decide (pe.1 = x.q) &&
        match pe.2 with
        | .preAccepted y .. => decide (y = x)
        | _ => false) := by
    intro c s d v h
    exact List.mem_filter.mpr ⟨h, by simp⟩
  have heq := mem_le_one_eq hone (hf _ _ _ _ hv) (hf _ _ _ _ hv')
  simp only [Prod.mk.injEq, Ev.preAccepted.injEq, true_and] at heq
  exact ⟨heq.1, heq.2.1, heq.2.2.1⟩

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

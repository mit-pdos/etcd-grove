/-
The instance names (notes/epaxos-optimized-quorum-plan.md §11.2, "Identity and names": A-id, A-crt,
A-named, A-evInst) and the two `Inv` conjuncts they give, `ownRowFresh` and `preAcceptOnce`.

Every instance a replica holds, every message sent and every event names an instance `x` with
`x.i ≤ crtInstance[x.q]` of its owner `x.q` (`okName (ownerCrt S)`), and every replica's
`crtInstance[q]` is at most the owner's; a replica's instance pre-accepted is held with a status
other than NONE (the status only ever rises from NONE, never back). `startPhase1`'s instance is past
the owner's `crtInstance`, so fresh: no other replica names it, the owner holds nothing there, and it
has no pre-accept yet; `hPreAccept` pre-accepts only at status NONE. So each replica pre-accepts each
instance at most once.

The handlers are proved in the right-composition style of `LbKeep.lean` (`NK`, `NKP`), with a fixed
bound `B` (the owners' `crtInstance`s before the step): the step only names instances it holds, or
the message's, which are within `B`. `hPropose` (which raises its owner's bound) and `hPreAccept`
(the one handler, with `startPhase1`, that pre-accepts) are proved apart.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Ballots

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

/-- `x` is within the bounds `B` (the owners' `crtInstance`s). -/
def okName (B : Nat → Int) (x : InstId) : Prop := (x.i : Int) ≤ B x.q

theorem okName.mono {B B' : Nat → Int} (hle : ∀ q, B q ≤ B' q) {x : InstId} (h : okName B x) :
    okName B' x := Int.le_trans h (hle x.q)

/-- The instance a message is about. -/
def Msg.inst : Msg C → InstId
  | .prepare m => m.x
  | .prepareReply m => m.x
  | .preAccept m => m.x
  | .preAcceptReply m => m.x
  | .accept m => m.x
  | .acceptReply m => m.x
  | .commit m => m.x
  | .validate m => m.x
  | .validateOK m => m.x
  | .waiting m => m.x

/-- The instance an event is about. -/
def Ev.inst : Ev C → InstId
  | .preAccepted x .. => x
  | .accepted x .. => x
  | .validated x .. => x
  | .waitingSent x _ => x
  | .committed x .. => x
  | .fastCommit x _ => x
  | .recAccept x .. => x
  | .selfReply m => m.x

/-- A pre-accept event. -/
def Ev.isPA : Ev C → Bool
  | .preAccepted .. => true
  | _ => false

/-- An output names an instance within `B`. -/
def OutName (B : Nat → Int) : Out C → Prop
  | .send _ m => okName B m.inst
  | .ev e => okName B e.inst
  | .repropose _ => True

/-- An output names an instance within `B` and is no pre-accept. -/
def OutOK (B : Nat → Int) : Out C → Prop
  | .send _ m => okName B m.inst
  | .ev e => okName B e.inst ∧ e.isPA = false
  | .repropose _ => True

theorem OutName.mono {B B' : Nat → Int} (hle : ∀ q, B q ≤ B' q) {o : Out C} (h : OutName B o) :
    OutName B' o := by
  cases o with
  | send _ m => exact okName.mono hle h
  | ev e => exact okName.mono hle h
  | repropose _ => trivial

theorem OutOK.name {B : Nat → Int} {o : Out C} (h : OutOK B o) : OutName B o := by
  cases o with
  | send _ m => exact h
  | ev e => exact h.1
  | repropose _ => trivial

/-- A replica's state names only instances within `B`, and its `crtInstance` is within `B`. -/
def NamesSt (B : Nat → Int) (σ : RState C) : Prop :=
  (∀ x r, σ.inst x = some r → okName B x) ∧ ∀ q, σ.crtInstance q ≤ B q

theorem NamesSt.mono {B B' : Nat → Int} (hle : ∀ q, B q ≤ B' q) {σ : RState C}
    (h : NamesSt B σ) : NamesSt B' σ :=
  ⟨fun x r hr => (h.1 x r hr).mono hle, fun q => Int.le_trans (h.2 q) (hle q)⟩

/-- `σ` names within `B`, and every instance of `τ` past NONE is still held past NONE in `σ`. -/
def NK (B : Nat → Int) (τ σ : RState C) : Prop :=
  NamesSt B σ ∧ ∀ x r, τ.inst x = some r → r.status ≠ stNONE →
    ∃ r', σ.inst x = some r' ∧ r'.status ≠ stNONE

/-- A handler's result from `τ`: its state as `NK`, its outputs named within `B`, no pre-accept. -/
def NKP (B : Nat → Int) (τ : RState C) (p : RState C × List (Out C)) : Prop :=
  NK B τ p.1 ∧ ∀ o ∈ p.2, OutOK B o

theorem setInst_inst_self (σ : RState C) (x : InstId) (r : InstRec C) :
    (σ.setInst x r).inst x = some r := by simp

theorem updateConflicts_setInst_self (σ : RState C) (x y : InstId) (r : InstRec C) (cmds : List C)
    (s : Int) : (updateConflicts (σ.setInst x r) cmds y s).inst x = some r := by simp

theorem getOrDefault_snd_of {σ : RState C} {x : InstId} {r : InstRec C} (h : σ.inst x = some r) :
    (getOrDefault σ x).2 = r := by
  unfold getOrDefault; rw [h]

namespace NK

variable {B : Nat → Int} {τ σ υ : RState C}

theorem refl (h : NamesSt B σ) : NK B σ σ := ⟨h, fun _ r hr hs => ⟨r, hr, hs⟩⟩

theorem trans (h : NK B τ σ) (h' : NK B σ υ) : NK B τ υ :=
  ⟨h'.1, fun x r hr hs => by
    obtain ⟨r1, hr1, hs1⟩ := h.2 x r hr hs; exact h'.2 x r1 hr1 hs1⟩

theorem held (h : NK B τ σ) {x : InstId} {r : InstRec C} (hx : σ.inst x = some r) : okName B x :=
  h.1.1 x r hx

theorem of_eq (h : NK B τ σ) {σ' : RState C} (hi : σ'.inst = σ.inst)
    (hc : σ'.crtInstance = σ.crtInstance) : NK B τ σ' := by
  refine ⟨⟨fun x r hr => ?_, fun q => ?_⟩, fun x r hr hs => ?_⟩
  · rw [hi] at hr; exact h.1.1 x r hr
  · rw [hc]; exact h.1.2 q
  · rw [hi]; exact h.2 x r hr hs

theorem bumpRecv (h : NK B τ σ) (b : Int) : NK B τ (σ.bumpRecv b) := h.of_eq (by simp) (by simp)
theorem updateConflicts (h : NK B τ σ) (cmds : List C) (x : InstId) (seq : Int) :
    NK B τ (model.updateConflicts σ cmds x seq) := h.of_eq rfl rfl
theorem waitingRecoveries (h : NK B τ σ) (l : List InstId) :
    NK B τ { σ with waitingRecoveries := l } := h.of_eq rfl rfl

theorem bumpCrt (h : NK B τ σ) (q : Nat) (n : Int) (hn : n ≤ B q) : NK B τ (σ.bumpCrt q n) := by
  refine ⟨⟨fun x r hr => h.1.1 x r (by simpa using hr), fun q' => ?_⟩,
    fun x r hr hs => by simpa using h.2 x r hr hs⟩
  unfold RState.bumpCrt
  split
  · dsimp only
    rw [upd_apply]
    split
    · rename_i hq; subst hq; exact hn
    · exact h.1.2 q'
  · exact h.1.2 q'

theorem setInst (h : NK B τ σ) (x : InstId) (r : InstRec C) (hok : okName B x)
    (hs : ∀ r0, σ.inst x = some r0 → r0.status ≠ stNONE → r.status ≠ stNONE) :
    NK B τ (σ.setInst x r) := by
  refine ⟨⟨fun x' r' hr => ?_, fun q => h.1.2 q⟩, fun x' r' hr hs' => ?_⟩
  · simp only [setInst_inst, upd_apply] at hr
    split at hr
    · rename_i he; subst he; exact hok
    · exact h.1.1 x' r' hr
  · obtain ⟨r1, hr1, hs1⟩ := h.2 x' r' hr hs'
    by_cases he : x' = x
    · subst he; exact ⟨r, by simp, hs r1 hr1 hs1⟩
    · exact ⟨r1, by simp [upd_other _ _ _ _ he, hr1], hs1⟩

theorem setInst_held (h : NK B τ σ) {x : InstId} {r0 : InstRec C} (hx : σ.inst x = some r0)
    (r : InstRec C) (hs : r0.status ≠ stNONE → r.status ≠ stNONE) : NK B τ (σ.setInst x r) :=
  h.setInst x r (h.held hx) (fun r1 h1 => by rw [hx] at h1; cases h1; exact hs)

theorem getOrDefault (h : NK B τ σ) (x : InstId) (hok : okName B x) :
    NK B τ (model.getOrDefault σ x).1 := by
  unfold model.getOrDefault
  split
  · exact h
  · rename_i hn
    exact h.setInst _ _ hok (fun r0 h0 _ => by rw [hn] at h0; cases h0)

theorem modLb (h : NK B τ σ) (x : InstId) (f : LbRec C → LbRec C) : NK B τ (model.modLb σ x f) := by
  unfold model.modLb
  split
  · rename_i r hr
    split
    · exact h.setInst_held hr _ id
    · exact h
  · exact h

end NK

namespace NKP

variable {B : Nat → Int} {τ σ : RState C}

theorem of (h : NK B τ σ) {p : RState C × List (Out C)} (hk : NKP B σ p) : NKP B τ p :=
  ⟨h.trans hk.1, hk.2⟩

theorem of' (h : NK B τ σ) {p : RState C × List (Out C)} (hk : NamesSt B σ → NKP B σ p) :
    NKP B τ p := of h (hk h.1)

theorem seq {σ1 σ2 : RState C} {o1 o2 : List (Out C)} (h1 : NKP B τ (σ1, o1))
    (h2 : NKP B σ1 (σ2, o2)) : NKP B τ (σ2, o1 ++ o2) :=
  ⟨h1.1.trans h2.1, fun o ho => (List.mem_append.mp ho).elim (h1.2 o) (h2.2 o)⟩

theorem seq' {σ1 σ2 : RState C} {o1 o2 : List (Out C)} (h1 : NKP B τ (σ1, o1))
    (h2 : NamesSt B σ1 → NKP B σ1 (σ2, o2)) : NKP B τ (σ2, o1 ++ o2) := seq h1 (h2 h1.1.1)

theorem nil (h : NK B τ σ) : NKP B τ (σ, []) := ⟨h, fun _ h => by cases h⟩

theorem pre {l os : List (Out C)} (he : ∀ o ∈ l, OutOK B o) (h : NKP B τ (σ, os)) :
    NKP B τ (σ, l ++ os) :=
  ⟨h.1, fun o ho => (List.mem_append.mp ho).elim (he o) (h.2 o)⟩

end NKP

/-! ## Outputs -/

section
variable {B : Nat → Int}

theorem outOK_sendAll {to : List Nat} {m : Msg C} (hm : okName B m.inst) :
    ∀ o ∈ sendAll to m, OutOK B o := by
  intro o ho; obtain ⟨q, _, rfl⟩ := mem_sendAll.mp ho; exact hm

theorem outOK_bcastAcceptOf {τ : RState C} {alive : Nat → Bool} {x : InstId} {lb : LbRec C}
    (hx : okName B x) : ∀ o ∈ bcastAcceptOf τ alive x lb, OutOK B o := by
  unfold bcastAcceptOf; exact outOK_sendAll hx

theorem outOK_bcastCommitOf {τ : RState C} {alive : Nat → Bool} {x : InstId} {lb : LbRec C}
    (hx : okName B x) : ∀ o ∈ bcastCommitOf τ alive x lb, OutOK B o := by
  unfold bcastCommitOf; exact outOK_sendAll hx

theorem outOK_waitings {x : InstId} (hx : okName B x) (l : List Nat) (k : Int) :
    ∀ o ∈ l.map (fun q => Out.send q (.waiting ⟨x, k⟩ : Msg C)), OutOK B o := by
  intro o ho; simp only [List.mem_map] at ho; obtain ⟨q, _, rfl⟩ := ho; exact hx

/-! ## The building blocks -/

theorem committedHere_nk {τ : RState C} (h : NamesSt B τ) (x : InstId) :
    NKP B τ (committedHere τ x) := by
  unfold committedHere
  repeat' split
  all_goals first
    | exact NKP.nil (NK.refl h)
    | skip
  rename_i r hr _ _ lb hlb _ ps _
  refine ⟨(NK.refl h).setInst_held hr _ id, fun o ho => ?_⟩
  simp only [List.mem_map] at ho
  obtain ⟨p, _, rfl⟩ := ho
  trivial

theorem recoveryAccept_nk {τ : RState C} (h : NamesSt B τ) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) (fv : Bool) :
    NKP B τ (recoveryAccept τ alive x cmds seq deps fv) := by
  unfold recoveryAccept
  split
  · rename_i r hr
    split
    · have hx : okName B x := h.1 x r hr
      refine ⟨(((NK.refl h).setInst_held hr _ (fun _ => by simp [stACCEPTED, stNONE])).bumpCrt _ _
        hx).updateConflicts _ _ _, fun o ho => ?_⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with (ho | ho) | ho
      · subst ho; exact ⟨hx, rfl⟩
      · split at ho
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; subst ho; exact ⟨hx, rfl⟩
        · cases ho
      · exact outOK_bcastAcceptOf hx o ho
    · exact NKP.nil (NK.refl h)
  · exact NKP.nil (NK.refl h)

theorem recoveryCommit_nk {τ : RState C} (h : NamesSt B τ) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) :
    NKP B τ (recoveryCommit τ alive x cmds seq deps) := by
  unfold recoveryCommit
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      dsimp only
      have hx : okName B x := h.1 x r hr
      have hk := (((NK.refl h).setInst_held hr
        { r with lb := some { lb with preparing := false, validating := false, waiting := false,
                                      cmds := some cmds, seq := seq, deps := deps,
                                      status := stCOMMITTED, ballot := lb.lastTriedBallot },
                 cmds := some cmds, seq := seq, deps := deps, bal := lb.lastTriedBallot,
                 vbal := lb.lastTriedBallot, status := stCOMMITTED }
          (fun _ => by simp [stCOMMITTED, stNONE])).bumpCrt x.q x.i hx).updateConflicts cmds x seq
      have hc := NKP.of' hk (fun hs => committedHere_nk hs x)
      refine ⟨hc.1, fun o ho => ?_⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with (ho | ho) | ho
      · subst ho; exact ⟨hx, rfl⟩
      · exact hc.2 o ho
      · exact outOK_bcastCommitOf hx o ho
    · exact NKP.nil (NK.refl h)
  · exact NKP.nil (NK.refl h)

theorem endWait_nk {τ : RState C} (h : NamesSt B τ) (alive : Nat → Bool) (x : InstId)
    {p : RState C × List (Out C)} (he : endWait τ alive x = some p) : NKP B τ p := by
  unfold endWait at he
  dsimp only at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (injection he with he; subst he
       first | exact recoveryCommit_nk h .. | exact recoveryAccept_nk h ..)

theorem recoveryLB_nk {τ : RState C} (h : NamesSt B τ) (x : InstId) (b : Int) :
    NK B τ (recoveryLB τ x b).1 := by
  rcases hh : recoveryLB τ x b with ⟨τ', _ | lb⟩
  · rcases recoveryLB_none hh with rfl | ⟨r, lb, hr, hlb, rfl⟩
    · exact NK.refl h
    · exact (NK.refl h).setInst_held hr _ id
  · rw [(recoveryLB_some hh).1]; exact NK.refl h

theorem recoveryLB_nk_of {τ τ' : RState C} (h : NamesSt B τ) {x : InstId} {b : Int}
    {o : Option (LbRec C)} (hh : recoveryLB τ x b = (τ', o)) : NK B τ τ' := by
  have := recoveryLB_nk h x b; rw [hh] at this; exact this

theorem checkWaitingPass_nk {τ : RState C} (h : NamesSt B τ) (alive : Nat → Bool) :
    NKP B τ ((checkWaitingPass τ alive).1, (checkWaitingPass τ alive).2.1) := by
  unfold checkWaitingPass
  dsimp only
  have key := foldl_inv
    (fun acc : RState C × List (Out C) × List InstId × Bool => NKP B τ (acc.1, acc.2.1))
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
    τ.waitingRecoveries (τ, [], [], false) (NKP.nil (NK.refl h)) ?_
  · exact ⟨key.1.waitingRecoveries _, key.2⟩
  · intro acc iid _ hacc
    rcases acc with ⟨σ1, outs, still, pr⟩
    dsimp only at hacc ⊢
    split
    · exact hacc
    · split
      · exact hacc
      · rcases hr : recoveryLB σ1 iid _ with ⟨σ2, _ | lb⟩
        · dsimp only
          exact ⟨hacc.1.trans (recoveryLB_nk_of hacc.1.1 hr), hacc.2⟩
        · dsimp only
          have he2 := (recoveryLB_some hr).1
          subst he2
          rcases he : endWait σ2 alive iid with _ | ⟨σ3, o⟩
          · exact hacc
          · dsimp only
            have hk := NKP.seq hacc (endWait_nk hacc.1.1 alive iid he)
            exact ⟨hk.1.modLb _ _, hk.2⟩

theorem checkWaitingN_nk (alive : Nat → Bool) (k : Nat) {τ : RState C} (h : NamesSt B τ) :
    NKP B τ (checkWaitingN alive k τ) := by
  induction k generalizing τ with
  | zero => exact NKP.nil (NK.refl h)
  | succ k ih =>
    unfold checkWaitingN
    dsimp only
    split
    · exact NKP.seq (checkWaitingPass_nk h alive) (ih (checkWaitingPass_nk h alive).1.1)
    · have := checkWaitingPass_nk h alive
      simpa using this

theorem checkWaiting_nk {τ : RState C} (h : NamesSt B τ) (alive : Nat → Bool) :
    NKP B τ (checkWaiting τ alive) :=
  checkWaitingN_nk alive _ h

theorem validateHere_nk {τ : RState C} (h : NamesSt B τ) (x : InstId) (b : Int) (cmds : List C)
    (seq : Int) (deps : List Int) (hx : okName B x) :
    NK B τ (validateHere τ x b cmds seq deps).1 ∧
      ∀ o ∈ (validateHere τ x b cmds seq deps).2.2, OutOK B o := by
  unfold validateHere
  dsimp only
  have h1 := (NK.refl h).getOrDefault x hx
  have h2 := Mono.getOrDefault_snd_eq τ x
  refine ⟨((h1.setInst_held h2 _ (fun h => by exact h)).bumpCrt _ _ hx).updateConflicts _ _ _, ?_⟩
  intro o ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  subst ho; exact ⟨hx, rfl⟩

theorem validateHere_ok_x (τ : RState C) (x : InstId) (b : Int) (cmds : List C) (seq : Int)
    (deps : List Int) : (validateHere τ x b cmds seq deps).2.1.x = x := by
  unfold validateHere; rfl

theorem waitingK_nk {τ σ : RState C} (h : NK B τ σ) (x : InstId) (k : Int) :
    NK B τ (match σ.inst x with
      | some r => if k > r.waitingK then σ.setInst x { r with waitingK := k } else σ
      | none => σ) := by
  split
  · rename_i r hr
    split
    · exact h.setInst_held hr _ id
    · exact h
  · exact h

/-! ## The handlers (all but `hPreAccept` and `hPropose`) -/

theorem hPrepare_nk {τ : RState C} (h : NamesSt B τ) (m : Prepare) (hm : okName B m.x) :
    NKP B τ (hPrepare τ m) := by
  unfold hPrepare
  dsimp only
  have h0 := ((NK.refl h).bumpRecv m.ballot).getOrDefault m.x hm
  have h2 := Mono.getOrDefault_snd_eq (τ.bumpRecv m.ballot) m.x
  split
  · exact NKP.nil h0
  · refine ⟨h0.setInst_held h2 _ id, fun o ho => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    subst ho; exact hm

theorem hValidate_nk {τ : RState C} (h : NamesSt B τ) (m : Accept C) (hm : okName B m.x) :
    NKP B τ (hValidate τ m) := by
  unfold hValidate
  dsimp only
  have h0 := ((NK.refl h).bumpRecv m.ballot).getOrDefault m.x hm
  split
  · exact NKP.nil h0
  · have hv := validateHere_nk h0.1 m.x m.ballot m.command m.seq m.deps hm
    refine ⟨h0.trans hv.1, fun o ho => ?_⟩
    rcases List.mem_append.mp ho with ho | ho
    · exact hv.2 o ho
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho
      simp only [OutOK, Msg.inst, validateHere_ok_x]
      exact hm

theorem hWaiting_nk {τ : RState C} (h : NamesSt B τ) (alive : Nat → Bool) (m : Waiting)
    (hm : okName B m.x) : NKP B τ (hWaiting τ alive m) := by
  unfold hWaiting
  dsimp only
  split
  · exact NKP.nil (NK.refl h)
  · have h1 := (NK.refl h).getOrDefault m.x hm
    have h2 := Mono.getOrDefault_snd_eq τ m.x
    have h3 : NK B τ (if m.k > (getOrDefault τ m.x).2.waitingK then
        (getOrDefault τ m.x).1.setInst m.x { (getOrDefault τ m.x).2 with waitingK := m.k }
        else (getOrDefault τ m.x).1) := by
      split
      · exact h1.setInst_held h2 _ id
      · exact h1
    exact NKP.of' h3 (fun hs => checkWaiting_nk hs alive)

theorem hCommit_nk {τ : RState C} (h : NamesSt B τ) (alive : Nat → Bool) (m : Accept C)
    (hm : okName B m.x) : NKP B τ (hCommit τ alive m) := by
  unfold hCommit
  dsimp only
  have h0 := (((NK.refl h).bumpCrt m.x.q m.x.i hm).bumpRecv m.ballot).getOrDefault m.x hm
  have h2 := Mono.getOrDefault_snd_eq ((τ.bumpCrt m.x.q m.x.i).bumpRecv m.ballot) m.x
  split
  · exact NKP.nil h0
  · split
    · exact NKP.nil h0
    · rw [List.append_assoc]
      exact NKP.pre (by outs_split <;> first | rfl | exact hm) (NKP.seq' (NKP.of'
        ((h0.setInst_held h2 _ (fun _ => by simp [stCOMMITTED, stNONE])).updateConflicts _ _ _)
        (fun hs => committedHere_nk hs m.x)) (fun hs => checkWaiting_nk hs alive))

theorem hAccept_nk {τ : RState C} (h : NamesSt B τ) (m : Accept C) (hm : okName B m.x) :
    NKP B τ (hAccept τ m) := by
  unfold hAccept
  dsimp only
  have h0 := (((NK.refl h).bumpRecv m.ballot).bumpCrt m.x.q m.x.i hm).getOrDefault m.x hm
  have h2 := Mono.getOrDefault_snd_eq ((τ.bumpRecv m.ballot).bumpCrt m.x.q m.x.i) m.x
  split
  · exact NKP.nil h0
  · split
    · refine ⟨h0, fun o ho => ?_⟩
      simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho; exact hm
    · refine ⟨(h0.setInst_held h2 _ (fun _ => by simp [stACCEPTED, stNONE])).updateConflicts _ _ _,
        fun o ho => ?_⟩
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at ho
      rcases ho with rfl | rfl
      · exact ⟨hm, rfl⟩
      · exact hm

theorem hAcceptReply_nk {τ : RState C} (h : NamesSt B τ) (alive : Nat → Bool) (m : AcceptReply) :
    NKP B τ (hAcceptReply τ alive m) := by
  unfold hAcceptReply
  split
  · exact NKP.nil (NK.refl h)
  · rename_i r hr
    split
    · exact NKP.nil (NK.refl h)
    · rename_i lb hlb
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have hx : okName B m.x := h.1 _ _ hr
      have h0 := (NK.refl h).bumpRecv m.ballot
      dsimp only
      split
      · exact NKP.nil h0
      split
      · exact NKP.nil h0
      split
      · exact NKP.nil h0
      split
      · have hS : NK B τ ((τ.bumpRecv m.ballot).setInst m.x
            { r with lb := some { lb with acceptOKs := lb.acceptOKs + 1, status := stCOMMITTED },
                     status := stCOMMITTED }) :=
          h0.setInst_held hr' _ (fun _ => by simp [stCOMMITTED, stNONE])
        have hc := NKP.of' hS (fun hs => committedHere_nk hs m.x)
        have hw := NKP.of' hc.1 (fun hs => checkWaiting_nk hs alive)
        refine ⟨hw.1, ?_⟩
        outs_split
        all_goals first | rfl | exact hx | exact hc.2 | exact hw.2 | exact outOK_bcastCommitOf hx
      · exact ⟨h0.setInst_held hr' _ id, by outs_split⟩

theorem hPreAcceptReply_nk {τ : RState C} (h : NamesSt B τ) (alive : Nat → Bool)
    (m : PreAcceptReply) : NKP B τ (hPreAcceptReply τ alive m) := by
  unfold hPreAcceptReply
  split
  · exact NKP.nil (NK.refl h)
  · rename_i r hr
    split
    · exact NKP.nil (NK.refl h)
    · rename_i lb hlb
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have hx : okName B m.x := h.1 _ _ hr
      have h0 := (NK.refl h).bumpRecv m.ballot
      dsimp only
      split
      · exact NKP.nil h0
      split
      · exact NKP.nil h0
      split
      · exact NKP.nil h0
      split
      · exact NKP.nil h0
      split
      · exact NKP.nil h0
      split
      · refine ⟨?_, ?_⟩
        · exact (NKP.of' (NKP.of' (h0.setInst_held hr' _ (fun _ => by simp [stCOMMITTED, stNONE]))
            (fun hs => committedHere_nk hs m.x)).1 (fun hs => checkWaiting_nk hs alive)).1
        · outs_split
          all_goals first | rfl | exact hx | exact outOK_bcastCommitOf hx | skip
          · exact (NKP.of' (h0.setInst_held hr' _ (fun _ => by simp [stCOMMITTED, stNONE]))
              (fun hs => committedHere_nk hs m.x)).2
          · exact (NKP.of' (NKP.of' (h0.setInst_held hr' _
              (fun _ => by simp [stCOMMITTED, stNONE])) (fun hs => committedHere_nk hs m.x)).1
              (fun hs => checkWaiting_nk hs alive)).2
      split
      · refine ⟨h0.setInst_held hr' _ (fun _ => by simp [stACCEPTED, stNONE]), ?_⟩
        outs_split
        all_goals first | rfl | exact hx | exact outOK_bcastAcceptOf hx
      · exact ⟨h0.setInst_held hr' _ id, by outs_split⟩

theorem hValidateOK_nk {τ : RState C} (h : NamesSt B τ) (alive : Nat → Bool) (m : ValidateOK) :
    NKP B τ (hValidateOK τ alive m) := by
  unfold hValidateOK
  dsimp only
  have h0 := (NK.refl h).bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact NKP.nil (h0.trans (recoveryLB_nk_of h0.1 hr))
  · obtain ⟨he, r, hrr, hlb, -, -, -⟩ := recoveryLB_some hr
    subst he
    have hx : okName B m.x := h0.1.1 _ _ hrr
    dsimp only
    have hm := h0.modLb m.x (fun _ => { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv })
    split
    · exact NKP.nil h0
    split
    · exact NKP.nil h0
    split
    · exact NKP.nil hm
    have hm2 := hm.modLb m.x (fun lb => { lb with validating := false })
    split
    · exact NKP.of' hm2 (fun hs => recoveryAccept_nk hs _ _ _ _ _ _)
    split
    · exact NKP.of' hm2 (fun hs => recoveryAccept_nk hs _ _ _ _ _ _)
    have hm3 := hm2.modLb m.x (fun lb => { lb with waiting := true })
    rw [List.append_assoc]
    refine NKP.pre ?_ (NKP.pre (outOK_waitings hx _ _)
      (NKP.of' ((waitingK_nk hm3 m.x _).waitingRecoveries _) (fun hs => checkWaiting_nk hs alive)))
    outs_split
    all_goals first | rfl | exact hx

theorem recoverFromQuorum_nk {τ : RState C} (h : NamesSt B τ) (alive : Nat → Bool) (x : InstId) :
    NKP B τ (recoverFromQuorum τ alive x) := by
  unfold recoverFromQuorum
  split
  · exact NKP.nil (NK.refl h)
  · rename_i lb hlb
    have hx : okName B x := by
      cases hh : τ.inst x with
      | none => simp [hh] at hlb
      | some r => exact h.1 x r hh
    dsimp only
    split
    · exact recoveryCommit_nk h ..
    split
    · exact recoveryAccept_nk h ..
    split
    · exact recoveryAccept_nk h ..
    split
    · exact recoveryAccept_nk h ..
    split
    · exact recoveryAccept_nk h ..
    rw [List.append_assoc]
    refine NKP.pre (fun o ho => ?_) (NKP.pre ?_ ?_)
    · exact (validateHere_nk ((NK.refl h).modLb x _).1 _ _ _ _ _ hx).2 o ho
    · intro o ho; simp only [List.mem_map] at ho; obtain ⟨q, _, rfl⟩ := ho; exact hx
    · exact NKP.of' (((NK.refl h).modLb x _).trans
        (validateHere_nk ((NK.refl h).modLb x _).1 _ _ _ _ _ hx).1)
        (fun hs => hValidateOK_nk hs alive _)

theorem hPrepareReply_nk {τ : RState C} (h : NamesSt B τ) (alive : Nat → Bool)
    (m : PrepareReply C) : NKP B τ (hPrepareReply τ alive m) := by
  unfold hPrepareReply
  dsimp only
  have h0 := (NK.refl h).bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact NKP.nil (h0.trans (recoveryLB_nk_of h0.1 hr))
  · obtain ⟨he, r, hrr, hlb, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hm := h0.modLb m.x (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] })
    split
    · exact NKP.nil h0
    split
    · exact NKP.nil h0
    split
    · exact NKP.of' hm (fun hs => checkWaiting_nk hs alive)
    split
    · exact NKP.nil hm
    have hm2 := hm.modLb m.x
      (fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length })
    exact NKP.seq' (NKP.of' hm2 (fun hs => recoverFromQuorum_nk hs alive m.x))
      (fun hs => checkWaiting_nk hs alive)

theorem hRecover_nk {τ : RState C} (h : NamesSt B τ) (alive : Nat → Bool) (x : InstId)
    (hx : okName B x) : NKP B τ (hRecover τ alive x) := by
  unfold hRecover
  have key : ∀ (τ0 : RState C) (r0 : InstRec C) (stop : Bool), NK B τ τ0 → τ0.inst x = some r0 →
      NKP B τ (if stop = true then (τ0, ([] : List (Out C))) else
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
    · exact NKP.nil h0
    · split
      · exact NKP.nil h0
      · refine ⟨h0.setInst_held hr0 _ id, fun o ho => ?_⟩
        simp only [List.cons_append, List.nil_append, List.mem_cons] at ho
        rcases ho with rfl | ho
        · exact ⟨hx, rfl⟩
        · unfold bcastPrepare at ho; exact outOK_sendAll hx o ho
  rcases hh : τ.inst x with _ | r0
  · exact key _ _ _ ((NK.refl h).setInst _ _ hx (fun r0 h0 _ => by rw [hh] at h0; cases h0))
      (by simp)
  · exact key _ _ _ (NK.refl h) hh

theorem hMsg_nk {τ : RState C} (h : NamesSt B τ) (alive : Nat → Bool) (m : Msg C)
    (hm : okName B m.inst) (hnp : ∀ a, m ≠ .preAccept a) : NKP B τ (hMsg τ alive m) := by
  cases m with
  | prepare m => exact hPrepare_nk h m hm
  | prepareReply m => exact hPrepareReply_nk h alive m
  | preAccept m => exact absurd rfl (hnp m)
  | preAcceptReply m => exact hPreAcceptReply_nk h alive m
  | accept m => exact hAccept_nk h m hm
  | acceptReply m => exact hAcceptReply_nk h alive m
  | commit m => exact hCommit_nk h alive m hm
  | validate m => exact hValidate_nk h m hm
  | validateOK m => exact hValidateOK_nk h alive m
  | waiting m => exact hWaiting_nk h alive m hm

/-! ## The two handlers that pre-accept -/

theorem hPreAccept_nk {τ : RState C} (h : NamesSt B τ) (m : PreAccept C) (hm : okName B m.x) :
    NK B τ (hPreAccept τ m).1 ∧ ∀ o ∈ (hPreAccept τ m).2, OutName B o := by
  unfold hPreAccept
  dsimp only
  have h0 := (((NK.refl h).bumpRecv m.ballot).bumpCrt m.x.q m.x.i hm).getOrDefault m.x hm
  have h2 := Mono.getOrDefault_snd_eq ((τ.bumpRecv m.ballot).bumpCrt m.x.q m.x.i) m.x
  split
  · exact ⟨h0, fun _ h => by cases h⟩
  · refine ⟨(h0.setInst_held h2 _ (fun _ => ?_)).updateConflicts _ _ _, fun o ho => ?_⟩
    · unfold stPREACCEPTED_EQ stPREACCEPTED stNONE; split <;> simp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · exact hm
      · exact hm

end

theorem filterMap_evOf_sendAll (to : List Nat) (m : Msg C) :
    (sendAll to m).filterMap Out.evOf = [] := by
  unfold sendAll
  induction to with
  | nil => rfl
  | cons q to ih => simp [Out.evOf]

theorem filterMap_evOf_map (os : List (Out C)) (i : Nat) :
    os.filterMap (fun o => (Out.evOf o).map (i, ·)) = (os.filterMap Out.evOf).map (i, ·) := by
  rw [List.map_filterMap]

theorem ev_of_single {os : List (Out C)} {e e' : Ev C} (hev : os.filterMap Out.evOf = [e])
    (ho : Out.ev e' ∈ os) : e' = e := by
  have : e' ∈ os.filterMap Out.evOf := List.mem_filterMap.mpr ⟨_, ho, rfl⟩
  rw [hev] at this; simpa using this

/-- `hPreAccept` pre-accepts only an instance it held at status NONE, or not at all. -/
theorem hPreAccept_facts (τ : RState C) (m : PreAccept C) :
    (hPreAccept τ m).2 = [] ∨ ((∀ r, τ.inst m.x = some r → r.status = stNONE) ∧
      (∃ r, (hPreAccept τ m).1.inst m.x = some r ∧ r.status ≠ stNONE) ∧
      ∃ e, (hPreAccept τ m).2.filterMap Out.evOf = [e] ∧ Ev.inst e = m.x) := by
  unfold hPreAccept
  dsimp only
  split
  · exact Or.inl rfl
  · rename_i hc
    refine Or.inr ⟨fun r hr => ?_, ⟨_, updateConflicts_setInst_self .., ?_⟩, ?_⟩
    · have hr' : ((τ.bumpRecv m.ballot).bumpCrt m.x.q m.x.i).inst m.x = some r := by simpa using hr
      rw [getOrDefault_snd_of hr'] at hc
      simp only [not_or, Bool.not_eq_false, ne_eq, Classical.not_not] at hc
      exact hc.2.2
    · unfold stPREACCEPTED_EQ stPREACCEPTED stNONE; split <;> simp
    · simp [Out.evOf, Ev.inst]

/-- `hPropose` takes the instance just past its owner's `crtInstance` and pre-accepts it. -/
theorem hPropose_facts (τ : RState C) (alive : Nat → Bool) (props : List (Proposal C))
    (hlow : -1 ≤ τ.crtInstance τ.id) :
    hPropose τ alive props = (τ, []) ∨
    ∃ x : InstId, x.q = τ.id ∧ (x.i : Int) = τ.crtInstance τ.id + 1 ∧
      (hPropose τ alive props).1.crtInstance = upd τ.crtInstance τ.id (x.i : Int) ∧
      (∀ y, y ≠ x → (hPropose τ alive props).1.inst y = τ.inst y) ∧
      (∃ r, (hPropose τ alive props).1.inst x = some r ∧ r.status ≠ stNONE) ∧
      (∀ o ∈ (hPropose τ alive props).2, ∀ B, okName B x → OutName B o) ∧
      ∃ e, (hPropose τ alive props).2.filterMap Out.evOf = [e] ∧ Ev.inst e = x := by
  unfold hPropose
  split
  · exact Or.inl rfl
  · right
    unfold startPhase1
    dsimp only
    have hn : ((τ.crtInstance τ.id + 1).toNat : Int) = τ.crtInstance τ.id + 1 :=
      Int.toNat_of_nonneg (by omega)
    refine ⟨⟨τ.id, (τ.crtInstance τ.id + 1).toNat⟩, rfl, hn, ?_, ?_,
      ⟨_, updateConflicts_setInst_self .., by simp [stPREACCEPTED, stNONE]⟩, ?_, ?_⟩
    · simp only [updateConflicts_crt, setInst_crt]; rw [hn]
    · intro y hy; simp [upd_other _ _ _ _ hy]
    · intro o ho B hB
      simp only [List.cons_append, List.nil_append, List.mem_cons] at ho
      rcases ho with rfl | ho
      · exact hB
      · obtain ⟨q, _, rfl⟩ := mem_sendAll.mp ho; exact hB
    · simp [Out.evOf, Ev.inst, filterMap_evOf_sendAll]

/-! ## The system invariant -/

/-- The owner's `crtInstance` of each row. -/
def ownerCrt (S : Sys C) (q : Nat) : Int := (S.rs q).crtInstance q

/-- The number of `p`'s pre-accepts of `x` in an event list (`preAcceptOnce`'s count). -/
def paCount (L : List (Nat × Ev C)) (p : Nat) (x : InstId) : Nat :=
  (L.filter (fun pe => decide (pe.1 = p) && match pe.2 with
    | .preAccepted y .. => decide (y = x) | _ => false)).length

/-- The names invariant (A-id, A-crt, A-named, A-evInst) with `preAcceptOnce`. -/
structure NamesInv (S : Sys C) : Prop where
  id : ∀ i, (S.rs i).id = i
  low : ∀ i q, -1 ≤ (S.rs i).crtInstance q
  st : ∀ i, NamesSt (ownerCrt S) (S.rs i)
  msg : ∀ fr to m, (fr, to, m) ∈ S.sent → okName (ownerCrt S) (Msg.inst m)
  ev : ∀ p e, (p, e) ∈ S.evs → okName (ownerCrt S) (Ev.inst e)
  evPA : ∀ p x b c s d v, (p, Ev.preAccepted x b c s d v) ∈ S.evs →
    ∃ r, (S.rs p).inst x = some r ∧ r.status ≠ stNONE
  once : ∀ p x, paCount S.evs p x ≤ 1

theorem paCount_append (L1 L2 : List (Nat × Ev C)) (p : Nat) (x : InstId) :
    paCount (L1 ++ L2) p x = paCount L1 p x + paCount L2 p x := by
  simp [paCount, List.filter_append]

theorem paCount_other (os : List (Out C)) {i p : Nat} (hp : p ≠ i) (x : InstId) :
    paCount (os.filterMap (fun o => (Out.evOf o).map (i, ·))) p x = 0 := by
  unfold paCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro a ha
  simp only [List.mem_filterMap] at ha
  obtain ⟨o, _, ho⟩ := ha
  cases o <;> simp [Out.evOf] at ho
  subst ho; simp [Ne.symm hp]

theorem paCount_noPA {B : Nat → Int} {os : List (Out C)} (h : ∀ o ∈ os, OutOK B o) (i p : Nat)
    (x : InstId) : paCount (os.filterMap (fun o => (Out.evOf o).map (i, ·))) p x = 0 := by
  unfold paCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro a ha
  simp only [List.mem_filterMap] at ha
  obtain ⟨o, ho, hoa⟩ := ha
  cases o with
  | ev e =>
    have := (h _ ho).2
    simp [Out.evOf] at hoa
    subst hoa
    cases e <;> simp_all [Ev.isPA]
  | send _ _ => simp [Out.evOf] at hoa
  | repropose _ => simp [Out.evOf] at hoa

theorem paCount_zero_of {L : List (Nat × Ev C)} {p : Nat} {x : InstId}
    (h : ∀ b c s d v, (p, Ev.preAccepted x b c s d v) ∉ L) : paCount L p x = 0 := by
  unfold paCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  rintro ⟨p', e⟩ hm
  cases e
  case preAccepted y b c s d v =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
    rintro rfl rfl; exact h b c s d v hm
  all_goals simp

theorem paCount_single {i p : Nat} {x : InstId} {e : Ev C} (h : paCount [(i, e)] p x ≠ 0) :
    i = p ∧ e.inst = x := by
  unfold paCount at h
  cases e
  case preAccepted y b c s d v =>
    by_cases h1 : i = p <;> by_cases h2 : y = x <;> simp_all [Ev.inst]
  all_goals simp at h

theorem hpa_single {S : Sys C} (hI : NamesInv S) {i : Nat} {e : Ev C}
    (hfresh : ∀ b c s d v, (i, Ev.preAccepted e.inst b c s d v) ∉ S.evs) :
    ∀ y, paCount S.evs i y + paCount [(i, e)] i y ≤ 1 := by
  intro y
  by_cases h0 : paCount [(i, e)] i y = 0
  · rw [h0]; have := hI.once i y; omega
  · obtain ⟨-, hy⟩ := paCount_single h0
    subst hy
    rw [paCount_zero_of hfresh]
    have : paCount [(i, e)] i e.inst ≤ 1 := List.length_filter_le ..
    omega

theorem ownerCrt_apply (S : Sys C) (i : Nat) (σ : RState C) (os : List (Out C)) (q : Nat) :
    ownerCrt (S.apply i σ os) q = if q = i then σ.crtInstance q else ownerCrt S q := by
  unfold ownerCrt; rw [Sys.apply_rs, upd_apply]; split <;> rfl

theorem ownerCrt_le {S : Sys C} {i : Nat} {σ : RState C} {os : List (Out C)}
    (hmono : Mono (S.rs i) σ) : ∀ q, ownerCrt S q ≤ ownerCrt (S.apply i σ os) q := by
  intro q; rw [ownerCrt_apply]; split
  · rename_i h; subst h; exact hmono.crt q
  · exact Int.le_refl _

theorem NamesInv.apply {S : Sys C} (hI : NamesInv S) (i : Nat) (σ : RState C) (os : List (Out C))
    (hmono : Mono (S.rs i) σ)
    (hst : NamesSt (ownerCrt (S.apply i σ os)) σ)
    (hstat : ∀ x r, (S.rs i).inst x = some r → r.status ≠ stNONE →
      ∃ r', σ.inst x = some r' ∧ r'.status ≠ stNONE)
    (hos : ∀ o ∈ os, OutName (ownerCrt (S.apply i σ os)) o)
    (hpaSt : ∀ x b c s d v, Out.ev (Ev.preAccepted x b c s d v) ∈ os →
      ∃ r, σ.inst x = some r ∧ r.status ≠ stNONE)
    (hpa : ∀ x, paCount S.evs i x +
      paCount (os.filterMap (fun o => (Out.evOf o).map (i, ·))) i x ≤ 1) :
    NamesInv (S.apply i σ os) := by
  have hle := ownerCrt_le (os := os) hmono
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; simp only [Sys.apply_rs, upd_apply]; split
    · rename_i he; subst he; rw [hmono.id]; exact hI.id j
    · exact hI.id j
  · intro j q; simp only [Sys.apply_rs, upd_apply]; split
    · rename_i he; subst he; exact Int.le_trans (hI.low j q) (hmono.crt q)
    · exact hI.low j q
  · intro j; simp only [Sys.apply_rs, upd_apply]; split
    · exact hst
    · exact (hI.st j).mono hle
  · intro fr to m h
    simp only [Sys.apply_sent, List.mem_append, List.mem_filterMap] at h
    rcases h with h | ⟨o, ho, h⟩
    · exact (hI.msg fr to m h).mono hle
    · cases o <;> simp [Out.sendOf] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact hos _ ho
  · intro p e h
    simp only [Sys.apply_evs, List.mem_append, List.mem_filterMap] at h
    rcases h with h | ⟨o, ho, h⟩
    · exact (hI.ev p e h).mono hle
    · cases o <;> simp [Out.evOf] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hos _ ho
  · intro p x b c s d v h
    simp only [Sys.apply_evs, List.mem_append, List.mem_filterMap] at h
    simp only [Sys.apply_rs, upd_apply]
    rcases h with h | ⟨o, ho, h⟩
    · obtain ⟨r, hr, hs⟩ := hI.evPA p x b c s d v h
      split
      · rename_i he; subst he; exact hstat x r hr hs
      · exact ⟨r, hr, hs⟩
    · cases o <;> simp [Out.evOf] at h
      obtain ⟨rfl, rfl⟩ := h
      split
      · exact hpaSt _ _ _ _ _ _ ho
      · contradiction
  · intro p x
    simp only [Sys.apply_evs, paCount_append]
    by_cases hp : p = i
    · subst hp; exact hpa x
    · rw [paCount_other _ hp]; simpa using hI.once p x

theorem NamesInv.apply_nkp {S : Sys C} (hI : NamesInv S) (i : Nat) {p : RState C × List (Out C)}
    (hmono : Mono (S.rs i) p.1) (hk : NKP (ownerCrt S) (S.rs i) p) :
    NamesInv (S.apply i p.1 p.2) := by
  have hle := ownerCrt_le (os := p.2) hmono
  refine hI.apply i p.1 p.2 hmono (hk.1.1.mono hle) hk.1.2 (fun o ho => (hk.2 o ho).name.mono hle)
    ?_ ?_
  · intro x b c s d v ho
    have := (hk.2 _ ho).2
    simp [Ev.isPA] at this
  · intro x; rw [paCount_noPA hk.2]; have := hI.once i x; omega

theorem NamesInv.of_rs {S S' : Sys C} (hI : NamesInv S)
    (hrs : ∀ j, (S'.rs j).id = (S.rs j).id ∧ (S'.rs j).inst = (S.rs j).inst ∧
      (S'.rs j).crtInstance = (S.rs j).crtInstance)
    (hsent : S'.sent = S.sent) (hevs : S'.evs = S.evs) : NamesInv S' := by
  have hO : ownerCrt S' = ownerCrt S := by funext q; simp only [ownerCrt, (hrs q).2.2]
  refine ⟨fun j => by rw [(hrs j).1]; exact hI.id j, fun j q => by rw [(hrs j).2.2]; exact hI.low j q,
    fun j => ⟨fun x r h => by rw [hO]; rw [(hrs j).2.1] at h; exact (hI.st j).1 x r h,
      fun q => by rw [hO, (hrs j).2.2]; exact (hI.st j).2 q⟩,
    fun fr to m h => by rw [hO]; rw [hsent] at h; exact hI.msg fr to m h,
    fun p e h => by rw [hO]; rw [hevs] at h; exact hI.ev p e h,
    fun p x b c s d v h => by rw [(hrs p).2.1]; rw [hevs] at h; exact hI.evPA p x b c s d v h,
    fun p x => by rw [hevs]; exact hI.once p x⟩

theorem names_preAccept {S : Sys C} (hI : NamesInv S) (i : Nat) (m : PreAccept C)
    (hm : okName (ownerCrt S) m.x) :
    NamesInv (S.apply i (hPreAccept (S.rs i) m).1 (hPreAccept (S.rs i) m).2) := by
  have hmono := (Mono.refl (S.rs i)).hPreAccept m
  have hle := ownerCrt_le (os := (hPreAccept (S.rs i) m).2) hmono
  obtain ⟨hk, hon⟩ := hPreAccept_nk (hI.st i) m hm
  refine hI.apply i _ _ hmono (hk.1.mono hle) hk.2 (fun o ho => (hon o ho).mono hle) ?_ ?_
  · rcases hPreAccept_facts (S.rs i) m with h0 | ⟨_, hpost, e, hev, he⟩
    · intro x b c s d v ho; rw [h0] at ho; cases ho
    · intro x b c s d v ho
      have := ev_of_single hev ho
      subst this
      simp only [Ev.inst] at he; subst he; exact hpost
  · rcases hPreAccept_facts (S.rs i) m with h0 | ⟨hpre, _, e, hev, he⟩
    · intro x; rw [h0]; simpa [paCount] using hI.once i x
    · rw [filterMap_evOf_map, hev]
      apply hpa_single hI
      intro b c s d v hin
      obtain ⟨r, hr, hs⟩ := hI.evPA _ _ _ _ _ _ _ hin
      rw [he] at hr; exact hs (hpre r hr)

theorem names_propose {S : Sys C} (hI : NamesInv S) (i : Nat) (alive : Nat → Bool)
    (props : List (Proposal C)) :
    NamesInv (S.apply i (hPropose (S.rs i) alive props).1 (hPropose (S.rs i) alive props).2) := by
  have hmono := (Mono.refl (S.rs i)).hPropose alive props
  rcases hPropose_facts (S.rs i) alive props (hI.low i _) with h0 |
    ⟨x, hxq, hxi, hcrt, hinst, hnew, hon, e, hev, he⟩
  · simp only [h0]; rw [Sys.apply_self_nil]; exact hI
  · generalize hPropose (S.rs i) alive props = p at *
    have hid := hI.id i
    rw [hid] at hxq hcrt hxi
    have hfresh : (S.rs i).inst x = none := by
      cases hh : (S.rs i).inst x with
      | none => rfl
      | some r =>
        have := (hI.st i).1 x r hh
        simp only [okName, ownerCrt, hxq] at this; omega
    have hle := ownerCrt_le (os := p.2) hmono
    have hxB : okName (ownerCrt (S.apply i p.1 p.2)) x := by
      show (x.i : Int) ≤ ownerCrt (S.apply i p.1 p.2) x.q
      rw [ownerCrt_apply]
      split
      · rw [hcrt, hxq, upd_same]; exact Int.le_refl _
      · contradiction
    refine hI.apply i p.1 p.2 hmono ⟨fun y r hy => ?_, fun q => ?_⟩ ?_
      (fun o ho => hon o ho _ hxB) ?_ ?_
    · by_cases hyx : y = x
      · subst hyx; exact hxB
      · rw [hinst y hyx] at hy; exact ((hI.st i).1 y r hy).mono hle
    · rw [ownerCrt_apply]; split
      · exact Int.le_refl _
      · rename_i hq; rw [hcrt, upd_other _ _ _ _ hq]; exact (hI.st i).2 q
    · intro y r hy hs
      have hyx : y ≠ x := by rintro rfl; rw [hfresh] at hy; cases hy
      exact ⟨r, by rw [hinst y hyx]; exact hy, hs⟩
    · intro y b c s d v ho
      have := ev_of_single hev ho
      subst this
      simp only [Ev.inst] at he; subst he; exact hnew
    · rw [filterMap_evOf_map, hev]
      apply hpa_single hI
      intro b c s d v hin
      obtain ⟨r, hr, -⟩ := hI.evPA _ _ _ _ _ _ _ hin
      rw [he, hfresh] at hr; cases hr

theorem names_msg {S : Sys C} (hI : NamesInv S) (i : Nat) (alive : Nat → Bool) (m : Msg C)
    (hm : okName (ownerCrt S) m.inst) :
    NamesInv (S.apply i (hMsg (S.rs i) alive m).1 (hMsg (S.rs i) alive m).2) := by
  have hmono := (Mono.refl (S.rs i)).hMsg alive m
  cases m
  case preAccept a => exact names_preAccept hI i a hm
  all_goals exact hI.apply_nkp i hmono (hMsg_nk (hI.st i) alive _ hm (fun _ h => by cases h))

theorem namesInv_init (t : Bool) : NamesInv (Sys.init (C := C) t) := by
  refine ⟨fun i => rfl, fun i q => by simp [Sys.init, RState.init],
    fun i => ⟨fun x r h => by simp [Sys.init, RState.init] at h,
      fun q => by simp [Sys.init, RState.init, ownerCrt]⟩,
    fun fr to m h => by simp [Sys.init] at h, fun p e h => by simp [Sys.init] at h,
    fun p x b c s d v h => by simp [Sys.init] at h, fun p x => by simp [Sys.init, paCount]⟩

theorem namesInv_step {S S' : Sys C} (hB : BallotInv S) (hI : NamesInv S) (hs : Step S S') :
    NamesInv S' := by
  cases hs with
  | propose i alive props _ _ _ => exact names_propose hI i alive props
  | deliver fr to alive m rest _ hnet =>
    have hm : okName (ownerCrt S) m.inst :=
      hI.msg fr to m (hB.net fr to m (by rw [hnet]; exact List.mem_cons_self ..))
    have hI' : NamesInv { S with net := upd S.net fr (upd (S.net fr) to rest) } :=
      hI.of_rs (fun _ => ⟨rfl, rfl, rfl⟩) rfl rfl
    exact names_msg hI' to alive m hm
  | lose fr to m rest hnet => exact hI.of_rs (fun _ => ⟨rfl, rfl, rfl⟩) rfl rfl
  | recover i alive x _ _ hx =>
    exact hI.apply_nkp i ((Mono.refl _).hRecover alive x)
      (hRecover_nk (hI.st i) alive x (Int.le_trans hx ((hI.st i).2 x.q)))
  | beLeader i _ =>
    refine hI.of_rs (fun j => ?_) rfl rfl
    by_cases h : j = i
    · subst h; simp
    · simp [upd_other _ _ _ _ h]

/-- Every reachable system satisfies the names invariant. -/
theorem namesInv_reachable : ∀ S : Sys C, Reachable S → NamesInv S :=
  reachable_induction _ namesInv_init
    (fun S _ hR hI hs => namesInv_step (ballotInv_reachable S hR) hI hs)

/-- **`ownRowFresh`** (an `Inv` conjunct) holds of every reachable system. -/
theorem ownRowFresh_reachable (S : Sys C) (h : Reachable S) : ownRowFresh S := by
  intro p i _ hgt
  cases hr : (S.rs p).inst ⟨p, i⟩ with
  | none => rfl
  | some r =>
    exfalso
    have := ((namesInv_reachable S h).st p).1 _ r hr
    simp only [okName, ownerCrt] at this
    omega

/-- **`preAcceptOnce`** (an `Inv` conjunct, Inv. 3) holds of every reachable system. -/
theorem preAcceptOnce_reachable (S : Sys C) (h : Reachable S) : preAcceptOnce S :=
  fun p x => (namesInv_reachable S h).once p x

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

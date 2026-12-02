/-
Promises only rise (notes/epaxos-optimized-quorum-plan.md §11.2, **A-bal**): every message a
replica sent about `x` at ballot `b`, and every event it logged about `x` at `b`, leaves it holding
`x` with `bal ≥ b`, and `vbal ≤ bal`; with the bookkeeping's ballots (`lb.ballot ≤
lb.lastTriedBallot ≤ bal`, equal once the bookkeeping accepted or committed) and every Prepare at a
recovery ballot.

No handler lowers `bal`: a promise (`hPrepare`, `hRecover`) raises it, `hAccept`/`hCommit` write
the message's ballot only when it is at least `bal`, `hPreAccept` writes the initial ballot only at
status NONE, where `bal` is -1 or a recovery ballot (the latter refused, `isInitial`), and a
coordinator's `recoveryAccept`/`recoveryCommit` write its `lastTriedBallot`, which `recoveryLB` (just
before every call) has found at least `bal`, and which is at most `bal` (so equal).

The handlers are proved in the style of `Status.lean` (`BK`, `BKP`; outputs at the final state).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Status

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

/-- The ballot a message carries, with its instance (the sender's promise, A-bal). -/
def Msg.bal : Msg C → Option (InstId × Int)
  | .prepare m => some (m.x, m.ballot)
  | .prepareReply m => some (m.x, m.ballot)
  | .preAccept m => some (m.x, m.ballot)
  | .preAcceptReply m => some (m.x, m.ballot)
  | .accept m => some (m.x, m.ballot)
  | .acceptReply m => some (m.x, m.ballot)
  | .commit m => some (m.x, m.ballot)
  | .validate m => some (m.x, m.ballot)
  | .validateOK m => some (m.x, m.ballot)
  | .waiting _ => none

/-- The ballot an event is at, with its instance. -/
def Ev.bal : Ev C → Option (InstId × Int)
  | .preAccepted x b .. => some (x, b)
  | .accepted x b _ => some (x, b)
  | .validated x b .. => some (x, b)
  | .waitingSent .. => none
  | .committed x b _ => some (x, b)
  | .fastCommit .. => none
  | .recAccept x b _ => some (x, b)
  | .selfReply m => some (m.x, m.ballot)

def Out.balOf : Out C → Option (InstId × Int)
  | .send _ m => m.bal
  | .ev e => e.bal
  | .repropose _ => none

/-- `x` is held with a promise at least `b`. -/
def heldAt (σ : RState C) (x : InstId) (b : Int) : Prop := ∃ r, σ.inst x = some r ∧ b ≤ r.bal

/-- The ballot fields of a record. -/
def RecBal (r : InstRec C) : Prop :=
  r.vbal ≤ r.bal ∧
  (∀ lb, r.lb = some lb → lb.ballot ≤ lb.lastTriedBallot ∧ lb.lastTriedBallot ≤ r.bal ∧
      (stACCEPTED ≤ lb.status → lb.ballot = lb.lastTriedBallot)) ∧
  (r.status = stNONE → r.bal = -1 ∨ (nR : Int) ≤ r.bal)

def BalSt (σ : RState C) : Prop := ∀ x r, σ.inst x = some r → RecBal r

/-- Every instance of `τ` is held in `σ` with a promise at least as high. -/
def BalRaised (τ σ : RState C) : Prop :=
  ∀ x r, τ.inst x = some r → ∃ r', σ.inst x = some r' ∧ r.bal ≤ r'.bal

def BK (τ σ : RState C) : Prop := BalSt σ ∧ BalRaised τ σ

/-- An output's ballot is held in `σ`, and a Prepare is at a recovery ballot. -/
def BalOut (σ : RState C) (o : Out C) : Prop :=
  (∀ y b, o.balOf = some (y, b) → heldAt σ y b) ∧
    ∀ q pm, o = .send q (.prepare pm) → (nR : Int) ≤ pm.ballot

def BKP (τ : RState C) (p : RState C × List (Out C)) : Prop :=
  BK τ p.1 ∧ ∀ o ∈ p.2, BalOut p.1 o

/-- `recoveryLB` found the recovery live: the promise is at most the last tried ballot. -/
def liveAt (σ : RState C) (x : InstId) : Prop :=
  ∀ r lb, σ.inst x = some r → r.lb = some lb → r.bal ≤ lb.lastTriedBallot

theorem heldAt.mono {τ σ : RState C} (h : BalRaised τ σ) {x : InstId} {b : Int} (hh : heldAt τ x b) :
    heldAt σ x b := by
  obtain ⟨r, hr, hb⟩ := hh
  obtain ⟨r', hr', hb'⟩ := h x r hr
  exact ⟨r', hr', Int.le_trans hb hb'⟩

theorem BalOut.mono {τ σ : RState C} (h : BalRaised τ σ) {o : Out C} (ho : BalOut τ o) :
    BalOut σ o := ⟨fun y b hy => (ho.1 y b hy).mono h, ho.2⟩

theorem BalOut.ev_of {σ : RState C} {e : Ev C} {y : InstId} {b : Int} (he : e.bal = some (y, b))
    (hh : heldAt σ y b) : BalOut σ (.ev e) := by
  refine ⟨fun y' b' hy => ?_, fun _ _ h => by cases h⟩
  simp only [Out.balOf, he, Option.some.injEq, Prod.mk.injEq] at hy
  obtain ⟨rfl, rfl⟩ := hy; exact hh

theorem BalOut.ev_none {σ : RState C} {e : Ev C} (he : e.bal = none) : BalOut σ (.ev e) :=
  ⟨fun y b hy => by simp [Out.balOf, he] at hy, fun _ _ h => by cases h⟩

theorem BalOut.send_of {σ : RState C} {q : Nat} {m : Msg C} {y : InstId} {b : Int}
    (hm : m.bal = some (y, b)) (hh : heldAt σ y b) (hp : ∀ pm, m ≠ .prepare pm) :
    BalOut σ (.send q m) := by
  refine ⟨fun y' b' hy => ?_, fun q' pm h => ?_⟩
  · simp only [Out.balOf, hm, Option.some.injEq, Prod.mk.injEq] at hy
    obtain ⟨rfl, rfl⟩ := hy; exact hh
  · cases h; exact absurd rfl (hp pm)

theorem BalOut.send_none {σ : RState C} {q : Nat} {m : Msg C} (hm : m.bal = none) :
    BalOut σ (.send q m) := by
  refine ⟨fun y b hy => by simp [Out.balOf, hm] at hy, fun q' pm h => ?_⟩
  cases h; simp [Msg.bal] at hm

theorem BalOut.rep {σ : RState C} (p : Proposal C) : BalOut σ (.repropose p) :=
  ⟨fun y b hy => by simp [Out.balOf] at hy, fun _ _ h => by cases h⟩

theorem balOut_sendAll {σ : RState C} {to : List Nat} {m : Msg C} {y : InstId} {b : Int}
    (hm : m.bal = some (y, b)) (hh : heldAt σ y b) (hp : ∀ pm, m ≠ .prepare pm) :
    ∀ o ∈ sendAll to m, BalOut σ o := by
  intro o ho
  obtain ⟨q, _, rfl⟩ := mem_sendAll.mp ho
  exact BalOut.send_of hm hh hp

theorem recBal_default : RecBal (newInstanceDefault : InstRec C) :=
  ⟨Int.le_refl _, fun lb h => by simp [newInstanceDefault] at h, fun _ => Or.inl rfl⟩

/-- A record with the ballot fields of `r0`'s. -/
theorem RecBal.of_eq {r0 r : InstRec C} (h : RecBal r0) (hb : r.bal = r0.bal) (hv : r.vbal = r0.vbal)
    (hl : r.lb = r0.lb) (hs : r.status = r0.status) : RecBal r := by
  unfold RecBal; rw [hb, hv, hl, hs]; exact h

/-- A record whose bookkeeping changed but for its ballots and status. -/
theorem RecBal.of_lb {r0 : InstRec C} {lb0 lb : LbRec C} (h : RecBal r0) (hl0 : r0.lb = some lb0)
    (h1 : lb.ballot = lb0.ballot) (h2 : lb.lastTriedBallot = lb0.lastTriedBallot)
    (h3 : lb.status = lb0.status) : RecBal { r0 with lb := some lb } := by
  refine ⟨h.1, fun lb' hl => ?_, h.2.2⟩
  simp only [Option.some.injEq] at hl; subst hl
  rw [h1, h2, h3]; exact h.2.1 lb0 hl0

theorem nextBallot_gt {σ : RState C} {bal lt b : Int} (h : nextBallot σ bal lt = some b) :
    bal < b := by
  unfold nextBallot at h
  have hn : (1 : Int) ≤ nR := by have := nR_ge_f; omega
  have hlt : max (max bal lt) 0 < (max (max bal lt) 0 / nR + 1) * nR :=
    Int.lt_ediv_add_one_mul_self _ (by omega)
  have hn0 : bal < (max (max bal lt) 0 / nR + 1) * nR + σ.id := by omega
  have key : ∀ n : Int, bal < n → (if n > maxBallot then none else some n) = some b → bal < b := by
    intro n hn h
    split at h
    · cases h
    · simp only [Option.some.injEq] at h; omega
  refine key _ ?_ h
  split
  · have hq : (0 : Int) ≤ ((σ.maxRecvBallot - ((max (max bal lt) 0 / nR + 1) * nR + σ.id) + nR - 1)
        / nR) := Int.ediv_nonneg (by omega) (by omega)
    have := Int.mul_nonneg hq (show (0 : Int) ≤ nR by omega)
    omega
  · exact hn0

namespace BK

variable {τ σ υ : RState C}

theorem refl (h : BalSt σ) : BK σ σ := ⟨h, fun _ r hr => ⟨r, hr, Int.le_refl _⟩⟩

theorem trans (h : BK τ σ) (h' : BK σ υ) : BK τ υ := by
  refine ⟨h'.1, fun x r hr => ?_⟩
  obtain ⟨r1, hr1, hb1⟩ := h.2 x r hr
  obtain ⟨r2, hr2, hb2⟩ := h'.2 x r1 hr1
  exact ⟨r2, hr2, Int.le_trans hb1 hb2⟩

theorem of_inst (h : BK τ σ) {σ' : RState C} (hi : σ'.inst = σ.inst) : BK τ σ' := by
  refine ⟨fun x r hr => ?_, fun x r hr => ?_⟩
  · rw [hi] at hr; exact h.1 x r hr
  · obtain ⟨r', hr', hb⟩ := h.2 x r hr; exact ⟨r', by rw [hi]; exact hr', hb⟩

theorem bumpRecv (h : BK τ σ) (b : Int) : BK τ (σ.bumpRecv b) := h.of_inst (by simp)
theorem bumpCrt (h : BK τ σ) (q : Nat) (n : Int) : BK τ (σ.bumpCrt q n) := h.of_inst (by simp)
theorem updateConflicts (h : BK τ σ) (cmds : List C) (x : InstId) (seq : Int) :
    BK τ (model.updateConflicts σ cmds x seq) := h.of_inst rfl
theorem waitingRecoveries (h : BK τ σ) (l : List InstId) :
    BK τ { σ with waitingRecoveries := l } := h.of_inst rfl
theorem crtSet (h : BK τ σ) (f : Nat → Int) : BK τ { σ with crtInstance := f } := h.of_inst rfl

theorem setInst (h : BK τ σ) (x : InstId) (r : InstRec C) (hr : RecBal r)
    (hm : ∀ r0, σ.inst x = some r0 → r0.bal ≤ r.bal) : BK τ (σ.setInst x r) := by
  refine ⟨fun x' r' hx => ?_, fun x' r0 hx => ?_⟩
  · simp only [setInst_inst, upd_apply] at hx
    split at hx
    · cases hx; exact hr
    · exact h.1 x' r' hx
  · obtain ⟨r1, hr1, hb1⟩ := h.2 x' r0 hx
    by_cases he : x' = x
    · subst he; exact ⟨r, by simp, Int.le_trans hb1 (hm r1 hr1)⟩
    · exact ⟨r1, by simp [upd_other _ _ _ _ he, hr1], hb1⟩

theorem setInst_keep (h : BK τ σ) {x : InstId} {r0 : InstRec C} (hx : σ.inst x = some r0)
    (r : InstRec C) (hb : r.bal = r0.bal) (hv : r.vbal = r0.vbal) (hl : r.lb = r0.lb)
    (hs : r.status = r0.status) : BK τ (σ.setInst x r) :=
  h.setInst x r ((h.1 x r0 hx).of_eq hb hv hl hs)
    (fun r1 h1 => by rw [hx] at h1; cases h1; rw [hb]; exact Int.le_refl _)

theorem setInst_lb (h : BK τ σ) {x : InstId} {r0 : InstRec C} {lb0 : LbRec C}
    (hx : σ.inst x = some r0) (hl0 : r0.lb = some lb0) (lb : LbRec C)
    (h1 : lb.ballot = lb0.ballot) (h2 : lb.lastTriedBallot = lb0.lastTriedBallot)
    (h3 : lb.status = lb0.status) : BK τ (σ.setInst x { r0 with lb := some lb }) :=
  h.setInst x _ ((h.1 x r0 hx).of_lb hl0 h1 h2 h3)
    (fun r1 h1' => by rw [hx] at h1'; cases h1'; exact Int.le_refl _)

theorem getOrDefault (h : BK τ σ) (x : InstId) : BK τ (model.getOrDefault σ x).1 := by
  unfold model.getOrDefault
  split
  · exact h
  · rename_i hn
    exact h.setInst _ _ recBal_default (fun r0 h0 => by rw [hn] at h0; cases h0)

/-- A bookkeeping update that keeps the ballots and the status. -/
def LbFix (σ : RState C) (x : InstId) (f : LbRec C → LbRec C) : Prop :=
  ∀ r lb, σ.inst x = some r → r.lb = some lb → (f lb).ballot = lb.ballot ∧
    (f lb).lastTriedBallot = lb.lastTriedBallot ∧ (f lb).status = lb.status

theorem modLb (h : BK τ σ) (x : InstId) (f : LbRec C → LbRec C) (hf : LbFix σ x f) :
    BK τ (model.modLb σ x f) := by
  unfold model.modLb
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      obtain ⟨h1, h2, h3⟩ := hf r lb hr hlb
      exact h.setInst_lb hr hlb _ h1 h2 h3
    · exact h
  · exact h

end BK

theorem LbFix.flags {σ : RState C} {x : InstId} {f : LbRec C → LbRec C}
    (hf : ∀ lb, (f lb).ballot = lb.ballot ∧ (f lb).lastTriedBallot = lb.lastTriedBallot ∧
      (f lb).status = lb.status) : BK.LbFix σ x f := fun _ lb _ _ => hf lb

/-- A constant update from the current bookkeeping. -/
theorem LbFix.const {σ : RState C} {x : InstId} {r : InstRec C} {lb lb' : LbRec C}
    (hr : σ.inst x = some r) (hl : r.lb = some lb) (h1 : lb'.ballot = lb.ballot)
    (h2 : lb'.lastTriedBallot = lb.lastTriedBallot) (h3 : lb'.status = lb.status) :
    BK.LbFix σ x (fun _ => lb') := by
  intro r0 lb0 h0 hl0
  rw [hr] at h0; cases h0; rw [hl] at hl0; cases hl0
  exact ⟨h1, h2, h3⟩

theorem liveAt_modLb {σ : RState C} {x : InstId} {f : LbRec C → LbRec C} (hl : liveAt σ x)
    (hf : BK.LbFix σ x f) : liveAt (modLb σ x f) x := by
  intro r lb hr hlb
  rw [modLb_inst] at hr
  revert hr
  split
  · rename_i r0 hr0
    split
    · rename_i lb0 hlb0
      intro hr
      simp only [upd_same, Option.some.injEq] at hr; subst hr
      simp only [Option.some.injEq] at hlb; subst hlb
      rw [(hf r0 lb0 hr0 hlb0).2.1]; exact hl r0 lb0 hr0 hlb0
    · intro hr; exact hl r lb hr hlb
  · intro hr; exact hl r lb hr hlb

theorem liveAt_of_recoveryLB {σ σ' : RState C} {x : InstId} {b : Int} {lb : LbRec C}
    (h : recoveryLB σ x b = (σ', some lb)) : liveAt σ' x := by
  obtain ⟨rfl, r, hr, hlb, -, -, hle, -⟩ := recoveryLB_some h
  intro r' lb' hr' hlb'
  rw [hr] at hr'; cases hr'; rw [hlb] at hlb'; cases hlb'; exact hle

namespace BKP

variable {τ σ : RState C}

theorem of (h : BK τ σ) {p : RState C × List (Out C)} (hk : BKP σ p) : BKP τ p :=
  ⟨h.trans hk.1, hk.2⟩

theorem seq {σ1 σ2 : RState C} {o1 o2 : List (Out C)} (h1 : BKP τ (σ1, o1))
    (h2 : BKP σ1 (σ2, o2)) : BKP τ (σ2, o1 ++ o2) :=
  ⟨h1.1.trans h2.1, fun o ho => (List.mem_append.mp ho).elim
    (fun h => BalOut.mono h2.1.2 (h1.2 o h)) (h2.2 o)⟩

theorem nil (h : BK τ σ) : BKP τ (σ, []) := ⟨h, fun _ h => by cases h⟩

/-- Outputs each judged at an intermediate state `σ1`, or among those of a later part `p`. -/
theorem chain {σ1 : RState C} (hS : BK τ σ1) {p : RState C × List (Out C)} (hp : BKP σ1 p)
    {os : List (Out C)} (hos : ∀ o ∈ os, BalOut σ1 o ∨ o ∈ p.2) : BKP τ (p.1, os) :=
  ⟨hS.trans hp.1, fun o ho => (hos o ho).elim (fun h => h.mono hp.1.2) (hp.2 o)⟩

end BKP

theorem BalOut.prepare_of {σ : RState C} {q : Nat} {pm : Prepare} (hh : heldAt σ pm.x pm.ballot)
    (hn : (nR : Int) ≤ pm.ballot) : BalOut σ (.send q (.prepare pm)) := by
  refine ⟨fun y b hy => ?_, fun q' pm' h => ?_⟩
  · simp only [Out.balOf, Msg.bal, Option.some.injEq, Prod.mk.injEq] at hy
    obtain ⟨rfl, rfl⟩ := hy; exact hh
  · cases h; exact hn

theorem BKP.pre {τ σ : RState C} {l os : List (Out C)} (he : ∀ o ∈ l, BalOut σ o)
    (h : BKP τ (σ, os)) : BKP τ (σ, l ++ os) :=
  ⟨h.1, fun o ho => (List.mem_append.mp ho).elim (he o) (h.2 o)⟩

/-- A write that keeps `bal` and `vbal` and changes the bookkeeping but for its ballots, with a
status rise allowed when the bookkeeping is already past ACCEPTED. -/
theorem recBal_lbst {r0 r : InstRec C} {lb0 lb : LbRec C} (h : RecBal r0) (hl0 : r0.lb = some lb0)
    (hb : r.bal = r0.bal) (hv : r.vbal = r0.vbal) (hl : r.lb = some lb)
    (h1 : lb.ballot = lb0.ballot) (h2 : lb.lastTriedBallot = lb0.lastTriedBallot)
    (h3 : stACCEPTED ≤ lb.status → stACCEPTED ≤ lb0.status)
    (hs : r.status = stNONE → r0.status = stNONE) : RecBal r := by
  obtain ⟨a, b, c⟩ := h.2.1 lb0 hl0
  refine ⟨by rw [hb, hv]; exact h.1, fun lb' h' => ?_, fun h' => by rw [hb]; exact h.2.2 (hs h')⟩
  rw [hl] at h'; cases h'
  exact ⟨by omega, by omega, fun h'' => by have := c (h3 h''); omega⟩

/-! ## The building blocks -/

theorem committedHere_bk {τ : RState C} (h : BalSt τ) (x : InstId) :
    BKP τ (committedHere τ x) := by
  unfold committedHere
  repeat' split
  all_goals first
    | exact BKP.nil (BK.refl h)
    | skip
  rename_i r hr _ _ lb hlb _ ps _
  refine ⟨(BK.refl h).setInst_lb hr hlb _ rfl rfl rfl, fun o ho => ?_⟩
  simp only [List.mem_map] at ho
  obtain ⟨p, _, rfl⟩ := ho
  exact BalOut.rep p

/-- A decided write at the bookkeeping's ballot. -/
theorem recBal_dec {r : InstRec C} (hv : r.vbal = r.bal)
    (hl : ∀ lb, r.lb = some lb → lb.ballot = r.bal ∧ lb.lastTriedBallot = r.bal)
    (hs : stACCEPTED ≤ r.status) : RecBal r := by
  refine ⟨by omega, fun lb h => ?_, fun h => by rw [h] at hs; simp [stACCEPTED, stNONE] at hs⟩
  obtain ⟨h1, h2⟩ := hl lb h
  exact ⟨by omega, by omega, fun _ => by omega⟩

/-- A write that raises the promise to `b` and keeps the rest of the ballot fields. -/
theorem recBal_raise {r0 r : InstRec C} (h : RecBal r0) (hb : r0.bal ≤ r.bal)
    (hv : r.vbal ≤ r.bal) (hl : r.lb = r0.lb)
    (hs : r.status = stNONE → r.bal = -1 ∨ (nR : Int) ≤ r.bal) : RecBal r := by
  refine ⟨hv, fun lb h' => ?_, hs⟩
  rw [hl] at h'
  obtain ⟨a, b, c⟩ := h.2.1 lb h'
  exact ⟨a, by omega, c⟩

theorem chain1_bk {τ σ1 : RState C} (hS : BK τ σ1) (x : InstId) {os : List (Out C)}
    (hos : ∀ o ∈ os, BalOut σ1 o ∨ o ∈ (committedHere σ1 x).2) :
    BKP τ ((committedHere σ1 x).1, os) :=
  BKP.chain hS (committedHere_bk hS.1 x) hos

theorem recoveryAccept_bk {τ : RState C} (h : BalSt τ) (alive : Nat → Bool) (x : InstId)
    (hl : liveAt τ x) (cmds : List C) (seq : Int) (deps : List Int) (fv : Bool) :
    BKP τ (recoveryAccept τ alive x cmds seq deps fv) := by
  unfold recoveryAccept
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      have hle := hl r lb hr hlb
      refine ⟨(((BK.refl h).setInst x _ (by
          exact recBal_dec rfl (fun lb' hl' => by
            simp only [Option.some.injEq] at hl'; subst hl'; exact ⟨rfl, rfl⟩)
            (by simp [stACCEPTED]))
        (fun r0 h0 => by rw [hr] at h0; cases h0; exact hle)).bumpCrt _ _).updateConflicts _ _ _,
        fun o ho => ?_⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with (ho | ho) | ho
      · subst ho; exact BalOut.ev_of rfl ⟨_, ucb_setInst_self .., Int.le_refl _⟩
      · split at ho
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; subst ho
          exact BalOut.ev_of rfl ⟨_, ucb_setInst_self .., Int.le_refl _⟩
        · cases ho
      · unfold bcastAcceptOf at ho
        exact balOut_sendAll rfl ⟨_, ucb_setInst_self .., Int.le_refl _⟩ (fun _ h => by cases h) o ho
    · exact BKP.nil (BK.refl h)
  · exact BKP.nil (BK.refl h)

theorem recoveryCommit_bk {τ : RState C} (h : BalSt τ) (alive : Nat → Bool) (x : InstId)
    (hl : liveAt τ x) (cmds : List C) (seq : Int) (deps : List Int) :
    BKP τ (recoveryCommit τ alive x cmds seq deps) := by
  unfold recoveryCommit
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      dsimp only
      have hle := hl r lb hr hlb
      refine chain1_bk ((((BK.refl h).setInst x _ (by
          exact recBal_dec rfl (fun lb' hl' => by
            simp only [Option.some.injEq] at hl'; subst hl'; exact ⟨rfl, rfl⟩)
            (by simp [stACCEPTED, stCOMMITTED]))
        (fun r0 h0 => by rw [hr] at h0; cases h0; exact hle)).bumpCrt _ _).updateConflicts _ _ _)
        x (fun o ho => ?_)
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with (ho | ho) | ho
      · subst ho; exact Or.inl (BalOut.ev_of rfl ⟨_, ucb_setInst_self .., Int.le_refl _⟩)
      · exact Or.inr ho
      · unfold bcastCommitOf at ho
        exact Or.inl (balOut_sendAll rfl ⟨_, ucb_setInst_self .., Int.le_refl _⟩
          (fun _ h => by cases h) o ho)
    · exact BKP.nil (BK.refl h)
  · exact BKP.nil (BK.refl h)

theorem endWait_bk {τ : RState C} (h : BalSt τ) (alive : Nat → Bool) (x : InstId)
    (hl : liveAt τ x) {p : RState C × List (Out C)} (he : endWait τ alive x = some p) : BKP τ p := by
  unfold endWait at he
  dsimp only at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (injection he with he; subst he
       first | exact recoveryCommit_bk h alive x hl .. | exact recoveryAccept_bk h alive x hl ..)

theorem recoveryLB_bk {τ : RState C} (h : BalSt τ) (x : InstId) (b : Int) :
    BK τ (recoveryLB τ x b).1 := by
  rcases hh : recoveryLB τ x b with ⟨τ', _ | lb⟩
  · rcases recoveryLB_none hh with rfl | ⟨r, lb, hr, hlb, rfl⟩
    · exact BK.refl h
    · exact (BK.refl h).setInst_lb hr hlb _ rfl rfl rfl
  · rw [(recoveryLB_some hh).1]; exact BK.refl h

theorem recoveryLB_bk_of {τ τ' : RState C} (h : BalSt τ) {x : InstId} {b : Int}
    {o : Option (LbRec C)} (hh : recoveryLB τ x b = (τ', o)) : BK τ τ' := by
  have := recoveryLB_bk h x b; rw [hh] at this; exact this

theorem checkWaitingPass_bk {τ : RState C} (h : BalSt τ) (alive : Nat → Bool) :
    BKP τ ((checkWaitingPass τ alive).1, (checkWaitingPass τ alive).2.1) := by
  unfold checkWaitingPass
  dsimp only
  have key := foldl_inv
    (fun acc : RState C × List (Out C) × List InstId × Bool => BKP τ (acc.1, acc.2.1))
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
    τ.waitingRecoveries (τ, [], [], false) (BKP.nil (BK.refl h)) ?_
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
          have hk := recoveryLB_bk_of hacc.1.1 hr
          exact ⟨hacc.1.trans hk, fun o ho => BalOut.mono hk.2 (hacc.2 o ho)⟩
        · dsimp only
          have hlv := liveAt_of_recoveryLB hr
          have he2 := (recoveryLB_some hr).1
          subst he2
          rcases he : endWait σ2 alive iid with _ | ⟨σ3, o⟩
          · exact hacc
          · dsimp only
            have hk := BKP.seq hacc (endWait_bk hacc.1.1 alive iid hlv he)
            have hm := (BK.refl hk.1.1).modLb iid (fun lb => { lb with waiting := false })
              (LbFix.flags (fun _ => ⟨rfl, rfl, rfl⟩))
            exact ⟨hk.1.trans hm, fun o ho => BalOut.mono hm.2 (hk.2 o ho)⟩

theorem checkWaitingN_bk (alive : Nat → Bool) (k : Nat) {τ : RState C} (h : BalSt τ) :
    BKP τ (checkWaitingN alive k τ) := by
  induction k generalizing τ with
  | zero => exact BKP.nil (BK.refl h)
  | succ k ih =>
    unfold checkWaitingN
    dsimp only
    split
    · exact BKP.seq (checkWaitingPass_bk h alive) (ih (checkWaitingPass_bk h alive).1.1)
    · have := checkWaitingPass_bk h alive
      simpa using this

theorem checkWaiting_bk {τ : RState C} (h : BalSt τ) (alive : Nat → Bool) :
    BKP τ (checkWaiting τ alive) :=
  checkWaitingN_bk alive _ h

/-- `committedHere` then `checkWaiting`, from an intermediate state `σ1`. -/
theorem commit_chain_bk {τ σ1 : RState C} (hS : BK τ σ1) (x : InstId) (alive : Nat → Bool)
    {os : List (Out C)}
    (hos : ∀ o ∈ os, BalOut σ1 o ∨ o ∈ (committedHere σ1 x).2 ∨
      o ∈ (checkWaiting (committedHere σ1 x).1 alive).2) :
    BKP τ ((checkWaiting (committedHere σ1 x).1 alive).1, os) := by
  have hc := committedHere_bk hS.1 x
  have hw := checkWaiting_bk hc.1.1 alive
  have hcw := BKP.seq hc (hw)
  refine BKP.chain hS hcw (fun o ho => ?_)
  rcases hos o ho with h | h | h
  · exact Or.inl h
  · exact Or.inr (List.mem_append_left _ h)
  · exact Or.inr (List.mem_append_right _ h)

theorem validateHere_bk {τ : RState C} (h : BalSt τ) (x : InstId) (b : Int) (cmds : List C)
    (seq : Int) (deps : List Int) (hb : heldAt τ x b) :
    BK τ (validateHere τ x b cmds seq deps).1 ∧
      (∀ o ∈ (validateHere τ x b cmds seq deps).2.2, BalOut (validateHere τ x b cmds seq deps).1 o) ∧
      (validateHere τ x b cmds seq deps).2.1.ballot = b := by
  unfold validateHere
  dsimp only
  have h1 := (BK.refl h).getOrDefault x
  have h2 := Mono.getOrDefault_snd_eq τ x
  refine ⟨((h1.setInst_keep h2 _ (by rfl) (by rfl) (by rfl) (by rfl)).bumpCrt _ _).updateConflicts _ _ _,
    ?_, rfl⟩
  intro o ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  subst ho
  refine BalOut.ev_of rfl ?_
  obtain ⟨r, hr, hle⟩ := hb
  obtain ⟨r1, hr1, hle1⟩ := h1.2 x r hr
  rw [h2] at hr1; cases hr1
  exact ⟨_, ucb_setInst_self .., by dsimp only; omega⟩

theorem waitingK_bk {τ σ : RState C} (h : BK τ σ) (x : InstId) (k : Int) :
    BK τ (match σ.inst x with
      | some r => if k > r.waitingK then σ.setInst x { r with waitingK := k } else σ
      | none => σ) := by
  split
  · rename_i r hr
    split
    · exact h.setInst_keep hr _ rfl rfl rfl rfl
    · exact h
  · exact h

/-! ## The handlers -/

theorem hPrepare_bk {τ : RState C} (h : BalSt τ) (m : Prepare) (hm : (nR : Int) ≤ m.ballot) :
    BKP τ (hPrepare τ m) := by
  unfold hPrepare
  dsimp only
  have h0 := ((BK.refl h).bumpRecv m.ballot).getOrDefault m.x
  have h2 := Mono.getOrDefault_snd_eq (τ.bumpRecv m.ballot) m.x
  split
  · exact BKP.nil h0
  · rename_i hlt
    have hr0 := h0.1 _ _ h2
    refine ⟨h0.setInst m.x _ (by
        exact recBal_raise hr0 (by dsimp only; omega) (by dsimp only; have := hr0.1; omega) rfl
          (fun _ => Or.inr hm))
      (fun r0 h0' => by rw [h2] at h0'; cases h0'; dsimp only; omega), fun o ho => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    subst ho
    exact BalOut.send_of rfl ⟨_, setInst_inst_self .., Int.le_refl _⟩ (fun _ h => by cases h)

theorem hValidate_bk {τ : RState C} (h : BalSt τ) (m : Accept C) : BKP τ (hValidate τ m) := by
  unfold hValidate
  dsimp only
  have h0 := ((BK.refl h).bumpRecv m.ballot).getOrDefault m.x
  have h2 := Mono.getOrDefault_snd_eq (τ.bumpRecv m.ballot) m.x
  split
  · exact BKP.nil h0
  · rename_i heq
    have hb : heldAt (getOrDefault (τ.bumpRecv m.ballot) m.x).1 m.x m.ballot :=
      ⟨_, h2, by omega⟩
    have hv := validateHere_bk h0.1 m.x m.ballot m.command m.seq m.deps hb
    refine ⟨h0.trans hv.1, fun o ho => ?_⟩
    rcases List.mem_append.mp ho with ho | ho
    · exact hv.2.1 o ho
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho
      refine BalOut.send_of (y := m.x) (b := m.ballot) ?_ (hb.mono hv.1.2) (fun _ h => by cases h)
      simp only [Msg.bal, validateHere_ok_x, hv.2.2]

theorem hWaiting_bk {τ : RState C} (h : BalSt τ) (alive : Nat → Bool) (m : Waiting) :
    BKP τ (hWaiting τ alive m) := by
  unfold hWaiting
  dsimp only
  split
  · exact BKP.nil (BK.refl h)
  · have h1 := (BK.refl h).getOrDefault m.x
    have h2 := Mono.getOrDefault_snd_eq τ m.x
    have h3 : BK τ (if m.k > (getOrDefault τ m.x).2.waitingK then
        (getOrDefault τ m.x).1.setInst m.x { (getOrDefault τ m.x).2 with waitingK := m.k }
        else (getOrDefault τ m.x).1) := by
      split
      · exact h1.setInst_keep h2 _ rfl rfl rfl rfl
      · exact h1
    exact BKP.of h3 (checkWaiting_bk h3.1 alive)

theorem hCommit_bk {τ : RState C} (h : BalSt τ) (alive : Nat → Bool) (m : Accept C) :
    BKP τ (hCommit τ alive m) := by
  unfold hCommit
  dsimp only
  have h0 := (((BK.refl h).bumpCrt m.x.q m.x.i).bumpRecv m.ballot).getOrDefault m.x
  have h2 := Mono.getOrDefault_snd_eq ((τ.bumpCrt m.x.q m.x.i).bumpRecv m.ballot) m.x
  split
  · exact BKP.nil h0
  · split
    · exact BKP.nil h0
    · rename_i hge
      have hr0 := h0.1 _ _ h2
      refine commit_chain_bk ((h0.setInst m.x _ (by
          exact recBal_raise hr0 (by dsimp only; omega) (by dsimp only; omega) rfl
            (fun hs => by simp [stCOMMITTED, stNONE] at hs))
        (fun r0 h0' => by rw [h2] at h0'; cases h0'; dsimp only; omega)).updateConflicts _ _ _)
        m.x alive (fun o ho => ?_)
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with (ho | ho) | ho
      · subst ho
        exact Or.inl (BalOut.ev_of rfl ⟨_, updateConflicts_setInst_self .., Int.le_refl _⟩)
      · exact Or.inr (Or.inl ho)
      · exact Or.inr (Or.inr ho)

theorem hAccept_bk {τ : RState C} (h : BalSt τ) (m : Accept C) : BKP τ (hAccept τ m) := by
  unfold hAccept
  dsimp only
  have h0 := (((BK.refl h).bumpRecv m.ballot).bumpCrt m.x.q m.x.i).getOrDefault m.x
  have h2 := Mono.getOrDefault_snd_eq ((τ.bumpRecv m.ballot).bumpCrt m.x.q m.x.i) m.x
  split
  · exact BKP.nil h0
  · rename_i hge
    split
    · refine ⟨h0, fun o ho => ?_⟩
      simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho
      exact BalOut.send_of rfl ⟨_, h2, Int.le_refl _⟩ (fun _ h => by cases h)
    · have hr0 := h0.1 _ _ h2
      refine ⟨(h0.setInst m.x _ (by
          exact recBal_raise hr0 (by dsimp only; omega) (by dsimp only; omega) rfl
            (fun hs => by simp [stACCEPTED, stNONE] at hs))
        (fun r0 h0' => by rw [h2] at h0'; cases h0'; dsimp only; omega)).updateConflicts _ _ _,
        fun o ho => ?_⟩
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at ho
      rcases ho with rfl | rfl
      · exact BalOut.ev_of rfl ⟨_, updateConflicts_setInst_self .., Int.le_refl _⟩
      · exact BalOut.send_of rfl ⟨_, updateConflicts_setInst_self .., Int.le_refl _⟩
          (fun _ h => by cases h)

theorem hAcceptReply_bk {τ : RState C} (h : BalSt τ) (alive : Nat → Bool) (m : AcceptReply) :
    BKP τ (hAcceptReply τ alive m) := by
  unfold hAcceptReply
  split
  · exact BKP.nil (BK.refl h)
  · rename_i r hr
    split
    · exact BKP.nil (BK.refl h)
    · rename_i lb hlb
      have h0 := (BK.refl h).bumpRecv m.ballot
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have hr0 := h m.x r hr
      dsimp only
      split
      · exact BKP.nil h0
      rename_i hc1
      split
      · exact BKP.nil h0
      split
      · exact BKP.nil h0
      split
      · simp only [not_or, ne_eq, Decidable.not_not] at hc1
        obtain ⟨a, b, c⟩ := hr0.2.1 lb hlb
        refine commit_chain_bk (h0.setInst m.x _ (by
            exact recBal_lbst hr0 hlb rfl rfl rfl rfl rfl (fun _ => by rw [hc1.1]; exact Nat.le_refl _)
              (fun hs => by simp [stCOMMITTED, stNONE] at hs))
          (fun r0 h0' => by rw [hr'] at h0'; cases h0'; exact Int.le_refl _)) m.x alive
          (fun o ho => ?_)
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with ((ho | ho) | ho) | ho
        · subst ho
          exact Or.inl (BalOut.ev_of rfl ⟨_, setInst_inst_self .., by dsimp only; exact hr0.1⟩)
        · exact Or.inr (Or.inl ho)
        · unfold bcastCommitOf at ho
          exact Or.inl (balOut_sendAll rfl ⟨_, setInst_inst_self .., by dsimp only; omega⟩
            (fun _ h => by cases h) o ho)
        · exact Or.inr (Or.inr ho)
      · exact ⟨h0.setInst_lb hr' hlb _ rfl rfl rfl, fun _ h => by cases h⟩

theorem hPreAcceptReply_bk {τ : RState C} (h : BalSt τ) (alive : Nat → Bool)
    (m : PreAcceptReply) : BKP τ (hPreAcceptReply τ alive m) := by
  unfold hPreAcceptReply
  split
  · exact BKP.nil (BK.refl h)
  · rename_i r hr
    split
    · exact BKP.nil (BK.refl h)
    · rename_i lb hlb
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have h0 := (BK.refl h).bumpRecv m.ballot
      have hr0 := h m.x r hr
      dsimp only
      split
      · exact BKP.nil h0
      split
      · exact BKP.nil h0
      split
      · exact BKP.nil h0
      rename_i hc3
      simp only [not_or, ne_eq, Decidable.not_not] at hc3
      have hbal := hc3.1
      split
      · exact BKP.nil h0
      split
      · exact BKP.nil h0
      split
      · refine commit_chain_bk (h0.setInst m.x _ (by
            exact recBal_dec (by dsimp only; omega) (fun lb' hl' => by
              simp only [Option.some.injEq] at hl'; subst hl'; dsimp only; exact ⟨by omega, by omega⟩)
              (by simp [stACCEPTED, stCOMMITTED]))
          (fun r0 h0' => by rw [hr'] at h0'; cases h0'; exact Int.le_refl _)) m.x alive
          (fun o ho => ?_)
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with (((ho | ho) | ho) | ho) | ho
        · subst ho
          exact Or.inl (BalOut.ev_of rfl ⟨_, setInst_inst_self .., by dsimp only; omega⟩)
        · subst ho; exact Or.inl (BalOut.ev_none rfl)
        · exact Or.inr (Or.inl ho)
        · exact Or.inr (Or.inr ho)
        · unfold bcastCommitOf at ho
          exact Or.inl (balOut_sendAll rfl ⟨_, setInst_inst_self .., by dsimp only; omega⟩
            (fun _ h => by cases h) o ho)
      split
      · refine ⟨h0.setInst m.x _ (by
            exact recBal_dec (by dsimp only; omega) (fun lb' hl' => by
              simp only [Option.some.injEq] at hl'; subst hl'; dsimp only; exact ⟨by omega, by omega⟩)
              (by simp [stACCEPTED]))
          (fun r0 h0' => by rw [hr'] at h0'; cases h0'; exact Int.le_refl _), fun o ho => ?_⟩
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with ho | ho
        · subst ho
          exact BalOut.ev_of rfl ⟨_, setInst_inst_self .., by dsimp only; omega⟩
        · unfold bcastAcceptOf at ho
          exact balOut_sendAll rfl ⟨_, setInst_inst_self .., by dsimp only; omega⟩
            (fun _ h => by cases h) o ho
      · exact ⟨h0.setInst_lb hr' hlb _ rfl rfl rfl, fun _ h => by cases h⟩

theorem hValidateOK_bk {τ : RState C} (h : BalSt τ) (alive : Nat → Bool) (m : ValidateOK) :
    BKP τ (hValidateOK τ alive m) := by
  unfold hValidateOK
  dsimp only
  have h0 := (BK.refl h).bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact BKP.nil (h0.trans (recoveryLB_bk_of h0.1 hr))
  · have hlv := liveAt_of_recoveryLB hr
    obtain ⟨he, r, hrr, hlb, -, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hf1 : BK.LbFix (τ.bumpRecv m.ballot) m.x (fun _ => { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv }) :=
      LbFix.const hrr hlb rfl rfl rfl
    have hm := h0.modLb m.x _ hf1
    have hlv1 := liveAt_modLb hlv hf1
    split
    · exact BKP.nil h0
    split
    · exact BKP.nil h0
    split
    · exact BKP.nil hm
    have hf2 : ∀ σ : RState C, BK.LbFix σ m.x (fun lb => { lb with validating := false }) :=
      fun _ => LbFix.flags (fun _ => ⟨rfl, rfl, rfl⟩)
    have hm2 := hm.modLb m.x _ (hf2 _)
    have hlv2 := liveAt_modLb hlv1 (hf2 _)
    split
    · exact BKP.of hm2 (recoveryAccept_bk hm2.1 alive m.x hlv2 _ _ _ _)
    split
    · exact BKP.of hm2 (recoveryAccept_bk hm2.1 alive m.x hlv2 _ _ _ _)
    have hm3 := hm2.modLb m.x (fun lb => { lb with waiting := true })
      (LbFix.flags (fun _ => ⟨rfl, rfl, rfl⟩))
    rw [List.append_assoc]
    refine BKP.pre ?_ (BKP.pre ?_
      (BKP.of ((waitingK_bk hm3 m.x _).waitingRecoveries _) (checkWaiting_bk ?_ alive)))
    rotate_left 2
    · exact ((waitingK_bk hm3 m.x _).waitingRecoveries _).1
    · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; subst ho
      exact BalOut.ev_none rfl
    · intro o ho; simp only [List.mem_map] at ho; obtain ⟨q, _, rfl⟩ := ho
      exact BalOut.send_none rfl

theorem bind_lb_some {σ : RState C} {x : InstId} {lb : LbRec C} (h : (σ.inst x).bind (·.lb) = some lb) :
    ∃ r, σ.inst x = some r ∧ r.lb = some lb := by
  cases hx : σ.inst x with
  | none => rw [hx] at h; cases h
  | some r => rw [hx] at h; exact ⟨r, rfl, h⟩

theorem rfq_val_core {τ σa : RState C} (hS : BK τ σa) (alive : Nat → Bool) (x : InstId) (b : Int)
    (cmd : List C) (seq : Int) (deps : List Int) (hb : heldAt σa x b) (sends : List (Out C))
    (hs : ∀ o ∈ sends, ∃ q a, o = .send q (.validate a) ∧ a.x = x ∧ a.ballot = b) :
    BKP τ ((hValidateOK (validateHere σa x b cmd seq deps).1 alive
        (validateHere σa x b cmd seq deps).2.1).1,
      (validateHere σa x b cmd seq deps).2.2 ++ sends ++
        (hValidateOK (validateHere σa x b cmd seq deps).1 alive
          (validateHere σa x b cmd seq deps).2.1).2) := by
  have hv := validateHere_bk hS.1 x b cmd seq deps hb
  have hw := hValidateOK_bk hv.1.1 alive (validateHere σa x b cmd seq deps).2.1
  refine BKP.chain (hS.trans hv.1) hw (fun o ho => ?_)
  simp only [List.mem_append] at ho
  rcases ho with (ho | ho) | ho
  · exact Or.inl (hv.2.1 o ho)
  · obtain ⟨q, a, rfl, hx, hb'⟩ := hs o ho
    exact Or.inl (BalOut.send_of (y := x) (b := b) (by simp only [Msg.bal, hx, hb'])
      (hb.mono hv.1.2) (fun _ h => by cases h))
  · exact Or.inr ho

theorem recoverFromQuorum_bk {τ : RState C} (h : BalSt τ) (alive : Nat → Bool) (x : InstId)
    (hl : liveAt τ x) : BKP τ (recoverFromQuorum τ alive x) := by
  unfold recoverFromQuorum
  split
  · exact BKP.nil (BK.refl h)
  · rename_i lb hlb
    obtain ⟨r, hr, hrl⟩ := bind_lb_some hlb
    dsimp only
    split
    · exact recoveryCommit_bk h alive x hl ..
    split
    · exact recoveryAccept_bk h alive x hl ..
    split
    · exact recoveryAccept_bk h alive x hl ..
    split
    · exact recoveryAccept_bk h alive x hl ..
    split
    · exact recoveryAccept_bk h alive x hl ..
    refine rfq_val_core ((BK.refl h).modLb x _ ?hf) alive x _ _ _ _ ?hb _ ?hs
    case hf => exact LbFix.const hr hrl (by rfl) (by rfl) (by rfl)
    case hb =>
      exact heldAt.mono ((BK.refl h).modLb x _ (LbFix.const hr hrl (by rfl) (by rfl) (by rfl))).2
        ⟨r, hr, ((h x r hr).2.1 lb hrl).2.1⟩
    case hs =>
      intro o ho; simp only [List.mem_map] at ho; obtain ⟨e, _, rfl⟩ := ho
      exact ⟨_, _, rfl, rfl, rfl⟩

theorem hPrepareReply_bk {τ : RState C} (h : BalSt τ) (alive : Nat → Bool)
    (m : PrepareReply C) : BKP τ (hPrepareReply τ alive m) := by
  unfold hPrepareReply
  dsimp only
  have h0 := (BK.refl h).bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact BKP.nil (h0.trans (recoveryLB_bk_of h0.1 hr))
  · have hlv := liveAt_of_recoveryLB hr
    obtain ⟨he, r, hrr, hlb, -, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hf1 : BK.LbFix (τ.bumpRecv m.ballot) m.x
        (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] }) :=
      LbFix.const hrr hlb rfl rfl rfl
    have hm := h0.modLb m.x _ hf1
    have hlv1 := liveAt_modLb hlv hf1
    split
    · exact BKP.nil h0
    split
    · exact BKP.nil h0
    split
    · exact BKP.of hm (checkWaiting_bk hm.1 alive)
    split
    · exact BKP.nil hm
    have hf2 : ∀ σ : RState C, BK.LbFix σ m.x
        (fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length }) :=
      fun _ => LbFix.flags (fun _ => ⟨rfl, rfl, rfl⟩)
    have hm2 := hm.modLb m.x _ (hf2 _)
    have hlv2 := liveAt_modLb hlv1 (hf2 _)
    have hq := BKP.of hm2 (recoverFromQuorum_bk hm2.1 alive m.x hlv2)
    exact BKP.seq hq (checkWaiting_bk hq.1.1 alive)

theorem hRecover_bk {τ : RState C} (h : BalSt τ) (alive : Nat → Bool) (x : InstId) :
    BKP τ (hRecover τ alive x) := by
  unfold hRecover
  have key : ∀ (τ0 : RState C) (r0 : InstRec C) (stop : Bool), BK τ τ0 → τ0.inst x = some r0 →
      BKP τ (if stop = true then (τ0, ([] : List (Out C))) else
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
    · exact BKP.nil h0
    · split
      · exact BKP.nil h0
      · rename_i b hb
        have hgt := nextBallot_gt hb
        have hrange := nextBallot_range hb
        have hn : (1 : Int) ≤ nR := by have := nR_ge_f; omega
        have hrb := h0.1 x r0 hr0
        refine ⟨h0.setInst x _ (by
            refine ⟨by dsimp only; have := hrb.1; omega, fun lb hl => ?_, fun _ => Or.inr (by dsimp only; omega)⟩
            simp only [Option.some.injEq] at hl; subst hl
            refine ⟨by simp only [lbDefault]; omega, by dsimp only; omega, fun hs => ?_⟩
            simp [lbDefault, stACCEPTED, stNONE] at hs)
          (fun r1 h1 => by rw [hr0] at h1; cases h1; dsimp only; omega), fun o ho => ?_⟩
        simp only [List.cons_append, List.nil_append, List.mem_cons] at ho
        rcases ho with rfl | ho
        · exact BalOut.ev_of rfl ⟨_, setInst_inst_self .., Int.le_refl _⟩
        · unfold bcastPrepare at ho
          obtain ⟨q, _, rfl⟩ := mem_sendAll.mp ho
          exact BalOut.prepare_of ⟨_, setInst_inst_self .., Int.le_refl _⟩ hrange.1
  rcases hh : τ.inst x with _ | r0
  · exact key _ _ _ ((BK.refl h).setInst _ _ recBal_default (fun r0 h0 => by rw [hh] at h0; cases h0))
      (by simp)
  · exact key _ _ _ (BK.refl h) hh

theorem hPreAccept_bk {τ : RState C} (h : BalSt τ) (m : PreAccept C) : BKP τ (hPreAccept τ m) := by
  unfold hPreAccept
  dsimp only
  have h0 := (((BK.refl h).bumpRecv m.ballot).bumpCrt m.x.q m.x.i).getOrDefault m.x
  have h2 := Mono.getOrDefault_snd_eq ((τ.bumpRecv m.ballot).bumpCrt m.x.q m.x.i) m.x
  split
  · exact BKP.nil h0
  · rename_i hc
    simp only [not_or, Bool.not_eq_false, ne_eq, Classical.not_not] at hc
    have hb : m.ballot = (m.x.q : Int) := by
      have := hc.1; simpa [isInitialBallot] using this
    have hini : (getOrDefault ((τ.bumpRecv m.ballot).bumpCrt m.x.q m.x.i) m.x).2.bal < nR := by
      have := hc.2.1; simpa [isInitial] using this
    have hr0 := h0.1 _ _ h2
    have hm1 : (getOrDefault ((τ.bumpRecv m.ballot).bumpCrt m.x.q m.x.i) m.x).2.bal = -1 := by
      rcases hr0.2.2 hc.2.2 with h' | h'
      · exact h'
      · omega
    refine ⟨(h0.setInst m.x _ (by
        exact recBal_raise hr0 (by dsimp only; omega) (by dsimp only; omega) rfl
          (fun hs => absurd hs (by dsimp only; unfold stPREACCEPTED_EQ stPREACCEPTED stNONE; split <;> simp)))
      (fun r0 h0' => by rw [h2] at h0'; cases h0'; dsimp only; omega)).updateConflicts _ _ _,
      fun o ho => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact BalOut.ev_of rfl ⟨_, updateConflicts_setInst_self .., Int.le_refl _⟩
    · exact BalOut.send_of rfl ⟨_, updateConflicts_setInst_self .., Int.le_refl _⟩
        (fun _ h => by cases h)

theorem hPropose_bk {τ : RState C} (h : BalSt τ) (alive : Nat → Bool) (props : List (Proposal C))
    (hlow : -1 ≤ τ.crtInstance τ.id)
    (hfr : ∀ i : Nat, (i : Int) > τ.crtInstance τ.id → τ.inst ⟨τ.id, i⟩ = none) :
    BKP τ (hPropose τ alive props) := by
  unfold hPropose
  split
  · exact BKP.nil (BK.refl h)
  · unfold startPhase1
    dsimp only
    have h1 : τ.inst ⟨τ.id, (τ.crtInstance τ.id + 1).toNat⟩ = none :=
      hfr _ (by rw [Int.toNat_of_nonneg (by omega)]; omega)
    refine ⟨BK.updateConflicts (BK.setInst ((BK.refl h).crtSet _) _ _ (by
        refine ⟨by dsimp only; omega, fun lb hl => ?_, fun hs => ?_⟩
        · simp only [Option.some.injEq] at hl; subst hl
          refine ⟨by simp only [lbDefault]; omega, by dsimp only; omega, fun hs => ?_⟩
          simp [stACCEPTED, stPREACCEPTED] at hs
        · simp [stPREACCEPTED, stNONE] at hs)
      (fun r0 h0 => by simp [h1] at h0)) _ _ _, fun o ho => ?_⟩
    simp only [List.cons_append, List.nil_append, List.mem_cons] at ho
    rcases ho with rfl | ho
    · exact BalOut.ev_of rfl ⟨_, updateConflicts_setInst_self .., Int.le_refl _⟩
    · exact balOut_sendAll rfl ⟨_, updateConflicts_setInst_self .., Int.le_refl _⟩
        (fun _ h => by cases h) o ho

theorem hMsg_bk {τ : RState C} (h : BalSt τ) (alive : Nat → Bool) (m : Msg C)
    (hp : ∀ pm, m = .prepare pm → (nR : Int) ≤ pm.ballot) : BKP τ (hMsg τ alive m) := by
  cases m with
  | prepare m => exact hPrepare_bk h m (hp m rfl)
  | prepareReply m => exact hPrepareReply_bk h alive m
  | preAccept m => exact hPreAccept_bk h m
  | preAcceptReply m => exact hPreAcceptReply_bk h alive m
  | accept m => exact hAccept_bk h m
  | acceptReply m => exact hAcceptReply_bk h alive m
  | commit m => exact hCommit_bk h alive m
  | validate m => exact hValidate_bk h m
  | validateOK m => exact hValidateOK_bk h alive m
  | waiting m => exact hWaiting_bk h alive m

/-! ## The system invariant -/

/-- **A-bal**: the ballot fields of every record, and every message sent and every event logged at a
ballot leave its sender holding the instance with a promise at least that ballot; Prepares are at
recovery ballots. -/
structure BalInv (S : Sys C) : Prop where
  st : ∀ p, BalSt (S.rs p)
  msg : ∀ fr to m y b, (fr, to, m) ∈ S.sent → Msg.bal m = some (y, b) → heldAt (S.rs fr) y b
  ev : ∀ p e y b, (p, e) ∈ S.evs → Ev.bal e = some (y, b) → heldAt (S.rs p) y b
  prep : ∀ fr to pm, (fr, to, Msg.prepare pm) ∈ S.sent → (nR : Int) ≤ pm.ballot

theorem BalInv.apply {S : Sys C} (hI : BalInv S) (i : Nat) {p : RState C × List (Out C)}
    (hk : BKP (S.rs i) p) : BalInv (S.apply i p.1 p.2) := by
  refine ⟨fun j => ?_, fun fr to m y b h hy => ?_, fun j e y b h hy => ?_, fun fr to pm h => ?_⟩
  · simp only [Sys.apply_rs, upd_apply]; split
    · exact hk.1.1
    · exact hI.st j
  · simp only [Sys.apply_sent, List.mem_append, List.mem_filterMap] at h
    simp only [Sys.apply_rs, upd_apply]
    rcases h with h | ⟨o, ho, h⟩
    · split
      · rename_i he; subst he; exact (hI.msg _ to m y b h hy).mono hk.1.2
      · exact hI.msg fr to m y b h hy
    · cases o <;> simp [Out.sendOf] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [ite_true]
      exact (hk.2 _ ho).1 y b hy
  · simp only [Sys.apply_evs, List.mem_append, List.mem_filterMap] at h
    simp only [Sys.apply_rs, upd_apply]
    rcases h with h | ⟨o, ho, h⟩
    · split
      · rename_i he; subst he; exact (hI.ev _ e y b h hy).mono hk.1.2
      · exact hI.ev j e y b h hy
    · cases o <;> simp [Out.evOf] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [ite_true]
      exact (hk.2 _ ho).1 y b hy
  · simp only [Sys.apply_sent, List.mem_append, List.mem_filterMap] at h
    rcases h with h | ⟨o, ho, h⟩
    · exact hI.prep fr to pm h
    · cases o <;> simp [Out.sendOf] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact (hk.2 _ ho).2 _ _ rfl

theorem BalInv.of_rs {S S' : Sys C} (hI : BalInv S) (hrs : ∀ j, (S'.rs j).inst = (S.rs j).inst)
    (hsent : S'.sent = S.sent) (hevs : S'.evs = S.evs) : BalInv S' := by
  have hh : ∀ j y b, heldAt (S.rs j) y b → heldAt (S'.rs j) y b := fun j y b ⟨r, hr, hb⟩ =>
    ⟨r, by rw [hrs j]; exact hr, hb⟩
  refine ⟨fun j x r h => by rw [hrs j] at h; exact hI.st j x r h, fun fr to m y b h hy => ?_,
    fun p e y b h hy => ?_, fun fr to pm h => ?_⟩
  · rw [hsent] at h; exact hh _ _ _ (hI.msg fr to m y b h hy)
  · rw [hevs] at h; exact hh _ _ _ (hI.ev p e y b h hy)
  · rw [hsent] at h; exact hI.prep fr to pm h

theorem balInv_step {S S' : Sys C} (hN : NamesInv S) (hB : BallotInv S) (hI : BalInv S)
    (hs : Step S S') : BalInv S' := by
  cases hs with
  | propose i alive props hi _ _ =>
    refine hI.apply i (hPropose_bk (hI.st i) alive props (hN.low i _) (fun n hn => ?_))
    rw [hN.id i] at hn ⊢
    cases hh : (S.rs i).inst ⟨i, n⟩ with
    | none => rfl
    | some r =>
      have := (hN.st i).1 _ r hh
      simp only [okName, ownerCrt] at this; omega
  | deliver fr to alive m rest _ hnet =>
    have hmem : (fr, to, m) ∈ S.sent := hB.net fr to m (by rw [hnet]; exact List.mem_cons_self ..)
    have hI' : BalInv { S with net := upd S.net fr (upd (S.net fr) to rest) } :=
      hI.of_rs (fun _ => rfl) rfl rfl
    exact hI'.apply to (hMsg_bk (hI.st to) alive m (fun pm hpm => by
      subst hpm; exact hI.prep fr to pm hmem))
  | lose fr to m rest hnet => exact hI.of_rs (fun _ => rfl) rfl rfl
  | recover i alive x _ _ _ => exact hI.apply i (hRecover_bk (hI.st i) alive x)
  | beLeader i _ =>
    refine hI.of_rs (fun j => ?_) rfl rfl
    by_cases h : j = i
    · subst h; simp
    · simp [upd_other _ _ _ _ h]

theorem balInv_init (t : Bool) : BalInv (Sys.init (C := C) t) :=
  ⟨fun p x r h => by simp [Sys.init, RState.init] at h, fun fr to m y b h => by simp [Sys.init] at h,
   fun p e y b h => by simp [Sys.init] at h, fun fr to pm h => by simp [Sys.init] at h⟩

/-- Every reachable system satisfies A-bal. -/
theorem balInv_reachable : ∀ S : Sys C, Reachable S → BalInv S :=
  reachable_induction _ balInv_init (fun S _ hR hI hs =>
    balInv_step (namesInv_reachable S hR) (ballotInv_reachable S hR) hI hs)

/-- **A-bal** (plan §11.2): a message sent, or an event logged, by `p` about `x` at ballot `b`
leaves `p` holding `x` with a promise `bal ≥ b`; and every record has `vbal ≤ bal`. -/
theorem promises_rise (S : Sys C) (hR : Reachable S) :
    (∀ p to m x b, (p, to, m) ∈ S.sent → Msg.bal m = some (x, b) →
      ∃ r, (S.rs p).inst x = some r ∧ b ≤ r.bal) ∧
    (∀ p e x b, (p, e) ∈ S.evs → Ev.bal e = some (x, b) →
      ∃ r, (S.rs p).inst x = some r ∧ b ≤ r.bal) ∧
    (∀ p x r, (S.rs p).inst x = some r → r.vbal ≤ r.bal) :=
  ⟨(balInv_reachable S hR).msg, (balInv_reachable S hR).ev,
   fun p x r hr => ((balInv_reachable S hR).st p x r hr).1⟩

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

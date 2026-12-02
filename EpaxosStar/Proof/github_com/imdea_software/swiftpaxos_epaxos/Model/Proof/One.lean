/-
**A-one** (notes/epaxos-optimized-quorum-plan.md §11.2, §11.5 item 3): one value per Accept ballot,
`acceptIssued S x b v ∧ acceptIssued S x b v' → v = v'`.

Every Accept sent is logged as its sender's acceptance (`msg`); every acceptance is its replica's own
(at a ballot it owns) or copies an Accept sent (`src`); and a replica's own acceptances are unique
per `(x, b)` (`st`): each leaves the replica's bookkeeping of `x` at `lastTriedBallot ≥ b`, and at
`= b` with status ≥ ACCEPTED (`Held`), while a new own acceptance is made from a bookkeeping below
ACCEPTED at its `lastTriedBallot` (the slow path's PREACCEPTED, or a recovery's flagged bookkeeping,
whose status is NONE by `Fl`).

Per block, `OKBu U σ (σ', os)`: for every list `E` of earlier own acceptances (the history's and the
step's earlier blocks') that `σ` satisfies (`OSt E σ`), `σ'` satisfies `E ++ accs os` (under the
block's precondition `U`); this accumulator carries the first acceptance at `(x, b)` to the later
blocks of the same step. Everything is in the namespace `One`.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Self

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

namespace One

/-! ## The state predicate -/

/-- A bookkeeping with a recovery flag set. -/
def lbFlag (lb : LbRec C) : Prop :=
  lb.preparing = true ∨ lb.validating = true ∨ lb.waiting = true

/-- **`fl`**: a flagged bookkeeping has status NONE. -/
def Fl (σ : RState C) : Prop :=
  ∀ x r lb, σ.inst x = some r → r.lb = some lb → lbFlag lb → lb.status = stNONE

/-- **`own`**: `x` is held with a bookkeeping at `lastTriedBallot ≥ b`, decided if `= b`. -/
def Held (σ : RState C) (x : InstId) (b : Int) : Prop :=
  ∃ r lb, σ.inst x = some r ∧ r.lb = some lb ∧ b ≤ lb.lastTriedBallot ∧
    (lb.lastTriedBallot = b → stACCEPTED ≤ lb.status)

/-- One value per `(x, b)`. -/
def Uniq (E : List (InstId × Int × Val C)) : Prop :=
  ∀ x b v v', (x, b, v) ∈ E → (x, b, v') ∈ E → v = v'

/-- The replica state `σ` and the list `E` of its own acceptances. -/
def OSt (E : List (InstId × Int × Val C)) (σ : RState C) : Prop :=
  Fl σ ∧ Uniq E ∧ ∀ x b v, (x, b, v) ∈ E → Held σ x b

/-- The bookkeeping of `x` is below ACCEPTED. -/
def Undec (σ : RState C) (x : InstId) : Prop :=
  ∀ r lb, σ.inst x = some r → r.lb = some lb → lb.status < stACCEPTED

/-- The bookkeeping of `x` is at status NONE. -/
def NoneAt (σ : RState C) (x : InstId) : Prop :=
  ∀ r lb, σ.inst x = some r → r.lb = some lb → lb.status = stNONE

theorem NoneAt.undec {σ : RState C} {x : InstId} (h : NoneAt σ x) : Undec σ x :=
  fun r lb hr hl => by rw [h r lb hr hl]; decide

/-- A bookkeeping update that keeps the ballot, keeps a status ≥ ACCEPTED so, and sets a flag
only at NONE. -/
def OFix (σ : RState C) (x : InstId) (f : LbRec C → LbRec C) : Prop :=
  ∀ r lb, σ.inst x = some r → r.lb = some lb → (f lb).lastTriedBallot = lb.lastTriedBallot ∧
    (stACCEPTED ≤ lb.status → stACCEPTED ≤ (f lb).status) ∧
    (lbFlag (f lb) → (f lb).status = stNONE)

/-- `intro`, then close a goal about the flags of a bookkeeping record update. -/
macro "one_flag_tac" : tactic => `(tactic| (
  intro hfl
  simp only [lbFlag, Bool.false_eq_true, false_or, or_false, or_self] at hfl ⊢ <;>
  first
    | exact hfl
    | (rcases hfl with h | h | h <;> simp [h])
    | (rcases hfl with h | h <;> simp [h])
    | simp [hfl]))

namespace OSt

variable {E : List (InstId × Int × Val C)} {σ σ' : RState C}

theorem sub (h : OSt E σ) {E' : List (InstId × Int × Val C)} (hs : ∀ e ∈ E', e ∈ E) :
    OSt E' σ :=
  ⟨h.1, fun x b v v' h1 h2 => h.2.1 x b v v' (hs _ h1) (hs _ h2),
   fun x b v he => h.2.2 x b v (hs _ he)⟩

theorem of_inst (h : OSt E σ) (hi : σ'.inst = σ.inst) : OSt E σ' := by
  refine ⟨fun x r lb hr hl hf => ?_, h.2.1, fun x b v he => ?_⟩
  · rw [hi] at hr; exact h.1 x r lb hr hl hf
  · obtain ⟨r, lb, hr, hl, h1, h2⟩ := h.2.2 x b v he
    exact ⟨r, lb, by rw [hi]; exact hr, hl, h1, h2⟩

theorem bumpRecv (h : OSt E σ) (b : Int) : OSt E (σ.bumpRecv b) := h.of_inst (by simp)
theorem bumpCrt (h : OSt E σ) (q : Nat) (n : Int) : OSt E (σ.bumpCrt q n) := h.of_inst (by simp)
theorem updateConflicts (h : OSt E σ) (cmds : List C) (x : InstId) (seq : Int) :
    OSt E (model.updateConflicts σ cmds x seq) := h.of_inst rfl
theorem waitingRecoveries (h : OSt E σ) (l : List InstId) :
    OSt E { σ with waitingRecoveries := l } := h.of_inst rfl
theorem crtSet (h : OSt E σ) (f : Nat → Int) : OSt E { σ with crtInstance := f } := h.of_inst rfl

/-- Writing `x`'s record: its bookkeeping (if any) flagged only at NONE, every `Held` kept. -/
theorem setInst (h : OSt E σ) (x : InstId) (r : InstRec C)
    (hf : ∀ lb, r.lb = some lb → lbFlag lb → lb.status = stNONE)
    (hH : ∀ b, Held σ x b → ∃ lb, r.lb = some lb ∧ b ≤ lb.lastTriedBallot ∧
      (lb.lastTriedBallot = b → stACCEPTED ≤ lb.status)) : OSt E (σ.setInst x r) := by
  refine ⟨fun y r' lb hr hl hfl => ?_, h.2.1, fun y b v he => ?_⟩
  · simp only [setInst_inst, upd_apply] at hr
    split at hr
    · cases hr; exact hf lb hl hfl
    · exact h.1 y r' lb hr hl hfl
  · by_cases hy : y = x
    · subst hy
      obtain ⟨lb, hl, h1, h2⟩ := hH b (h.2.2 y b v he)
      exact ⟨r, lb, by simp, hl, h1, h2⟩
    · obtain ⟨r', lb, hr, hl, h1, h2⟩ := h.2.2 y b v he
      exact ⟨r', lb, by simp [upd_other _ _ _ _ hy, hr], hl, h1, h2⟩

theorem setInst_keep (h : OSt E σ) {x : InstId} {r0 : InstRec C} (hx : σ.inst x = some r0)
    (r : InstRec C) (hl : r.lb = r0.lb) : OSt E (σ.setInst x r) :=
  h.setInst x r (fun lb h' hf => h.1 x r0 lb hx (by rw [← hl]; exact h') hf)
    (fun b ⟨r1, lb, e1, e2, e3, e4⟩ => by
      rw [hx] at e1; cases e1; exact ⟨lb, by rw [hl]; exact e2, e3, e4⟩)

theorem setInst_lb (h : OSt E σ) {x : InstId} {r0 : InstRec C} {lb0 : LbRec C}
    (hx : σ.inst x = some r0) (hl0 : r0.lb = some lb0) (r : InstRec C) (lb : LbRec C)
    (hl : r.lb = some lb) (h1 : lb.lastTriedBallot = lb0.lastTriedBallot)
    (h2 : stACCEPTED ≤ lb0.status → stACCEPTED ≤ lb.status)
    (h3 : lbFlag lb → lb.status = stNONE) : OSt E (σ.setInst x r) :=
  h.setInst x r (fun lb' h' hf => by rw [hl] at h'; cases h'; exact h3 hf)
    (fun b ⟨r1, lb1, e1, e2, e3, e4⟩ => by
      rw [hx] at e1; cases e1; rw [hl0] at e2; cases e2
      exact ⟨lb, hl, by rw [h1]; exact e3, fun he => h2 (e4 (by rw [← h1]; exact he))⟩)

theorem setInst_new (h : OSt E σ) {x : InstId} (hx : σ.inst x = none) (r : InstRec C)
    (hf : ∀ lb, r.lb = some lb → lbFlag lb → lb.status = stNONE) : OSt E (σ.setInst x r) :=
  h.setInst x r hf (fun b ⟨r1, _, e1, _⟩ => by rw [hx] at e1; cases e1)

theorem getOrDefault (h : OSt E σ) (x : InstId) : OSt E (model.getOrDefault σ x).1 := by
  unfold model.getOrDefault
  split
  · exact h
  · rename_i hn
    exact h.setInst_new hn _ (fun lb h' => by simp [newInstanceDefault] at h')

theorem modLb (h : OSt E σ) (x : InstId) (f : LbRec C → LbRec C) (hf : OFix σ x f) :
    OSt E (model.modLb σ x f) := by
  unfold model.modLb
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      obtain ⟨h1, h2, h3⟩ := hf r lb hr hlb
      exact h.setInst_lb hr hlb _ _ rfl h1 h2 h3
    · exact h
  · exact h

/-- Add an own acceptance at `(x, b)`, held in `σ`, with no earlier one there. -/
theorem add (h : OSt E σ) {x : InstId} {b : Int} {v : Val C} (hn : ∀ w, (x, b, w) ∈ E → False)
    (hH : Held σ x b) : OSt (E ++ [(x, b, v)]) σ := by
  refine ⟨h.1, fun y c w w' e1 e2 => ?_, fun y c w he => ?_⟩
  · rw [List.mem_append, List.mem_singleton] at e1 e2
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
    · exact h.2.1 y c w w' e1 e2
    · simp only [Prod.mk.injEq] at e2; obtain ⟨rfl, rfl, rfl⟩ := e2; exact (hn w e1).elim
    · simp only [Prod.mk.injEq] at e1; obtain ⟨rfl, rfl, rfl⟩ := e1; exact (hn w' e2).elim
    · simp only [Prod.mk.injEq] at e1 e2; rw [e1.2.2, e2.2.2]
  · rw [List.mem_append, List.mem_singleton] at he
    rcases he with he | he
    · exact h.2.2 y c w he
    · simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl⟩ := he; exact hH

/-- **The acceptance**: a new own acceptance at the `lastTriedBallot` of a bookkeeping below
ACCEPTED, which it leaves at status ≥ ACCEPTED, unflagged. -/
theorem accept (h : OSt E σ) {x : InstId} {r0 : InstRec C} {lb0 : LbRec C}
    (hx : σ.inst x = some r0) (hl0 : r0.lb = some lb0) (hu : lb0.status < stACCEPTED)
    (r : InstRec C) (lb : LbRec C) (hl : r.lb = some lb)
    (h1 : lb.lastTriedBallot = lb0.lastTriedBallot) (h2 : stACCEPTED ≤ lb.status)
    (h3 : ¬ lbFlag lb) (b : Int) (hb : b = lb0.lastTriedBallot) (v : Val C) :
    OSt (E ++ [(x, b, v)]) (σ.setInst x r) := by
  have h' := h.setInst_lb hx hl0 r lb hl h1 (fun _ => h2) (fun hf => absurd hf h3)
  refine h'.add (fun w hw => ?_) ⟨r, lb, by simp, hl, by rw [h1]; omega, fun _ => h2⟩
  obtain ⟨r1, lb1, f1, f2, -, f4⟩ := h.2.2 _ _ _ hw
  rw [hx] at f1; cases f1; rw [hl0] at f2; cases f2
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hu (f4 hb.symm))

end OSt

theorem OFix.keep {σ : RState C} {x : InstId} {f : LbRec C → LbRec C} (hF : Fl σ)
    (hf : ∀ lb, (f lb).lastTriedBallot = lb.lastTriedBallot ∧ (f lb).status = lb.status ∧
      (lbFlag (f lb) → lbFlag lb)) : OFix σ x f := by
  intro r lb hr hl
  obtain ⟨h1, h2, h3⟩ := hf lb
  exact ⟨h1, fun h => by rw [h2]; exact h, fun h => by rw [h2]; exact hF x r lb hr hl (h3 h)⟩

theorem OFix.const {σ : RState C} {x : InstId} {r : InstRec C} {lb lb' : LbRec C} (hF : Fl σ)
    (hr : σ.inst x = some r) (hl : r.lb = some lb) (h1 : lb'.lastTriedBallot = lb.lastTriedBallot)
    (h2 : lb'.status = lb.status) (h3 : lbFlag lb' → lbFlag lb) : OFix σ x (fun _ => lb') := by
  intro r0 lb0 h0 hl0
  rw [hr] at h0; cases h0; rw [hl] at hl0; cases hl0
  exact ⟨h1, fun h => by rw [h2]; exact h, fun h => by rw [h2]; exact hF x _ _ hr hl (h3 h)⟩

theorem OFix.none {σ : RState C} {x : InstId} {f : LbRec C → LbRec C} (hN : NoneAt σ x)
    (hf : ∀ r lb, σ.inst x = some r → r.lb = some lb →
      (f lb).lastTriedBallot = lb.lastTriedBallot ∧ (f lb).status = lb.status) :
    OFix σ x f := by
  intro r lb hr hl
  obtain ⟨h1, h2⟩ := hf r lb hr hl
  have := hN r lb hr hl
  exact ⟨h1, fun h => by rw [h2]; exact h, fun _ => by rw [h2]; exact this⟩

theorem NoneAt.modLb {σ : RState C} {x : InstId} {f : LbRec C → LbRec C} (hN : NoneAt σ x)
    (hf : ∀ r lb, σ.inst x = some r → r.lb = some lb → (f lb).status = lb.status) :
    NoneAt (model.modLb σ x f) x := by
  intro r lb hr hl
  unfold model.modLb at hr
  split at hr
  · rename_i r0 hr0
    split at hr
    · rename_i lb0 hlb0
      simp only [setInst_inst, upd_same, Option.some.injEq] at hr; subst hr
      simp only [Option.some.injEq] at hl; subst hl
      rw [hf r0 lb0 hr0 hlb0]; exact hN r0 lb0 hr0 hlb0
    · exact hN r lb hr hl
  · exact hN r lb hr hl

/-- From `τ`, every `OSt` carries to `σ`, where `x`'s bookkeeping is at NONE. -/
def ON (τ σ : RState C) (x : InstId) : Prop := ∀ E, OSt E τ → OSt E σ ∧ NoneAt σ x

theorem ON.modLb {τ σ : RState C} {x : InstId} (h : ON τ σ x) {f : LbRec C → LbRec C}
    (hf : ∀ r lb, σ.inst x = some r → r.lb = some lb →
      (f lb).lastTriedBallot = lb.lastTriedBallot ∧ (f lb).status = lb.status) :
    ON τ (model.modLb σ x f) x := fun E he =>
  ⟨(h E he).1.modLb x f (OFix.none (h E he).2 hf),
   (h E he).2.modLb (fun r lb hr hl => (hf r lb hr hl).2)⟩

theorem acc_le_comm : stACCEPTED ≤ stCOMMITTED := by decide

/-! ## Outputs -/

/-- The acceptance an output logs. -/
def accOf : Out C → Option (InstId × Int × Val C)
  | .ev (.accepted x b v) => some (x, b, v)
  | _ => none

/-- The acceptances a list of outputs logs. -/
def accs (os : List (Out C)) : List (InstId × Int × Val C) := os.filterMap accOf

theorem accs_append (o1 o2 : List (Out C)) : accs (o1 ++ o2) = accs o1 ++ accs o2 := by
  simp [accs, List.filterMap_append]

theorem accs_acc1 (x : InstId) (b : Int) (v : Val C) :
    accs [Out.ev (.accepted x b v)] = [(x, b, v)] := rfl

theorem mem_accs {os : List (Out C)} {x : InstId} {b : Int} {v : Val C} :
    (x, b, v) ∈ accs os ↔ Out.ev (.accepted x b v) ∈ os := by
  unfold accs; rw [List.mem_filterMap]
  constructor
  · rintro ⟨o, ho, h⟩
    rcases o with _ | _ | e
    · simp [accOf] at h
    · simp [accOf] at h
    · cases e <;> simp [accOf] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; exact ho
  · intro h; exact ⟨_, h, rfl⟩

/-- An output that neither accepts nor sends an Accept. -/
structure Plain (o : Out C) : Prop where
  acc : accOf o = none
  send : ∀ q a, o ≠ .send q (.accept a)

/-- Every Accept sent is logged as an acceptance in the same outputs. -/
def AccLogged (os : List (Out C)) : Prop :=
  ∀ q a, Out.send q (.accept a) ∈ os →
    Out.ev (.accepted a.x a.ballot ⟨a.command, a.seq, a.deps⟩) ∈ os

theorem accs_plain {os : List (Out C)} (h : ∀ o ∈ os, Plain o) : accs os = [] := by
  unfold accs; rw [List.filterMap_eq_nil_iff]; intro o ho; exact (h o ho).acc

theorem accLogged_plain {os : List (Out C)} (h : ∀ o ∈ os, Plain o) : AccLogged os :=
  fun q a ho => absurd rfl ((h _ ho).send q a)

theorem AccLogged.append {o1 o2 : List (Out C)} (h1 : AccLogged o1) (h2 : AccLogged o2) :
    AccLogged (o1 ++ o2) := by
  intro q a ho
  rcases List.mem_append.mp ho with ho | ho
  · exact List.mem_append_left _ (h1 q a ho)
  · exact List.mem_append_right _ (h2 q a ho)

theorem plain_sendAll {to : List Nat} {m : Msg C} (hm : ∀ a, m ≠ .accept a) :
    ∀ o ∈ sendAll to m, Plain o := by
  intro o ho
  obtain ⟨q, _, rfl⟩ := mem_sendAll.mp ho
  exact ⟨rfl, fun _ a h => by cases h; exact hm a rfl⟩

theorem plain_bcastCommitOf (σ : RState C) (alive : Nat → Bool) (x : InstId) (lb : LbRec C) :
    ∀ o ∈ bcastCommitOf σ alive x lb, Plain o := by
  unfold bcastCommitOf; exact plain_sendAll (fun _ h => by cases h)

theorem accs_bcastAcceptOf (σ : RState C) (alive : Nat → Bool) (x : InstId) (lb : LbRec C) :
    accs (bcastAcceptOf σ alive x lb) = [] := by
  unfold accs bcastAcceptOf sendAll
  rw [List.filterMap_eq_nil_iff]
  intro o ho
  simp only [List.mem_map] at ho
  obtain ⟨q, _, rfl⟩ := ho
  rfl

/-- `recoveryAccept`'s outputs accept once. -/
theorem accs_racc (x : InstId) (b : Int) (v : Val C) (fv : Bool) (e : Out C) (he : accOf e = none)
    (σ : RState C) (alive : Nat → Bool) (y : InstId) (lb : LbRec C) :
    accs ([Out.ev (.accepted x b v)] ++ (if fv = true then [e] else []) ++
      bcastAcceptOf σ alive y lb) = [(x, b, v)] := by
  rw [accs_append, accs_append, accs_bcastAcceptOf, accs_acc1]
  cases fv <;> simp [accs, he]

/-- An acceptance logged before its broadcast. -/
theorem accLogged_bcast {l : List (Out C)} {σ : RState C} {alive : Nat → Bool} {x : InstId}
    {lb : LbRec C}
    (he : Out.ev (.accepted x lb.lastTriedBallot ⟨lb.cmds.getD [], lb.seq, lb.deps⟩) ∈ l)
    (hl : ∀ o ∈ l, ∀ q a, o ≠ .send q (.accept a)) :
    AccLogged (l ++ bcastAcceptOf σ alive x lb) := by
  intro q a ho
  rcases List.mem_append.mp ho with ho | ho
  · exact absurd rfl (hl _ ho q a)
  · unfold bcastAcceptOf at ho
    obtain ⟨q', _, h⟩ := mem_sendAll.mp ho
    cases h
    exact List.mem_append_left _ he

/-- Outputs: each is plain (split over `++` and `::`). -/
macro "one_plain_tac" : tactic => `(tactic| (
  simp only [List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, and_true]
  repeat' apply And.intro
  all_goals first
    | exact ⟨rfl, fun _ _ h => by cases h⟩
    | exact plain_sendAll (fun _ h => by cases h)
    | (intro _ h; cases h)
    | skip))

/-! ## Blocks -/

/-- A block from `σ` to `p` under the precondition `U`: every `OSt E σ` extends by the block's
acceptances, and its Accepts are logged. -/
def OKBu (U : Prop) (σ : RState C) (p : RState C × List (Out C)) : Prop :=
  (∀ E, OSt E σ → U → OSt (E ++ accs p.2) p.1) ∧ AccLogged p.2

/-- A block with no precondition. -/
abbrev OKB (σ : RState C) (p : RState C × List (Out C)) : Prop := OKBu True σ p

namespace OKBu

variable {U U' : Prop} {τ σ σ' σ1 σ2 : RState C} {os o1 o2 l : List (Out C)}

theorem plain (hs : ∀ E, OSt E σ → U → OSt E σ') (ho : ∀ o ∈ os, Plain o) :
    OKBu U σ (σ', os) := by
  refine ⟨fun E h hu => ?_, accLogged_plain ho⟩
  show OSt (E ++ accs os) σ'
  rw [accs_plain ho, List.append_nil]; exact hs E h hu

theorem nil (hs : ∀ E, OSt E σ → U → OSt E σ') : OKBu U σ (σ', []) :=
  plain hs (fun _ h => by cases h)

theorem of (hs : ∀ E, OSt E τ → U → OSt E σ ∧ U') {p : RState C × List (Out C)}
    (h : OKBu U' σ p) : OKBu U τ p :=
  ⟨fun E he hu => h.1 E (hs E he hu).1 (hs E he hu).2, h.2⟩

theorem ofT (hs : ∀ E, OSt E τ → U → OSt E σ) {p : RState C × List (Out C)} (h : OKB σ p) :
    OKBu U τ p :=
  of (fun E he hu => ⟨hs E he hu, trivial⟩) h

theorem mono (hU : U → U') {p : RState C × List (Out C)} (h : OKBu U' σ p) : OKBu U σ p :=
  ⟨fun E he hu => h.1 E he (hU hu), h.2⟩

theorem seq (h1 : OKBu U τ (σ1, o1)) (h2 : OKB σ1 (σ2, o2)) : OKBu U τ (σ2, o1 ++ o2) := by
  refine ⟨fun E h hu => ?_, h1.2.append h2.2⟩
  show OSt (E ++ accs (o1 ++ o2)) σ2
  rw [accs_append, ← List.append_assoc]; exact h2.1 _ (h1.1 E h hu) trivial

theorem pre (hl : ∀ o ∈ l, Plain o) (h : OKBu U τ (σ, os)) : OKBu U τ (σ, l ++ os) := by
  refine ⟨fun E he hu => ?_, (accLogged_plain hl).append h.2⟩
  show OSt (E ++ accs (l ++ os)) σ
  rw [accs_append, accs_plain hl, List.nil_append]; exact h.1 E he hu

/-- The same outputs, rearranged, with plain ones added. -/
theorem chain {p : RState C × List (Out C)} (h : OKBu U τ p) (hos : ∀ o ∈ os, Plain o ∨ o ∈ p.2)
    (hos' : ∀ o ∈ p.2, o ∈ os) : OKBu U τ (p.1, os) := by
  refine ⟨fun E he hu => (h.1 E he hu).sub (fun e hm => ?_), fun q a ho => ?_⟩
  · obtain ⟨x, b, v⟩ := e
    rcases List.mem_append.mp hm with hm | hm
    · exact List.mem_append_left _ hm
    · rw [mem_accs] at hm
      rcases hos _ hm with hp | hp
      · exact absurd hp.acc (by simp [accOf])
      · exact List.mem_append_right _ (mem_accs.mpr hp)
  · rcases hos _ ho with hp | hp
    · exact absurd rfl (hp.send q a)
    · exact hos' _ (h.2 q a hp)

end OKBu

/-! ## The building blocks -/

theorem committedHere_st {E : List (InstId × Int × Val C)} {σ : RState C} (h : OSt E σ)
    (x : InstId) : OSt E (committedHere σ x).1 := by
  unfold committedHere
  repeat' split
  all_goals first
    | exact h
    | skip
  rename_i r hr _ _ lb hlb _ ps _
  exact h.setInst_lb hr hlb _ _ (by rfl) (by rfl) (fun h => by exact h)
    (fun hf => by exact h.1 x r lb hr hlb hf)

theorem committedHere_plain (σ : RState C) (x : InstId) :
    ∀ o ∈ (committedHere σ x).2, Plain o := by
  unfold committedHere
  repeat' split
  all_goals intro o ho
  all_goals first
    | (cases ho; done)
    | skip
  simp only [List.mem_map] at ho
  obtain ⟨p, _, rfl⟩ := ho
  exact ⟨rfl, fun _ _ h => by cases h⟩

theorem recoveryAccept_okbu (σ : RState C) (alive : Nat → Bool) (x : InstId) (cmds : List C)
    (seq : Int) (deps : List Int) (fv : Bool) :
    OKBu (Undec σ x) σ (recoveryAccept σ alive x cmds seq deps fv) := by
  unfold recoveryAccept
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      refine ⟨fun E h hu => ?_, ?_⟩
      · dsimp only
        rw [accs_racc]
        · exact ((h.accept hr hlb (hu r lb hr hlb) _ _ (by rfl) (by rfl) (by exact Nat.le_refl _)
            (by one_flag_tac) _ (by rfl) _).bumpCrt _ _).updateConflicts _ _ _
        · rfl
      · dsimp only
        refine accLogged_bcast ?_ ?_
        · exact List.mem_append_left _ (List.mem_singleton.mpr rfl)
        · intro o ho q a hq
          subst hq
          rcases List.mem_append.mp ho with ho | ho
          · simp at ho
          · split at ho <;> simp at ho
    · exact OKBu.nil (fun _ h _ => h)
  · exact OKBu.nil (fun _ h _ => h)

theorem recoveryCommit_okb (σ : RState C) (alive : Nat → Bool) (x : InstId) (cmds : List C)
    (seq : Int) (deps : List Int) : OKB σ (recoveryCommit σ alive x cmds seq deps) := by
  unfold recoveryCommit
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      dsimp only
      refine OKBu.plain (fun E h _ => committedHere_st (((h.setInst_lb hr hlb _ _ (by rfl) (by rfl)
        (fun _ => by exact acc_le_comm) (by one_flag_tac)).bumpCrt _ _).updateConflicts _ _ _) x) ?_
      intro o ho
      rw [List.mem_append, List.mem_append] at ho
      rcases ho with (ho | ho) | ho
      · rw [List.mem_singleton] at ho; subst ho; exact ⟨rfl, fun _ _ h => by cases h⟩
      · exact committedHere_plain _ x o ho
      · exact plain_bcastCommitOf _ _ _ _ o ho
    · exact OKBu.nil (fun _ h _ => h)
  · exact OKBu.nil (fun _ h _ => h)

theorem endWait_okbu (σ : RState C) (alive : Nat → Bool) (x : InstId)
    {p : RState C × List (Out C)} (he : endWait σ alive x = some p) : OKBu (Undec σ x) σ p := by
  unfold endWait at he
  dsimp only at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (injection he with he; subst he
       first
         | exact OKBu.ofT (fun _ h _ => h) (recoveryCommit_okb σ alive x ..)
         | exact recoveryAccept_okbu σ alive x ..)

theorem recoveryLB_st {E : List (InstId × Int × Val C)} {σ : RState C} (h : OSt E σ) (x : InstId)
    (b : Int) : OSt E (recoveryLB σ x b).1 := by
  rcases hh : recoveryLB σ x b with ⟨σ', _ | lb⟩
  · rcases recoveryLB_none hh with rfl | ⟨r, lb, hr, hlb, rfl⟩
    · exact h
    · exact h.setInst_lb hr hlb _ _ (by rfl) (by rfl) (fun h => by exact h) (by one_flag_tac)
  · rw [(recoveryLB_some hh).1]; exact h

theorem recoveryLB_st_of {E : List (InstId × Int × Val C)} {σ σ' : RState C} (h : OSt E σ)
    {x : InstId} {b : Int} {o : Option (LbRec C)} (hh : recoveryLB σ x b = (σ', o)) : OSt E σ' := by
  have := recoveryLB_st h x b; rw [hh] at this; exact this

theorem checkWaitingPass_okb (τ : RState C) (alive : Nat → Bool) :
    OKB τ ((checkWaitingPass τ alive).1, (checkWaitingPass τ alive).2.1) := by
  unfold checkWaitingPass
  dsimp only
  have key := foldl_inv
    (fun acc : RState C × List (Out C) × List InstId × Bool => OKB τ (acc.1, acc.2.1))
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
    τ.waitingRecoveries (τ, [], [], false) (OKBu.nil (fun _ h _ => h)) ?_
  · exact ⟨fun E h u => (key.1 E h u).waitingRecoveries _, key.2⟩
  · intro acc iid _ hacc
    rcases acc with ⟨σ1, outs, still, pr⟩
    dsimp only at hacc ⊢
    split
    · exact hacc
    · rename_i lb hlbb
      split
      · exact hacc
      · rename_i hw
        have hw' : lb.waiting = true := by revert hw; cases lb.waiting <;> simp
        rcases hr : recoveryLB σ1 iid _ with ⟨σ2, _ | lb2⟩
        · dsimp only
          exact ⟨fun E h u => recoveryLB_st_of (hacc.1 E h u) hr, hacc.2⟩
        · dsimp only
          have he2 := (recoveryLB_some hr).1
          subst he2
          rcases he : endWait σ2 alive iid with _ | ⟨σ3, o⟩
          · exact hacc
          · dsimp only
            have hk := endWait_okbu σ2 alive iid he
            refine ⟨fun E h u => ?_, hacc.2.append hk.2⟩
            have h1 : OSt (E ++ accs outs) σ2 := hacc.1 E h u
            obtain ⟨r0, hr0, hl0⟩ := bind_lb_some hlbb
            have hu : Undec σ2 iid := fun r' lb' e1 e2 => by
              rw [hr0] at e1; cases e1; rw [hl0] at e2; cases e2
              rw [h1.1 _ _ _ hr0 hl0 (Or.inr (Or.inr hw'))]; decide
            have h2 : OSt (E ++ accs outs ++ accs o) σ3 := hk.1 _ h1 hu
            dsimp only
            rw [accs_append, ← List.append_assoc]
            exact h2.modLb iid _ (OFix.keep h2.1 (fun lb => ⟨rfl, rfl, by one_flag_tac⟩))

theorem checkWaitingN_okb (alive : Nat → Bool) (k : Nat) (τ : RState C) :
    OKB τ (checkWaitingN alive k τ) := by
  induction k generalizing τ with
  | zero => exact OKBu.nil (fun _ h _ => h)
  | succ k ih =>
    unfold checkWaitingN
    dsimp only
    split
    · exact OKBu.seq (checkWaitingPass_okb τ alive) (ih _)
    · have := checkWaitingPass_okb τ alive
      first | exact this | simpa using this

theorem checkWaiting_okb (τ : RState C) (alive : Nat → Bool) : OKB τ (checkWaiting τ alive) :=
  checkWaitingN_okb alive _ τ

/-- A commit, `committedHere`, then `checkWaiting`, with the outputs in any order. -/
theorem commit_chain {U : Prop} {τ σ1 : RState C} (hS : ∀ E, OSt E τ → U → OSt E σ1)
    (x : InstId) (alive : Nat → Bool) {os : List (Out C)}
    (hos : ∀ o ∈ os, Plain o ∨ o ∈ (checkWaiting (committedHere σ1 x).1 alive).2)
    (hos' : ∀ o ∈ (checkWaiting (committedHere σ1 x).1 alive).2, o ∈ os) :
    OKBu U τ ((checkWaiting (committedHere σ1 x).1 alive).1, os) :=
  (OKBu.ofT (U := U) (fun E he hu => committedHere_st (hS E he hu) x)
    (checkWaiting_okb (committedHere σ1 x).1 alive)).chain hos hos'

theorem validateHere_st {E : List (InstId × Int × Val C)} {σ : RState C} (h : OSt E σ)
    (x : InstId) (b : Int) (cmds : List C) (seq : Int) (deps : List Int) :
    OSt E (validateHere σ x b cmds seq deps).1 := by
  unfold validateHere
  dsimp only
  exact (((h.getOrDefault x).setInst_keep (Mono.getOrDefault_snd_eq σ x) _ (by rfl)).bumpCrt _
    _).updateConflicts _ _ _

theorem validateHere_plain (σ : RState C) (x : InstId) (b : Int) (cmds : List C) (seq : Int)
    (deps : List Int) : ∀ o ∈ (validateHere σ x b cmds seq deps).2.2, Plain o := by
  unfold validateHere
  dsimp only
  intro o ho
  rw [List.mem_singleton] at ho; subst ho; exact ⟨rfl, fun _ _ h => by cases h⟩

theorem waitingK_st {E : List (InstId × Int × Val C)} {σ : RState C} (h : OSt E σ) (x : InstId)
    (k : Int) :
    OSt E (match σ.inst x with
      | some r => if k > r.waitingK then σ.setInst x { r with waitingK := k } else σ
      | none => σ) := by
  split
  · rename_i r hr
    split
    · exact h.setInst_keep hr _ rfl
    · exact h
  · exact h

/-! ## The handlers -/

theorem hPrepare_okb (τ : RState C) (m : Prepare) : OKB τ (hPrepare τ m) := by
  unfold hPrepare
  dsimp only
  have h2 := Mono.getOrDefault_snd_eq (τ.bumpRecv m.ballot) m.x
  have h0 : ∀ E, OSt E τ → True → OSt E (getOrDefault (τ.bumpRecv m.ballot) m.x).1 :=
    fun E h _ => (h.bumpRecv _).getOrDefault _
  split
  · exact OKBu.nil h0
  · refine OKBu.plain (fun E h u => (h0 E h u).setInst_keep h2 _ (by rfl)) ?_
    one_plain_tac

theorem hValidate_okb (τ : RState C) (m : Accept C) : OKB τ (hValidate τ m) := by
  unfold hValidate
  dsimp only
  have h0 : ∀ E, OSt E τ → True → OSt E (getOrDefault (τ.bumpRecv m.ballot) m.x).1 :=
    fun E h _ => (h.bumpRecv _).getOrDefault _
  split
  · exact OKBu.nil h0
  · refine OKBu.plain (fun E h u => validateHere_st (h0 E h u) _ _ _ _ _) ?_
    intro o ho
    rcases List.mem_append.mp ho with ho | ho
    · exact validateHere_plain _ _ _ _ _ _ o ho
    · rw [List.mem_singleton] at ho; subst ho; exact ⟨rfl, fun _ _ h => by cases h⟩

theorem hWaiting_okb (τ : RState C) (alive : Nat → Bool) (m : Waiting) :
    OKB τ (hWaiting τ alive m) := by
  unfold hWaiting
  dsimp only
  split
  · exact OKBu.nil (fun _ h _ => h)
  · have h2 := Mono.getOrDefault_snd_eq τ m.x
    have h3 : ∀ E, OSt E τ → True → OSt E (if m.k > (getOrDefault τ m.x).2.waitingK then
        (getOrDefault τ m.x).1.setInst m.x { (getOrDefault τ m.x).2 with waitingK := m.k }
        else (getOrDefault τ m.x).1) := by
      intro E h _
      split
      · exact (h.getOrDefault m.x).setInst_keep h2 _ rfl
      · exact h.getOrDefault m.x
    exact OKBu.ofT h3 (checkWaiting_okb _ alive)

theorem hCommit_okb (τ : RState C) (alive : Nat → Bool) (m : Accept C) :
    OKB τ (hCommit τ alive m) := by
  unfold hCommit
  dsimp only
  have h2 := Mono.getOrDefault_snd_eq ((τ.bumpCrt m.x.q m.x.i).bumpRecv m.ballot) m.x
  have h0 : ∀ E, OSt E τ → True →
      OSt E (getOrDefault ((τ.bumpCrt m.x.q m.x.i).bumpRecv m.ballot) m.x).1 :=
    fun E h _ => ((h.bumpCrt _ _).bumpRecv _).getOrDefault _
  split
  · exact OKBu.nil h0
  · split
    · exact OKBu.nil h0
    · refine commit_chain (fun E h u => ((h0 E h u).setInst_keep h2 _ (by rfl)).updateConflicts
        _ _ _) m.x alive (fun o ho => ?_) (fun o ho => List.mem_append_right _ ho)
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with (ho | ho) | ho
      · subst ho; exact Or.inl ⟨rfl, fun _ _ h => by cases h⟩
      · exact Or.inl (committedHere_plain _ _ o ho)
      · exact Or.inr ho

theorem hAccept_st {E : List (InstId × Int × Val C)} {τ : RState C} (h : OSt E τ)
    (m : Accept C) : OSt E (hAccept τ m).1 := by
  unfold hAccept
  dsimp only
  have h0 := ((h.bumpRecv m.ballot).bumpCrt m.x.q m.x.i).getOrDefault m.x
  have h2 := Mono.getOrDefault_snd_eq ((τ.bumpRecv m.ballot).bumpCrt m.x.q m.x.i) m.x
  split
  · exact h0
  · split
    · exact h0
    · exact (h0.setInst_keep h2 _ (by rfl)).updateConflicts _ _ _

theorem hAccept_outs (τ : RState C) (m : Accept C) :
    ∀ o ∈ (hAccept τ m).2, Plain o ∨
      o = .ev (.accepted m.x m.ballot ⟨m.command, m.seq, m.deps⟩) := by
  unfold hAccept
  dsimp only
  split
  · intro o ho; cases ho
  · split
    · intro o ho
      simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho; exact Or.inl ⟨rfl, fun _ _ h => by cases h⟩
    · intro o ho
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at ho
      rcases ho with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl ⟨rfl, fun _ _ h => by cases h⟩

theorem hAcceptReply_okb (τ : RState C) (alive : Nat → Bool) (m : AcceptReply) :
    OKB τ (hAcceptReply τ alive m) := by
  unfold hAcceptReply
  split
  · exact OKBu.nil (fun _ h _ => h)
  · rename_i r hr
    split
    · exact OKBu.nil (fun _ h _ => h)
    · rename_i lb hlb
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have h0 : ∀ E, OSt E τ → True → OSt E (τ.bumpRecv m.ballot) := fun E h _ => h.bumpRecv _
      dsimp only
      split
      · exact OKBu.nil h0
      rename_i hc1
      split
      · exact OKBu.nil h0
      split
      · exact OKBu.nil h0
      split
      · simp only [not_or, ne_eq, Decidable.not_not] at hc1
        refine commit_chain (fun E h _ => (h.bumpRecv _).setInst_lb hr' hlb _ _ (by rfl) (by rfl)
          (fun _ => by exact acc_le_comm) (fun hf => absurd (h.1 _ _ _ hr hlb (by exact hf))
            (by rw [hc1.1]; decide))) m.x alive (fun o ho => ?_)
          (fun o ho => List.mem_append_right _ ho)
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with ((ho | ho) | ho) | ho
        · subst ho; exact Or.inl ⟨rfl, fun _ _ h => by cases h⟩
        · exact Or.inl (committedHere_plain _ _ o ho)
        · exact Or.inl (plain_bcastCommitOf _ _ _ _ o ho)
        · exact Or.inr ho
      · exact OKBu.nil (fun E h _ => (h.bumpRecv _).setInst_lb hr' hlb _ _ (by rfl) (by rfl)
          (fun h => by exact h) (fun hf => by exact h.1 m.x r lb hr hlb hf))

theorem hPreAcceptReply_okb (τ : RState C) (alive : Nat → Bool) (m : PreAcceptReply) :
    OKB τ (hPreAcceptReply τ alive m) := by
  unfold hPreAcceptReply
  split
  · exact OKBu.nil (fun _ h _ => h)
  · rename_i r hr
    split
    · exact OKBu.nil (fun _ h _ => h)
    · rename_i lb hlb
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have h0 : ∀ E, OSt E τ → True → OSt E (τ.bumpRecv m.ballot) := fun E h _ => h.bumpRecv _
      dsimp only
      split
      · exact OKBu.nil h0
      split
      · exact OKBu.nil h0
      split
      · exact OKBu.nil h0
      split
      · exact OKBu.nil h0
      split
      · exact OKBu.nil h0
      rename_i hc5
      have hst : lb.status ≠ stNONE ∧ lb.status < stACCEPTED := by
        simp only [stPREACCEPTED, stPREACCEPTED_EQ, stNONE, stACCEPTED, ne_eq] at hc5 ⊢; omega
      split
      · refine commit_chain (fun E h _ => (h.bumpRecv _).setInst_lb hr' hlb _ _ (by rfl) (by rfl)
          (fun _ => by exact acc_le_comm) (fun hf => absurd (h.1 _ _ _ hr hlb (by exact hf)) hst.1)) m.x alive
          (fun o ho => ?_) (fun o ho => List.mem_append_left _ (List.mem_append_right _ ho))
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with (((ho | ho) | ho) | ho) | ho
        · subst ho; exact Or.inl ⟨rfl, fun _ _ h => by cases h⟩
        · subst ho; exact Or.inl ⟨rfl, fun _ _ h => by cases h⟩
        · exact Or.inl (committedHere_plain _ _ o ho)
        · exact Or.inr ho
        · exact Or.inl (plain_bcastCommitOf _ _ _ _ o ho)
      split
      · refine ⟨fun E h _ => ?_, ?_⟩
        · dsimp only
          rw [accs_append, accs_bcastAcceptOf, List.append_nil, accs_acc1]
          exact (h.bumpRecv _).accept hr' hlb hst.2 _ _ (by rfl) (by rfl)
            (by exact Nat.le_refl _) (fun hf => hst.1 (h.1 _ _ _ hr hlb (by exact hf))) _
            (by rfl) _
        · dsimp only
          refine accLogged_bcast (List.mem_singleton.mpr rfl) ?_
          intro o ho q a hq; subst hq; simp at ho
      · exact OKBu.nil (fun E h _ => (h.bumpRecv _).setInst_lb hr' hlb _ _ (by rfl) (by rfl)
          (fun h => by exact h) (fun hf => by exact h.1 m.x r lb hr hlb hf))

theorem hValidateOK_okb (τ : RState C) (alive : Nat → Bool) (m : ValidateOK) :
    OKB τ (hValidateOK τ alive m) := by
  unfold hValidateOK
  dsimp only
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact OKBu.nil (fun E h _ => recoveryLB_st_of (h.bumpRecv _) hr)
  · obtain ⟨he, r, hrr, hlb, -, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    split
    · exact OKBu.nil (fun E h _ => h.bumpRecv _)
    rename_i hval
    have hv : lb.validating = true := by revert hval; cases lb.validating <;> simp
    split
    · exact OKBu.nil (fun E h _ => h.bumpRecv _)
    have hON : ON τ (τ.bumpRecv m.ballot) m.x := fun E h => ⟨h.bumpRecv _, fun r0 lb0 e1 e2 => by
      rw [hrr] at e1; cases e1; rw [hlb] at e2; cases e2
      exact (h.bumpRecv _).1 _ _ _ hrr hlb (Or.inr (Or.inl hv))⟩
    have hm := hON.modLb (f := fun _ => { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv })
      (fun r0 lb0 e1 e2 => by
      rw [hrr] at e1; cases e1; rw [hlb] at e2; cases e2; exact ⟨rfl, rfl⟩)
    split
    · exact OKBu.nil (fun E h _ => (hm E h).1)
    have hm2 := hm.modLb (f := fun lb => { lb with validating := false })
      (fun _ _ _ _ => ⟨rfl, rfl⟩)
    split
    · exact OKBu.of (fun E h _ => ⟨(hm2 E h).1, (hm2 E h).2.undec⟩)
        (recoveryAccept_okbu _ alive m.x _ _ _ _)
    split
    · exact OKBu.of (fun E h _ => ⟨(hm2 E h).1, (hm2 E h).2.undec⟩)
        (recoveryAccept_okbu _ alive m.x _ _ _ _)
    have hm3 := hm2.modLb (f := fun lb => { lb with waiting := true }) (fun _ _ _ _ => ⟨rfl, rfl⟩)
    rw [List.append_assoc]
    refine OKBu.pre ?_ (OKBu.pre ?_ (OKBu.ofT (fun E h _ =>
      (waitingK_st (hm3 E h).1 m.x _).waitingRecoveries _) (checkWaiting_okb _ alive)))
    · one_plain_tac
    · intro o ho; simp only [List.mem_map] at ho; obtain ⟨q, _, rfl⟩ := ho
      exact ⟨rfl, fun _ _ h => by cases h⟩

theorem rfq_core {U : Prop} {τ σa : RState C} (hS : ∀ E, OSt E τ → U → OSt E σa)
    (alive : Nat → Bool) (x : InstId) (b : Int) (cmd : List C) (seq : Int) (deps : List Int)
    (sends : List (Out C)) (hs : ∀ o ∈ sends, Plain o) :
    OKBu U τ ((hValidateOK (validateHere σa x b cmd seq deps).1 alive
        (validateHere σa x b cmd seq deps).2.1).1,
      (validateHere σa x b cmd seq deps).2.2 ++ sends ++
        (hValidateOK (validateHere σa x b cmd seq deps).1 alive
          (validateHere σa x b cmd seq deps).2.1).2) := by
  rw [List.append_assoc]
  exact OKBu.pre (validateHere_plain _ _ _ _ _ _) (OKBu.pre hs
    (OKBu.ofT (fun E h hu => validateHere_st (hS E h hu) _ _ _ _ _) (hValidateOK_okb _ alive _)))

theorem recoverFromQuorum_okbu (τ : RState C) (alive : Nat → Bool) (x : InstId) :
    OKBu (NoneAt τ x) τ (recoverFromQuorum τ alive x) := by
  unfold recoverFromQuorum
  split
  · exact OKBu.nil (fun _ h _ => h)
  · rename_i lb hlb
    obtain ⟨r, hr, hrl⟩ := bind_lb_some hlb
    dsimp only
    split
    · exact OKBu.ofT (fun _ h _ => h) (recoveryCommit_okb ..)
    split
    · exact OKBu.mono NoneAt.undec (recoveryAccept_okbu ..)
    split
    · exact OKBu.mono NoneAt.undec (recoveryAccept_okbu ..)
    split
    · exact OKBu.mono NoneAt.undec (recoveryAccept_okbu ..)
    split
    · exact OKBu.mono NoneAt.undec (recoveryAccept_okbu ..)
    exact rfq_core (fun E h hN => h.modLb x _ (OFix.none hN (fun r0 lb0 e1 e2 => by
      rw [hr] at e1; cases e1; rw [hrl] at e2; cases e2; exact ⟨rfl, rfl⟩))) alive x _ _ _ _ _
      (fun o ho => by
        simp only [List.mem_map] at ho; obtain ⟨e, _, rfl⟩ := ho
        exact ⟨rfl, fun _ _ h => by cases h⟩)

theorem hPrepareReply_okb (τ : RState C) (alive : Nat → Bool) (m : PrepareReply C) :
    OKB τ (hPrepareReply τ alive m) := by
  unfold hPrepareReply
  dsimp only
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact OKBu.nil (fun E h _ => recoveryLB_st_of (h.bumpRecv _) hr)
  · obtain ⟨he, r, hrr, hlb, -, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hm : ∀ E, OSt E τ → True → OSt E (modLb (τ.bumpRecv m.ballot) m.x
        (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] })) := fun E h _ =>
      (h.bumpRecv _).modLb m.x _ (OFix.const (h.bumpRecv _).1 hrr hlb (by rfl) (by rfl)
        (by one_flag_tac))
    split
    · exact OKBu.nil (fun E h _ => h.bumpRecv _)
    split
    · exact OKBu.nil (fun E h _ => h.bumpRecv _)
    split
    · exact OKBu.ofT hm (checkWaiting_okb _ alive)
    split
    · exact OKBu.nil hm
    rename_i hprep
    have hp : lb.preparing = true := by revert hprep; cases lb.preparing <;> simp
    have hON : ON τ (modLb (τ.bumpRecv m.ballot) m.x
        (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] })) m.x := fun E h =>
      ⟨hm E h trivial, NoneAt.modLb (fun r0 lb0 e1 e2 => by
        rw [hrr] at e1; cases e1; rw [hlb] at e2; cases e2
        exact (h.bumpRecv _).1 _ _ _ hrr hlb (Or.inl hp)) (fun r0 lb0 e1 e2 => by
        rw [hrr] at e1; cases e1; rw [hlb] at e2; cases e2; rfl)⟩
    have hON2 := hON.modLb (f := fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length })
      (fun _ _ _ _ => ⟨rfl, rfl⟩)
    exact OKBu.seq (OKBu.of (fun E h _ => hON2 E h) (recoverFromQuorum_okbu _ alive m.x))
      (checkWaiting_okb _ alive)

theorem hPreAccept_okb (τ : RState C) (m : PreAccept C) : OKB τ (hPreAccept τ m) := by
  unfold hPreAccept
  dsimp only
  have h2 := Mono.getOrDefault_snd_eq ((τ.bumpRecv m.ballot).bumpCrt m.x.q m.x.i) m.x
  have h0 : ∀ E, OSt E τ → True →
      OSt E (getOrDefault ((τ.bumpRecv m.ballot).bumpCrt m.x.q m.x.i) m.x).1 :=
    fun E h _ => ((h.bumpRecv _).bumpCrt _ _).getOrDefault _
  split
  · exact OKBu.nil h0
  · refine OKBu.plain (fun E h u => ((h0 E h u).setInst_keep h2 _ (by rfl)).updateConflicts
      _ _ _) ?_
    one_plain_tac

theorem hPropose_okb (τ : RState C) (alive : Nat → Bool) (props : List (Proposal C))
    (hfresh : τ.inst ⟨τ.id, (τ.crtInstance τ.id + 1).toNat⟩ = none) :
    OKB τ (hPropose τ alive props) := by
  unfold hPropose
  split
  · exact OKBu.nil (fun _ h _ => h)
  · unfold startPhase1
    dsimp only
    refine OKBu.plain (fun E h _ => ?_) ?_
    · apply OSt.updateConflicts
      apply OSt.setInst_new (h.crtSet _) hfresh
      intro lb h' hf
      simp only [Option.some.injEq] at h'; subst h'; simp [lbFlag, lbDefault] at hf
    · intro o ho
      simp only [List.cons_append, List.nil_append, List.mem_cons] at ho
      rcases ho with rfl | ho
      · exact ⟨rfl, fun _ _ h => by cases h⟩
      · exact plain_sendAll (fun _ h => by cases h) o ho

theorem hRecover_okb (τ : RState C) (hB : BalSt τ) (alive : Nat → Bool) (x : InstId) :
    OKB τ (hRecover τ alive x) := by
  unfold hRecover
  have key : ∀ (τ0 : RState C) (r0 : InstRec C) (stop : Bool), (∀ E, OSt E τ → True → OSt E τ0) →
      τ0.inst x = some r0 → (∀ lb, r0.lb = some lb → lb.lastTriedBallot ≤ r0.bal) →
      OKB τ (if stop = true then (τ0, ([] : List (Out C))) else
        match nextBallot τ0 r0.bal 0 with
        | none => (τ0, [])
        | some b =>
          (τ0.setInst x { r0 with bal := b, lb := some { (lbDefault : LbRec C) with
              clientProposals := r0.lb.bind (·.clientProposals), lastTriedBallot := b,
              prepareReplies := [recoverOK τ0 { r0 with bal := b } x], preparing := true } },
            [Out.ev (.selfReply (recoverOK τ0 { r0 with bal := b } x))] ++
              bcastPrepare τ0 alive x b)) := by
    intro τ0 r0 stop h0 hr0 hbal
    split
    · exact OKBu.nil h0
    · split
      · exact OKBu.nil h0
      · rename_i b hb
        have hgt := nextBallot_gt hb
        refine OKBu.plain (fun E h u => (h0 E h u).setInst x _
          (fun lb h' _ => by simp only [Option.some.injEq] at h'; subst h'; rfl)
          (fun b0 hH => ?_)) ?_
        · obtain ⟨r1, lb1, e1, e2, e3, -⟩ := hH
          rw [hr0] at e1; cases e1
          have := hbal lb1 e2
          refine ⟨_, rfl, ?_, fun he => ?_⟩
          · show b0 ≤ b; omega
          · exfalso; have he' : b = b0 := he; omega
        · intro o ho
          simp only [List.cons_append, List.nil_append, List.mem_cons] at ho
          rcases ho with rfl | ho
          · exact ⟨rfl, fun _ _ h => by cases h⟩
          · unfold bcastPrepare at ho; exact plain_sendAll (fun _ h => by cases h) o ho
  rcases hh : τ.inst x with _ | r0
  · exact key _ _ _ (fun E h _ => h.setInst_new hh _ (fun lb h' => by
      simp [newInstanceDefault] at h')) (by simp) (fun lb h' => by simp [newInstanceDefault] at h')
  · exact key _ _ _ (fun E h _ => h) hh (fun lb h' => ((hB x r0 hh).2.1 lb h').2.1)

theorem hMsg_okb (τ : RState C) (alive : Nat → Bool) (m : Msg C) (hm : ∀ a, m ≠ .accept a) :
    OKB τ (hMsg τ alive m) := by
  cases m with
  | accept a => exact absurd rfl (hm a)
  | prepare m => exact hPrepare_okb τ m
  | prepareReply m => exact hPrepareReply_okb τ alive m
  | preAccept m => exact hPreAccept_okb τ m
  | preAcceptReply m => exact hPreAcceptReply_okb τ alive m
  | acceptReply m => exact hAcceptReply_okb τ alive m
  | commit m => exact hCommit_okb τ alive m
  | validate m => exact hValidate_okb τ m
  | validateOK m => exact hValidateOK_okb τ alive m
  | waiting m => exact hWaiting_okb τ alive m

theorem hMsg_prov (τ : RState C) (alive : Nat → Bool) (m : Msg C) (hm : ∀ a, m ≠ .accept a) :
    ∀ o ∈ (hMsg τ alive m).2, AccProv τ o := by
  cases m with
  | accept a => exact absurd rfl (hm a)
  | prepare m => exact (hPrepare_keep τ m).2
  | prepareReply m => exact (hPrepareReply_keep τ alive m).2
  | preAccept m => exact (hPreAccept_keep τ m).2
  | preAcceptReply m => exact (hPreAcceptReply_keep τ alive m).2
  | acceptReply m => exact (hAcceptReply_keep τ alive m).2
  | commit m => exact (hCommit_keep τ alive m).2
  | validate m => exact (hValidate_keep τ m).2
  | validateOK m => exact (hValidateOK_keep τ alive m).2
  | waiting m => exact (hWaiting_keep τ alive m).2

/-! ## The system invariant -/

/-- `l`'s own acceptances: its `accepted` events at ballots it owns. -/
def ownAccs (S : Sys C) (l : Nat) : List (InstId × Int × Val C) :=
  S.evs.filterMap fun pe => match pe with
    | (p, .accepted x b v) => if p = l ∧ b % (nR : Int) = (l : Int) then some (x, b, v) else none
    | _ => none

theorem mem_ownAccs {S : Sys C} {l : Nat} {x : InstId} {b : Int} {v : Val C} :
    (x, b, v) ∈ ownAccs S l ↔ (l, Ev.accepted x b v) ∈ S.evs ∧ ownB l b := by
  unfold ownAccs; rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨p, e⟩, he, h⟩
    cases e
    case accepted x' b' v' =>
      dsimp only at h
      split at h
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨rfl, hb⟩ := hc
        exact ⟨he, hb⟩
      · cases h
    all_goals (simp at h; done)
  · rintro ⟨he, hb⟩
    refine ⟨(l, .accepted x b v), he, ?_⟩
    dsimp only
    split
    · rfl
    · rename_i hc; exact absurd ⟨rfl, hb⟩ hc

theorem apply_evs_mem {S : Sys C} {i : Nat} {σ : RState C} {os : List (Out C)} {p : Nat}
    {e : Ev C} : (p, e) ∈ (S.apply i σ os).evs ↔ (p, e) ∈ S.evs ∨ (p = i ∧ Out.ev e ∈ os) := by
  simp only [Sys.apply_evs, List.mem_append, List.mem_filterMap]
  constructor
  · rintro (h | ⟨o, ho, h⟩)
    · exact Or.inl h
    · right
      cases o <;> simp [Out.evOf] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, ho⟩
  · rintro (h | ⟨rfl, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨_, h, rfl⟩

theorem apply_sent_mem {S : Sys C} {i : Nat} {σ : RState C} {os : List (Out C)} {fr to : Nat}
    {m : Msg C} :
    (fr, to, m) ∈ (S.apply i σ os).sent ↔ (fr, to, m) ∈ S.sent ∨ (fr = i ∧ Out.send to m ∈ os) := by
  simp only [Sys.apply_sent, List.mem_append, List.mem_filterMap]
  constructor
  · rintro (h | ⟨o, ho, h⟩)
    · exact Or.inl h
    · right
      cases o <;> simp [Out.sendOf] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rfl, ho⟩
  · rintro (h | ⟨rfl, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨_, h, rfl⟩

theorem ownB_unique {i j : Nat} {b : Int} (hi : ownB i b) (hj : ownB j b) : i = j := by
  unfold ownB at hi hj
  have : (i : Int) = j := hi.symm.trans hj
  omega

/-- **The invariant**: Accepts are logged (`msg`), acceptances are own or copies (`src`), and own
acceptances are unique per `(x, b)` and held (`st`). -/
structure OneInv (S : Sys C) : Prop where
  st : ∀ l, OSt (ownAccs S l) (S.rs l)
  msg : ∀ fr to a, (fr, to, Msg.accept a) ∈ S.sent →
    (fr, Ev.accepted a.x a.ballot ⟨a.command, a.seq, a.deps⟩) ∈ S.evs
  src : ∀ p x b v, (p, Ev.accepted x b v) ∈ S.evs → ownB p b ∨
    ∃ fr to a, (fr, to, Msg.accept a) ∈ S.sent ∧ a.x = x ∧ a.ballot = b ∧
      (⟨a.command, a.seq, a.deps⟩ : Val C) = v

theorem OneInv.apply {S : Sys C} (hI : OneInv S) (i : Nat) (σ : RState C) (os : List (Out C))
    (F : List (InstId × Int × Val C)) (hst : OSt (ownAccs S i ++ F) σ)
    (hF : ∀ x b v, Out.ev (.accepted x b v) ∈ os → ownB i b → (x, b, v) ∈ F)
    (hlog : AccLogged os)
    (hsrc : ∀ x b v, Out.ev (.accepted x b v) ∈ os → ownB i b ∨
      ∃ fr to a, (fr, to, Msg.accept a) ∈ S.sent ∧ a.x = x ∧ a.ballot = b ∧
        (⟨a.command, a.seq, a.deps⟩ : Val C) = v) :
    OneInv (S.apply i σ os) := by
  refine ⟨fun l => ?_, fun fr to a h => ?_, fun p x b v h => ?_⟩
  · simp only [Sys.apply_rs, upd_apply]
    split
    · rename_i hl; subst hl
      refine hst.sub (fun e he => ?_)
      obtain ⟨x, b, v⟩ := e
      rw [mem_ownAccs, apply_evs_mem] at he
      obtain ⟨he | ⟨-, he⟩, hb⟩ := he
      · exact List.mem_append_left _ (mem_ownAccs.mpr ⟨he, hb⟩)
      · exact List.mem_append_right _ (hF x b v he hb)
    · rename_i hl
      refine (hI.st l).sub (fun e he => ?_)
      obtain ⟨x, b, v⟩ := e
      rw [mem_ownAccs, apply_evs_mem] at he
      obtain ⟨he | ⟨hli, -⟩, hb⟩ := he
      · exact mem_ownAccs.mpr ⟨he, hb⟩
      · exact absurd hli hl
  · rw [apply_sent_mem] at h
    rcases h with h | ⟨rfl, h⟩
    · exact apply_evs_mem.mpr (Or.inl (hI.msg fr to a h))
    · exact apply_evs_mem.mpr (Or.inr ⟨rfl, hlog to a h⟩)
  · rw [apply_evs_mem] at h
    rcases h with h | ⟨rfl, h⟩
    · rcases hI.src p x b v h with h | ⟨fr, to, a, hs, h1⟩
      · exact Or.inl h
      · exact Or.inr ⟨fr, to, a, apply_sent_mem.mpr (Or.inl hs), h1⟩
    · rcases hsrc x b v h with h | ⟨fr, to, a, hs, h1⟩
      · exact Or.inl h
      · exact Or.inr ⟨fr, to, a, apply_sent_mem.mpr (Or.inl hs), h1⟩

/-- A step whose block is `OKB` and whose acceptances are at bookkeeping ballots (owned). -/
theorem OneInv.apply_okb {S : Sys C} (hI : OneInv S) (i : Nat)
    (hown : ∀ x r lb, (S.rs i).inst x = some r → r.lb = some lb → ownB i lb.lastTriedBallot)
    {p : RState C × List (Out C)} (hk : OKB (S.rs i) p) (hp : ∀ o ∈ p.2, AccProv (S.rs i) o) :
    OneInv (S.apply i p.1 p.2) :=
  hI.apply i p.1 p.2 (accs p.2) (hk.1 _ (hI.st i) trivial) (fun x b v he _ => mem_accs.mpr he)
    hk.2 (fun x b v he => by
      have h : lbAt (S.rs i) x b := hp _ he
      obtain ⟨r, lb, hr, hl, rfl⟩ := h
      exact Or.inl (hown x r lb hr hl))

theorem oneInv_init (t : Bool) : OneInv (Sys.init (C := C) t) :=
  ⟨fun l => ⟨fun x r lb h => by simp [Sys.init, RState.init] at h,
    fun x b v v' h => by simp [ownAccs, Sys.init] at h,
    fun x b v h => by simp [ownAccs, Sys.init] at h⟩,
   fun fr to a h => by simp [Sys.init] at h, fun p x b v h => by simp [Sys.init] at h⟩

theorem oneInv_step {S S' : Sys C} (hR : Reachable S) (hI : OneInv S) (hs : Step S S') :
    OneInv S' := by
  have hN := namesInv_reachable S hR
  have hO := ownInv_reachable S hR
  have hB := balInv_reachable S hR
  have hBl := ballotInv_reachable S hR
  have hSf := selfInv_reachable S hR
  have hown : ∀ i x r lb, (S.rs i).inst x = some r → r.lb = some lb →
      ownB i lb.lastTriedBallot :=
    fun i x r lb hr hl => by have := (hO.st i x r lb hr hl).1; rw [hN.id i] at this; exact this
  cases hs with
  | propose i alive props hi _ _ =>
    have hfresh : (S.rs i).inst ⟨(S.rs i).id, ((S.rs i).crtInstance (S.rs i).id + 1).toNat⟩ =
        none := by
      rw [hN.id i]
      have hl := hN.low i i
      exact ownRowFresh_reachable S hR i _ hi (by omega)
    exact hI.apply_okb i (hown i) (hPropose_okb _ alive props hfresh) (hPropose_obl _ alive props).2
  | deliver fr to alive m rest _ hnet =>
    have hI' : OneInv { S with net := upd S.net fr (upd (S.net fr) to rest) } :=
      ⟨hI.st, hI.msg, hI.src⟩
    have hsent : (fr, to, m) ∈ S.sent :=
      hBl.net fr to m (by rw [hnet]; exact List.mem_cons_self ..)
    by_cases hm : ∃ a, m = .accept a
    · obtain ⟨a, rfl⟩ := hm
      have hob : ownB fr a.ballot := hO.msg fr to _ a.ballot hsent rfl
      have hne : fr ≠ to := (hSf.msg fr to _ hsent).1
      have ho := hAccept_outs (S.rs to) a
      refine hI'.apply to _ _ [] ?_ ?_ ?_ ?_
      · rw [List.append_nil]; exact hAccept_st (hI.st to) a
      · intro x b v he hb
        rcases ho _ he with hp | hp
        · exact absurd hp.acc (by simp [accOf])
        · cases hp; exact absurd (ownB_unique hob hb) hne
      · intro q a' hq
        rcases ho _ hq with hp | hp
        · exact absurd rfl (hp.send q a')
        · cases hp
      · intro x b v he; right
        rcases ho _ he with hp | hp
        · exact absurd hp.acc (by simp [accOf])
        · cases hp; exact ⟨fr, to, a, hsent, rfl, rfl, rfl⟩
    · have hm' : ∀ a, m ≠ .accept a := fun a h => hm ⟨a, h⟩
      exact hI'.apply_okb to (hown to) (hMsg_okb _ alive m hm') (hMsg_prov _ alive m hm')
  | lose fr to m rest hnet => exact ⟨hI.st, hI.msg, hI.src⟩
  | recover i alive x hi _ _ =>
    exact hI.apply_okb i (hown i) (hRecover_okb _ (hB.st i) alive x) (hRecover_obl _ alive x).2
  | beLeader i _ =>
    refine ⟨fun l => ?_, hI.msg, hI.src⟩
    show OSt (ownAccs S l) (upd S.rs i { S.rs i with isLeader := true } l)
    rw [upd_apply]
    split
    · rename_i h; subst h; exact (hI.st _).of_inst rfl
    · exact hI.st l

/-- Every acceptance issued is an own acceptance of its ballot's owner. -/
theorem acceptIssued_own {S : Sys C} (hI : OneInv S) (hO : OwnInv S) {x : InstId} {b : Int}
    {v : Val C} (h : acceptIssued S x b v) : ∃ l, ownB l b ∧ (x, b, v) ∈ ownAccs S l := by
  rcases h with ⟨l, fr, to, hs⟩ | ⟨p, hp⟩
  · have hob : ownB fr b := hO.msg fr to _ b hs rfl
    exact ⟨fr, hob, mem_ownAccs.mpr ⟨hI.msg fr to _ hs, hob⟩⟩
  · rcases hI.src p x b v hp with hb | ⟨fr, to, a, hs, rfl, rfl, rfl⟩
    · exact ⟨p, hb, mem_ownAccs.mpr ⟨hp, hb⟩⟩
    · have hob : ownB fr a.ballot := hO.msg fr to _ a.ballot hs rfl
      exact ⟨fr, hob, mem_ownAccs.mpr ⟨hI.msg fr to a hs, hob⟩⟩

end One

/-- Every reachable system satisfies `One.OneInv`. -/
theorem oneInv_reachable : ∀ S : Sys C, Reachable S → One.OneInv S :=
  reachable_induction _ One.oneInv_init (fun _ _ hR hI hs => One.oneInv_step hR hI hs)

/-- **A-one** (plan §11.2): every Accept sent and every acceptance of `x` at ballot `b` carry one
value. -/
theorem acceptIssued_unique (S : Sys C) (hR : Reachable S) (x : InstId) (b : Int) (v v' : Val C)
    (h : acceptIssued S x b v) (h' : acceptIssued S x b v') : v = v' := by
  have hI := oneInv_reachable S hR
  have hO := ownInv_reachable S hR
  obtain ⟨l, hl, hm⟩ := One.acceptIssued_own hI hO h
  obtain ⟨l', hl', hm'⟩ := One.acceptIssued_own hI hO h'
  obtain rfl := One.ownB_unique hl hl'
  exact (hI.st l).2.1 x b v v' hm hm'

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

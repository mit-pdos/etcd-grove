/-
A-lb past l. 57, the inductive part (notes/epaxos-optimized-quorum-plan.md §11.2, "The leader's
bookkeeping"): a bookkeeping `lb` of `x` at `l` that is `validating` or `waiting` (`β` its
`lastTriedBallot`, `Q` its first `qSize` RecoverOKs) has `qSize = n - f`, `Q` a recovery quorum at
`β` reaching l. 57, `rmax = |rset Q| ≥ qSize - e`, its value the head of `rset Q`, which `l`
validated at `β`; its `validateOKs` are distinct acceptors of `Q`, all of them once `waiting`, and
then `l` logged `waitingSent x rmax`. Every `waitingSent x k` event is backed by such a quorum
(`waitingQ_reachable`), which Lemma 12 (`WaitFast.lean`) counts.

Per replica, a state predicate `QSt Rp E` (the RecoverOK predicate `Rp` and the replica's events `E`
of the step's final system, so that every block's outputs are in `E`, as Payload's `AK E`), with a
clause for `preparing` bookkeepings (`|prepareReplies| < n - f`, or the hRecover's one reply), which
gives `qSize = n - f` when `hPrepareReply` fires. Writers: `recoverFromQuorum` (l. 58: the guards of
l. 53-57 give `reaches57`, the code's `R` is `rset Q`), `hValidateOK` (its checks `inQuorum` and
`!contains`), `hPrepareReply` (appends past `qSize`), and the flag clears.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.LbQ

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

namespace LbQ2

/-- The recovery quorum of a bookkeeping: its first `qSize` RecoverOKs. -/
def qOf (lb : LbRec C) : List (PrepareReply C) := lb.prepareReplies.take lb.qSize

/-- Replies from distinct acceptors, each `Rp`, about `x` at `b`. -/
def QRep (Rp : PrepareReply C → Prop) (x : InstId) (b : Int) (Q : List (PrepareReply C)) : Prop :=
  (Q.map (·.acceptorId)).Nodup ∧ ∀ m ∈ Q, Rp m ∧ m.x = x ∧ m.ballot = b

/-- A flagged bookkeeping past l. 57. -/
def G (Rp : PrepareReply C → Prop) (E : Ev C → Prop) (x : InstId) (lb : LbRec C) : Prop :=
  lb.qSize = slowQuorum ∧ lb.qSize ≤ lb.prepareReplies.length ∧
  QRep Rp x lb.lastTriedBallot (qOf lb) ∧ reaches57 (qOf lb) x ∧
  lb.rmax = (rset (qOf lb)).length ∧ lb.qSize - eR ≤ lb.rmax ∧
  (∃ ch rest, rset (qOf lb) = ch :: rest ∧ lb.cmds = some ch.command ∧ lb.seq = ch.seq ∧
    lb.deps = ch.deps ∧ ∃ inv, E (.validated x lb.lastTriedBallot ch.command ch.seq ch.deps inv)) ∧
  lb.validateOKs.Nodup ∧ (∀ a ∈ lb.validateOKs, a ∈ (qOf lb).map (·.acceptorId)) ∧
  (lb.waiting = true → lb.qSize ≤ lb.validateOKs.length ∧ E (.waitingSent x (lb.rmax : Int)))

/-- The per-bookkeeping invariant. -/
def QLb (Rp : PrepareReply C → Prop) (E : Ev C → Prop) (x : InstId) (lb : LbRec C) : Prop :=
  (lb.preparing = true → lb.validating = false ∧ lb.waiting = false ∧
    (lb.prepareReplies.length < slowQuorum ∨ lb.prepareReplies.length = 1)) ∧
  (lb.validating = true ∨ lb.waiting = true → G Rp E x lb)

def QSt (Rp : PrepareReply C → Prop) (E : Ev C → Prop) (σ : RState C) : Prop :=
  ∀ x r lb, σ.inst x = some r → r.lb = some lb → QLb Rp E x lb

/-- What a `waitingSent x k` stands on. -/
def WQ (Rp : PrepareReply C → Prop) (x : InstId) (k : Int) : Prop :=
  ∃ Q b, Q.length = slowQuorum ∧ QRep Rp x b Q ∧ reaches57 Q x ∧ k = ((rset Q).length : Int)

def WO (Rp : PrepareReply C → Prop) (os : List (Out C)) : Prop :=
  ∀ x k, Out.ev (.waitingSent x k) ∈ os → WQ Rp x k

def EO (E : Ev C → Prop) (os : List (Out C)) : Prop := ∀ e, Out.ev e ∈ os → E e

/-- A block: given its events in `E`, its state is `QSt` and its `waitingSent`s are backed. -/
def QB (Rp : PrepareReply C → Prop) (E : Ev C → Prop) (p : RState C × List (Out C)) : Prop :=
  EO E p.2 → QSt Rp E p.1 ∧ WO Rp p.2

variable {Rp : PrepareReply C → Prop} {E : Ev C → Prop}

/-! ## Output lemmas -/

theorem EO.left {o1 o2 : List (Out C)} (h : EO E (o1 ++ o2)) : EO E o1 :=
  fun e he => h e (List.mem_append_left _ he)
theorem EO.right {o1 o2 : List (Out C)} (h : EO E (o1 ++ o2)) : EO E o2 :=
  fun e he => h e (List.mem_append_right _ he)

theorem WO.nil : WO Rp ([] : List (Out C)) := fun _ _ h => (nomatch h)
theorem WO.append {o1 o2 : List (Out C)} (h1 : WO Rp o1) (h2 : WO Rp o2) : WO Rp (o1 ++ o2) :=
  fun x k h => (List.mem_append.mp h).elim (h1 x k) (h2 x k)
theorem WO.sub {o1 o2 : List (Out C)} (h : WO Rp o2) (hs : ∀ o ∈ o1, o ∈ o2) : WO Rp o1 :=
  fun x k ho => h x k (hs _ ho)
theorem wo_sendAll (to : List Nat) (m : Msg C) : WO Rp (sendAll to m) := by
  intro x k h; obtain ⟨q, _, hq⟩ := mem_sendAll.mp h; cases hq
theorem wo_rep (ps : List (Proposal C)) : WO Rp (ps.map Out.repropose) := by
  intro x k h; simp at h
theorem wo_ev {e : Ev C} (he : ∀ x k, e ≠ .waitingSent x k) : WO Rp [Out.ev e] := by
  intro x k h
  simp only [List.mem_singleton, Out.ev.injEq] at h
  exact absurd h.symm (he x k)
theorem wo_sends {α : Type} (l : List α) (f : α → Nat) (g : α → Msg C) :
    WO Rp (l.map (fun a => Out.send (f a) (g a))) := by
  intro x k h; simp at h

theorem QB.nil {σ : RState C} (h : QSt Rp E σ) : QB Rp E (σ, []) := fun _ => ⟨h, WO.nil⟩

theorem QB.seq {σ1 σ2 : RState C} {o1 o2 : List (Out C)} (h1 : QB Rp E (σ1, o1))
    (h2 : QSt Rp E σ1 → QB Rp E (σ2, o2)) : QB Rp E (σ2, o1 ++ o2) := by
  intro hE
  obtain ⟨hs1, hw1⟩ := h1 hE.left
  obtain ⟨hs2, hw2⟩ := h2 hs1 hE.right
  exact ⟨hs2, hw1.append hw2⟩

/-! ## The per-bookkeeping predicate -/

theorem qlb_off {x : InstId} {lb : LbRec C} (hp : lb.preparing = false) (hv : lb.validating = false)
    (hw : lb.waiting = false) : QLb Rp E x lb := by
  refine ⟨fun h => (by rw [hp] at h; cases h), fun h => ?_⟩
  rw [hv, hw] at h; simp at h

/-- The fields `G` reads kept, flags only falling. -/
theorem QLb.frame {x : InstId} {lb lb' : LbRec C} (h : QLb Rp E x lb)
    (h1 : lb'.qSize = lb.qSize) (h2 : lb'.prepareReplies = lb.prepareReplies)
    (h3 : lb'.lastTriedBallot = lb.lastTriedBallot) (h4 : lb'.rmax = lb.rmax)
    (h5 : lb'.cmds = lb.cmds) (h6 : lb'.seq = lb.seq) (h7 : lb'.deps = lb.deps)
    (h8 : lb'.validateOKs = lb.validateOKs) (hp : lb'.preparing = true → lb.preparing = true)
    (hv : lb'.validating = true → lb.validating = true) (hw : lb'.waiting = true → lb.waiting = true) :
    QLb Rp E x lb' := by
  have hq : qOf lb' = qOf lb := by unfold qOf; rw [h1, h2]
  refine ⟨fun hp' => ?_, fun hf => ?_⟩
  · obtain ⟨a, b, c⟩ := h.1 (hp hp')
    refine ⟨?_, ?_, by rw [h2]; exact c⟩
    · cases hh : lb'.validating
      · rfl
      · rw [hv hh] at a; cases a
    · cases hh : lb'.waiting
      · rfl
      · rw [hw hh] at b; cases b
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ :=
      h.2 (hf.elim (fun h' => Or.inl (hv h')) (fun h' => Or.inr (hw h')))
    refine ⟨by rw [h1]; exact g1, by rw [h1, h2]; exact g2, by rw [hq, h3]; exact g3,
      by rw [hq]; exact g4, by rw [hq, h4]; exact g5, by rw [h1, h4]; exact g6, ?_,
      by rw [h8]; exact g8, by rw [hq, h8]; exact g9, fun hw' => ?_⟩
    · obtain ⟨ch, rest, a1, a2, a3, a4, a5⟩ := g7
      exact ⟨ch, rest, by rw [hq]; exact a1, by rw [h5]; exact a2, by rw [h6]; exact a3,
        by rw [h7]; exact a4, by rw [h3]; exact a5⟩
    · obtain ⟨a, b⟩ := g10 (hw hw')
      exact ⟨by rw [h1, h8]; exact a, by rw [h4]; exact b⟩

theorem QLb.mono {Rp' : PrepareReply C → Prop} {E' : Ev C → Prop} {x : InstId} {lb : LbRec C}
    (h : QLb Rp E x lb) (hR : ∀ m, Rp m → Rp' m) (hE : ∀ e, E e → E' e) : QLb Rp' E' x lb := by
  refine ⟨h.1, fun hf => ?_⟩
  obtain ⟨g1, g2, ⟨g3a, g3b⟩, g4, g5, g6, g7, g8, g9, g10⟩ := h.2 hf
  refine ⟨g1, g2, ⟨g3a, fun m hm => ?_⟩, g4, g5, g6, ?_, g8, g9, fun hw => ?_⟩
  · obtain ⟨a, b, c⟩ := g3b m hm; exact ⟨hR m a, b, c⟩
  · obtain ⟨ch, rest, a1, a2, a3, a4, inv, a5⟩ := g7
    exact ⟨ch, rest, a1, a2, a3, a4, inv, hE _ a5⟩
  · obtain ⟨a, b⟩ := g10 hw; exact ⟨a, hE _ b⟩

theorem QSt.mono {Rp' : PrepareReply C → Prop} {E' : Ev C → Prop} {σ : RState C}
    (h : QSt Rp E σ) (hR : ∀ m, Rp m → Rp' m) (hE : ∀ e, E e → E' e) : QSt Rp' E' σ :=
  fun x r lb hr hl => (h x r lb hr hl).mono hR hE

theorem WQ.mono {Rp' : PrepareReply C → Prop} {x : InstId} {k : Int} (h : WQ Rp x k)
    (hR : ∀ m, Rp m → Rp' m) : WQ Rp' x k := by
  obtain ⟨Q, b, h1, ⟨h2, h3⟩, h4, h5⟩ := h
  exact ⟨Q, b, h1, ⟨h2, fun m hm => ⟨hR m (h3 m hm).1, (h3 m hm).2⟩⟩, h4, h5⟩

/-- A `G` bookkeeping backs a `waitingSent` of its `rmax`. -/
theorem G.wq {x : InstId} {lb : LbRec C} (h : G Rp E x lb) : WQ Rp x (lb.rmax : Int) := by
  obtain ⟨g1, g2, g3, g4, g5, -⟩ := h
  refine ⟨qOf lb, lb.lastTriedBallot, ?_, g3, g4, by rw [g5]⟩
  unfold qOf; rw [List.length_take]; omega

/-! ## State lemmas -/

namespace QSt

variable {σ : RState C}

theorem of_inst (h : QSt Rp E σ) {σ' : RState C} (he : σ'.inst = σ.inst) : QSt Rp E σ' := by
  intro x r lb hr hl; rw [he] at hr; exact h x r lb hr hl

theorem bumpRecv (h : QSt Rp E σ) (b : Int) : QSt Rp E (σ.bumpRecv b) := h.of_inst (by simp)
theorem bumpCrt (h : QSt Rp E σ) (q : Nat) (n : Int) : QSt Rp E (σ.bumpCrt q n) :=
  h.of_inst (by simp)
theorem updateConflicts (h : QSt Rp E σ) (cmds : List C) (x : InstId) (seq : Int) :
    QSt Rp E (model.updateConflicts σ cmds x seq) := h.of_inst rfl
theorem waitingRecoveries (h : QSt Rp E σ) (l : List InstId) :
    QSt Rp E { σ with waitingRecoveries := l } := h.of_inst rfl
theorem crtSet (h : QSt Rp E σ) (f : Nat → Int) : QSt Rp E { σ with crtInstance := f } :=
  h.of_inst rfl

theorem setInst (h : QSt Rp E σ) (x : InstId) (r' : InstRec C)
    (hr : ∀ lb', r'.lb = some lb' → QLb Rp E x lb') : QSt Rp E (σ.setInst x r') := by
  intro y r lb hy hl
  by_cases hyx : y = x
  · subst hyx
    simp only [setInst_inst, upd_same, Option.some.injEq] at hy
    subst hy
    exact hr lb hl
  · simp only [setInst_inst, upd_other _ _ _ _ hyx] at hy
    exact h y r lb hy hl

theorem setInst_off (h : QSt Rp E σ) (x : InstId) (r' : InstRec C)
    (hr : ∀ lb', r'.lb = some lb' →
      lb'.preparing = false ∧ lb'.validating = false ∧ lb'.waiting = false) :
    QSt Rp E (σ.setInst x r') :=
  h.setInst x r' (fun lb' h' => by obtain ⟨a, b, c⟩ := hr lb' h'; exact qlb_off a b c)

theorem setInst_keep (h : QSt Rp E σ) {x : InstId} {r0 : InstRec C}
    (hx : σ.inst x = some r0) (r' : InstRec C) (hl : r'.lb = r0.lb) : QSt Rp E (σ.setInst x r') :=
  h.setInst x r' (fun lb' e2 => h x r0 lb' hx (hl ▸ e2))

theorem getOrDefault (h : QSt Rp E σ) (x : InstId) : QSt Rp E (model.getOrDefault σ x).1 := by
  unfold model.getOrDefault
  split
  · exact h
  · exact h.setInst _ _ (fun lb h' => by simp [newInstanceDefault] at h')

theorem modLb_at (h : QSt Rp E σ) {x : InstId} {r : InstRec C} {lb : LbRec C}
    (hr : σ.inst x = some r) (hl : r.lb = some lb) (f : LbRec C → LbRec C)
    (hf : QLb Rp E x (f lb)) : QSt Rp E (model.modLb σ x f) := by
  unfold model.modLb
  simp only [hr, hl]
  exact h.setInst _ _ (fun lb' h' => by simp only [Option.some.injEq] at h'; subst h'; exact hf)

/-- `modLb` keeping the fields `G` reads, flags only falling. -/
theorem modLb_frame (h : QSt Rp E σ) (x : InstId) (f : LbRec C → LbRec C)
    (hf : ∀ lb, (f lb).qSize = lb.qSize ∧ (f lb).prepareReplies = lb.prepareReplies ∧
      (f lb).lastTriedBallot = lb.lastTriedBallot ∧ (f lb).rmax = lb.rmax ∧ (f lb).cmds = lb.cmds ∧
      (f lb).seq = lb.seq ∧ (f lb).deps = lb.deps ∧ (f lb).validateOKs = lb.validateOKs ∧
      ((f lb).preparing = true → lb.preparing = true) ∧
      ((f lb).validating = true → lb.validating = true) ∧
      ((f lb).waiting = true → lb.waiting = true)) :
    QSt Rp E (model.modLb σ x f) := by
  unfold model.modLb
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hf lb
      exact h.setInst _ _ (fun lb' h' => by
        simp only [Option.some.injEq] at h'; subst h'
        exact (h x r lb hr hlb).frame a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)
    · exact h
  · exact h

theorem modLb_wfalse (h : QSt Rp E σ) (x : InstId) :
    QSt Rp E (model.modLb σ x (fun lb => { lb with waiting := false })) :=
  h.modLb_frame x _ (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, id, fun h => by cases h⟩)

theorem modLb_clients (h : QSt Rp E σ) {x : InstId} {r0 : InstRec C} {lb0 : LbRec C}
    (hx : σ.inst x = some r0) (hl : r0.lb = some lb0) (r' : InstRec C)
    (hr' : r'.lb = some { lb0 with clientProposals := none }) : QSt Rp E (σ.setInst x r') :=
  h.setInst x r' (fun lb' e => by
    rw [hr'] at e; cases e
    exact (h x r0 lb0 hx hl).frame rfl rfl rfl rfl rfl rfl rfl rfl id id id)

theorem modLb_eq' {σ : RState C} {x : InstId} {r : InstRec C} {lb : LbRec C}
    (hr : σ.inst x = some r) (hl : r.lb = some lb) (f : LbRec C → LbRec C) :
    model.modLb σ x f = σ.setInst x { r with lb := some (f lb) } := by
  unfold model.modLb
  simp only [hr, hl]

theorem modLb3 (h : QSt Rp E σ) {x : InstId} {r : InstRec C} {lb : LbRec C}
    (hr : σ.inst x = some r) (hl : r.lb = some lb) (f g k : LbRec C → LbRec C)
    (hk : QLb Rp E x (k (g (f lb)))) :
    QSt Rp E (model.modLb (model.modLb (model.modLb σ x f) x g) x k) := by
  have e1 := modLb_eq' hr hl f
  have hr1 : (model.modLb σ x f).inst x = some { r with lb := some (f lb) } := by rw [e1]; simp
  have e2 := modLb_eq' hr1 rfl g
  have hr2 : (model.modLb (model.modLb σ x f) x g).inst x =
      some { { r with lb := some (f lb) } with lb := some (g (f lb)) } := by rw [e2]; simp
  rw [modLb_eq' hr2 rfl k, e2, e1]
  unfold RState.setInst
  simp only [upd_upd_same]
  exact h.setInst _ _ (fun lb' h' => by simp only [Option.some.injEq] at h'; subst h'; exact hk)

end QSt

theorem modLb_eq {σ : RState C} {x : InstId} {r : InstRec C} {lb : LbRec C}
    (hr : σ.inst x = some r) (hl : r.lb = some lb) (f : LbRec C → LbRec C) :
    model.modLb σ x f = σ.setInst x { r with lb := some (f lb) } := by
  unfold model.modLb
  simp only [hr, hl]

theorem setInst_setInst (σ : RState C) (x : InstId) (a b : InstRec C) :
    (σ.setInst x a).setInst x b = σ.setInst x b := by
  unfold RState.setInst
  simp only [upd_upd_same]

theorem modLb_modLb {σ : RState C} {x : InstId} {r : InstRec C} {lb : LbRec C}
    (hr : σ.inst x = some r) (hl : r.lb = some lb) (f g : LbRec C → LbRec C) :
    model.modLb (model.modLb σ x f) x g = σ.setInst x { r with lb := some (g (f lb)) } := by
  rw [modLb_eq hr hl f, modLb_eq (r := { r with lb := some (f lb) }) (lb := f lb) (by simp) rfl g,
    setInst_setInst]

/-! ## The building blocks -/

theorem committedHere_q {τ : RState C} (hS : QSt Rp E τ) (x : InstId) :
    QB Rp E (committedHere τ x) := by
  unfold committedHere
  repeat' split
  all_goals first
    | exact QB.nil hS
    | skip
  rename_i r hr _ _ lb hlb _ ps _
  exact fun _ => ⟨hS.modLb_clients hr hlb _ rfl, wo_rep ps⟩

theorem recoveryAccept_q {τ : RState C} (hS : QSt Rp E τ) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) (fv : Bool) :
    QB Rp E (recoveryAccept τ alive x cmds seq deps fv) := by
  unfold recoveryAccept
  split
  · split
    · dsimp only
      refine fun _ => ⟨((hS.setInst_off _ _ (fun lb' h' => by
        simp only [Option.some.injEq] at h'; subst h'; exact ⟨rfl, rfl, rfl⟩)).bumpCrt _ _).updateConflicts
          _ _ _, ?_⟩
      refine WO.append (WO.append (wo_ev (fun _ _ h => by cases h)) ?_) (wo_sendAll _ _)
      cases fv
      · exact WO.nil
      · exact wo_ev (fun _ _ h => by cases h)
    · exact QB.nil hS
  · exact QB.nil hS

/-- `recoveryCommit`'s tail, from the state `σ1` after its write. -/
theorem rc_tail_q {σ1 : RState C} (hS : QSt Rp E σ1) (x : InstId) (alive : Nat → Bool) (e : Ev C)
    (he : ∀ y k, e ≠ .waitingSent y k) (lb : LbRec C) :
    QB Rp E ((committedHere σ1 x).1,
      [.ev e] ++ (committedHere σ1 x).2 ++ bcastCommitOf (committedHere σ1 x).1 alive x lb) := by
  intro hE
  have hc := committedHere_q hS x (fun e he => hE e (List.mem_append_left _
    (List.mem_append_right _ he)))
  exact ⟨hc.1, WO.append (WO.append (wo_ev he) hc.2) (wo_sendAll _ _)⟩

theorem recoveryCommit_q {τ : RState C} (hS : QSt Rp E τ) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) :
    QB Rp E (recoveryCommit τ alive x cmds seq deps) := by
  unfold recoveryCommit
  split
  · split
    · dsimp only
      exact rc_tail_q (((hS.setInst_off _ _ (fun lb' h' => by
        simp only [Option.some.injEq] at h'; subst h'; exact ⟨rfl, rfl, rfl⟩)).bumpCrt
          _ _).updateConflicts _ _ _) x alive _ (fun _ _ h => by cases h) _
    · exact QB.nil hS
  · exact QB.nil hS

theorem endWait_q {τ : RState C} (hS : QSt Rp E τ) (alive : Nat → Bool) (x : InstId)
    {p : RState C × List (Out C)} (he : endWait τ alive x = some p) : QB Rp E p := by
  unfold endWait at he
  dsimp only at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (injection he with he; subst he
       first | exact recoveryCommit_q hS alive x _ _ _ | exact recoveryAccept_q hS alive x _ _ _ _)

theorem recoveryLB_q {τ τ' : RState C} (hS : QSt Rp E τ) {x : InstId} {b : Int}
    {o : Option (LbRec C)} (hh : recoveryLB τ x b = (τ', o)) : QSt Rp E τ' := by
  rcases o with _ | lb
  · rcases recoveryLB_none hh with h | ⟨r, lb, hr, hlb, h⟩
    · rw [h]; exact hS
    · rw [h]; exact hS.setInst_off _ _ (fun lb' h' => by
        simp only [Option.some.injEq] at h'; subst h'; exact ⟨rfl, rfl, rfl⟩)
  · rw [(recoveryLB_some hh).1]; exact hS

theorem checkWaitingPass_q {τ : RState C} (hS : QSt Rp E τ) (alive : Nat → Bool) :
    QB Rp E ((checkWaitingPass τ alive).1, (checkWaitingPass τ alive).2.1) := by
  unfold checkWaitingPass
  dsimp only
  have key := foldl_inv
    (fun acc : RState C × List (Out C) × List InstId × Bool =>
      EO E acc.2.1 → QSt Rp E acc.1 ∧ WO Rp acc.2.1)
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
    τ.waitingRecoveries (τ, [], [], false) (fun _ => ⟨hS, WO.nil⟩) ?_
  · exact key
  · intro acc iid _ hacc
    rcases acc with ⟨σ1, outs, still, pr⟩
    dsimp only at hacc ⊢
    split
    · exact hacc
    · split
      · exact hacc
      · rcases hr : recoveryLB σ1 iid _ with ⟨σ2, _ | lb⟩
        · dsimp only
          intro hE
          obtain ⟨h1, h2⟩ := hacc hE
          exact ⟨recoveryLB_q h1 hr, h2⟩
        · dsimp only
          have he2 := (recoveryLB_some hr).1
          subst he2
          rcases he : endWait σ2 alive iid with _ | ⟨σ3, o⟩
          · exact hacc
          · dsimp only
            intro hE
            obtain ⟨h1, h2⟩ := hacc hE.left
            have hb := endWait_q h1 alive iid he hE.right
            exact ⟨hb.1.modLb_wfalse iid, h2.append hb.2⟩

theorem checkWaitingN_q (alive : Nat → Bool) (k : Nat) {τ : RState C} (hS : QSt Rp E τ) :
    QB Rp E (checkWaitingN alive k τ) := by
  induction k generalizing τ with
  | zero => exact QB.nil hS
  | succ k ih =>
    unfold checkWaitingN
    dsimp only
    split
    · exact QB.seq (checkWaitingPass_q hS alive) (fun h => ih h)
    · have := checkWaitingPass_q (E := E) hS alive
      simpa using this

theorem checkWaiting_q {τ : RState C} (hS : QSt Rp E τ) (alive : Nat → Bool) :
    QB Rp E (checkWaiting τ alive) :=
  checkWaitingN_q alive _ hS

/-- `committedHere` then `checkWaiting` from `σ1`, with the outputs `os` containing theirs. -/
theorem commit_chain_q {σ1 : RState C} (hS : QSt Rp E σ1) (x : InstId) (alive : Nat → Bool)
    {os : List (Out C)} (he : ∀ e, Out.ev e ∈ os → ∀ x k, e ≠ .waitingSent x k)
    (hos : ∀ o, o ∈ (committedHere σ1 x).2 ∨ o ∈ (checkWaiting (committedHere σ1 x).1 alive).2 →
      o ∈ os) :
    QB Rp E ((checkWaiting (committedHere σ1 x).1 alive).1, os) := by
  intro hE
  have hc := committedHere_q hS x (fun e h => hE e (hos _ (Or.inl h)))
  have hw := checkWaiting_q hc.1 alive (fun e h => hE e (hos _ (Or.inr h)))
  exact ⟨hw.1, fun y k h => absurd rfl (he _ h y k)⟩

theorem validateHere_q {τ : RState C} (hS : QSt Rp E τ) (x : InstId) (b : Int) (cmds : List C)
    (seq : Int) (deps : List Int) : QSt Rp E (validateHere τ x b cmds seq deps).1 := by
  unfold validateHere
  dsimp only
  exact ((hS.getOrDefault x).setInst_keep (Mono.getOrDefault_snd_eq τ x) _ (by rfl)
    |>.bumpCrt _ _).updateConflicts _ _ _

theorem wK_q {σ : RState C} (h : QSt Rp E σ) (x : InstId) (k : Int) : QSt Rp E (wK σ x k) := by
  unfold wK
  split
  · rename_i r hr
    split
    · exact h.setInst_keep hr _ rfl
    · exact h
  · exact h

theorem QB.mk {σ : RState C} {os : List (Out C)} (h : QSt Rp E σ) (hw : WO Rp os) :
    QB Rp E (σ, os) := fun _ => ⟨h, hw⟩

/-- The wait (l. 67-68): `waitingK`, `waitingRecoveries`, the Waitings, `checkWaiting`. -/
theorem wait_tail_q {σ : RState C} (alive : Nat → Bool) (x : InstId) (k : Int)
    (ws : List (Out C)) (l : List InstId) (hws : WO Rp ws) (hk : WQ Rp x k)
    (h : E (.waitingSent x k) → QSt Rp E σ) :
    QB Rp E ((checkWaiting { wK σ x k with waitingRecoveries := l } alive).1,
      [.ev (.waitingSent x k)] ++ ws ++
        (checkWaiting { wK σ x k with waitingRecoveries := l } alive).2) := by
  intro hE
  have h0 := h (hE _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _))))
  have hc := checkWaiting_q ((wK_q h0 x k).waitingRecoveries l) alive hE.right
  refine ⟨hc.1, WO.append (WO.append ?_ hws) hc.2⟩
  intro y k' hy
  simp only [List.mem_singleton, Out.ev.injEq, Ev.waitingSent.injEq] at hy
  obtain ⟨rfl, rfl⟩ := hy
  exact hk

theorem inQuorum_mem {lb : LbRec C} {q : Nat} (h : inQuorum lb q = true) :
    q ∈ (qOf lb).map (·.acceptorId) := by
  unfold inQuorum at h
  obtain ⟨e, he, hq⟩ := List.any_eq_true.mp h
  exact List.mem_map.mpr ⟨e, he, beq_iff_eq.mp hq⟩

theorem not_inQuorum {lb : LbRec C} {q : Nat} (h : ¬ inQuorum lb q = true) :
    q ∉ (qOf lb).map (·.acceptorId) := by
  intro hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  exact h (List.any_eq_true.mpr ⟨e, he, beq_self_eq_true _⟩)

theorem hValidateOK_q {τ : RState C} (hS : QSt Rp E τ) (alive : Nat → Bool) (m : ValidateOK) :
    QB Rp E (hValidateOK τ alive m) := by
  unfold hValidateOK
  dsimp only
  have h0 := hS.bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact QB.nil (recoveryLB_q h0 hr)
  · obtain ⟨he, r, hrr, hlb, -, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    split
    · exact QB.nil h0
    next hv =>
    have hval : lb.validating = true := by simpa using hv
    have hQ := h0 m.x r lb hrr hlb
    have hpf : lb.preparing = false := by
      cases hp : lb.preparing
      · rfl
      · have := (hQ.1 hp).1; rw [hval] at this; cases this
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hQ.2 (Or.inl hval)
    split
    · exact QB.nil h0
    next hq =>
    have hin : inQuorum lb m.acceptorId = true := by
      revert hq; cases inQuorum lb m.acceptorId <;> simp
    have hnc : m.acceptorId ∉ lb.validateOKs := by
      intro hmem
      apply hq
      simp only [Bool.or_eq_true, Bool.not_eq_true']
      exact Or.inr (List.elem_eq_true_of_mem hmem)
    have hG1 : G Rp E m.x { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv } := by
      refine ⟨g1, g2, g3, g4, g5, g6, g7, ?_, ?_, fun hw => ?_⟩
      · exact List.nodup_append.mpr ⟨g8, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
          fun a ha b hb hab => by
            simp only [List.mem_singleton] at hb; subst hb; subst hab; exact hnc ha⟩
      · intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact g9 a ha
        · simp only [List.mem_singleton] at ha; subst ha; exact inQuorum_mem hin
      · obtain ⟨a, b⟩ := g10 hw
        refine ⟨?_, b⟩
        simp only [List.length_append]; omega
    have hm := h0.modLb_at hrr hlb (fun _ => { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv })
      ⟨fun hp => (by rw [hpf] at hp; cases hp), fun _ => hG1⟩
    split
    · exact QB.nil hm
    next hlen =>
    have hm2 := hm.modLb_frame m.x (fun lb => { lb with validating := false })
      (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, fun h => (by cases h), id⟩)
    split
    · exact recoveryAccept_q hm2 alive m.x _ _ _ _
    split
    · exact recoveryAccept_q hm2 alive m.x _ _ _ _
    refine wait_tail_q alive m.x _ _ _ (fun _ _ h => by simp at h) hG1.wq (fun hEw => ?_)
    refine h0.modLb3 hrr hlb _ _ _ ⟨fun hp => (by simp only at hp; rw [hpf] at hp; cases hp), fun _ => ?_⟩
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, -⟩ := hG1
    exact ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, fun _ => ⟨Nat.le_of_not_lt hlen, hEw⟩⟩

/-- The Validate phase's core (l. 58). -/
theorem rfq_tail_q {σa : RState C} (alive : Nat → Bool) (x : InstId) (b : Int) (cmd : List C)
    (seq : Int) (deps : List Int) (sends : List (Out C)) (hs : WO Rp sends)
    (hS : E (.validated x b cmd seq deps (invalidating σa x cmd deps)) → QSt Rp E σa) :
    QB Rp E
      ((hValidateOK (validateHere σa x b cmd seq deps).1 alive
        (validateHere σa x b cmd seq deps).2.1).1,
      (validateHere σa x b cmd seq deps).2.2 ++ sends ++
        (hValidateOK (validateHere σa x b cmd seq deps).1 alive
          (validateHere σa x b cmd seq deps).2.1).2) := by
  intro hE
  have hv : E (.validated x b cmd seq deps (invalidating σa x cmd deps)) :=
    hE _ (List.mem_append_left _ (List.mem_append_left _ (by unfold validateHere; simp)))
  have h1 := validateHere_q (hS hv) x b cmd seq deps
  have h2 := hValidateOK_q h1 alive (validateHere σa x b cmd seq deps).2.1 hE.right
  refine ⟨h2.1, WO.append (WO.append ?_ hs) h2.2⟩
  intro y k hy
  unfold validateHere at hy
  simp at hy

/-- `recoverFromQuorum`'s precondition: its bookkeeping (just out of `preparing`) has `n - f`
RecoverOKs from distinct acceptors at its ballot. -/
def Pre (Rp : PrepareReply C → Prop) (x : InstId) (σ : RState C) : Prop :=
  ∀ r lb, σ.inst x = some r → r.lb = some lb →
    lb.preparing = false ∧ lb.validating = false ∧ lb.waiting = false ∧
    lb.qSize = slowQuorum ∧ lb.qSize ≤ lb.prepareReplies.length ∧
    QRep Rp x lb.lastTriedBallot (qOf lb)

theorem dam_false {Q : List (PrepareReply C)}
    (h1 : (Q.filter (fun e => abal e.vballot = Q.foldl (fun b e => max b (abal e.vballot)) 0)).find?
      (fun e => e.status ≥ stCOMMITTED) = none)
    (h2 : (Q.filter (fun e => abal e.vballot = Q.foldl (fun b e => max b (abal e.vballot)) 0)).find?
      (fun e => e.status = stACCEPTED) = none) : decidedAtMax Q = false := by
  unfold decidedAtMax bmaxOf
  rw [List.find?_eq_none] at h1 h2
  rw [List.any_eq_false]
  intro e he
  have a := h1 e he
  have b := h2 e he
  simp only [decide_eq_true_eq] at a b
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or]
  exact ⟨a, b⟩

theorem head?_cons {α : Type} {l : List α} {a : α} (h : l.head? = some a) : ∃ t, l = a :: t := by
  cases l with
  | nil => cases h
  | cons b t => simp only [List.head?_cons, Option.some.injEq] at h; subst h; exact ⟨t, rfl⟩

theorem qlb_new {x : InstId} {lb0 : LbRec C} {ch : PrepareReply C} (hp : lb0.preparing = false)
    (hw : lb0.waiting = false) (p4 : lb0.qSize = slowQuorum)
    (p5 : lb0.qSize ≤ lb0.prepareReplies.length) (p6 : QRep Rp x lb0.lastTriedBallot (qOf lb0))
    (hdam : decidedAtMax (qOf lb0) = false) (hxq : x.q ∉ (qOf lb0).map (·.acceptorId))
    (hch : (rset (qOf lb0)).head? = some ch) (hlen : ¬ (rset (qOf lb0)).length < lb0.qSize - eR)
    (hv : ∃ inv, E (.validated x lb0.lastTriedBallot ch.command ch.seq ch.deps inv)) :
    QLb Rp E x { lb0 with rmax := (rset (qOf lb0)).length, cmds := some ch.command, seq := ch.seq, deps := ch.deps, validating := true, validateOKs := [], inv := [] } := by
  obtain ⟨t, ht⟩ := head?_cons hch
  refine ⟨fun h => (by simp only at h; rw [hp] at h; cases h), fun _ => ?_⟩
  exact ⟨p4, p5, p6, ⟨hdam, hxq⟩, rfl, (show lb0.qSize - eR ≤ (rset (qOf lb0)).length by omega), ⟨ch, t, ht, rfl, rfl, rfl, hv⟩,
    List.nodup_nil, fun a ha => (by cases ha), fun h => (by simp only at h; rw [hw] at h; cases h)⟩

theorem recoverFromQuorum_q {τ : RState C} (hS : QSt Rp E τ) {x : InstId} (hP : Pre Rp x τ)
    (alive : Nat → Bool) : QB Rp E (recoverFromQuorum τ alive x) := by
  unfold recoverFromQuorum
  rcases hl : (τ.inst x).bind (·.lb) with _ | lb0
  · exact QB.nil hS
  obtain ⟨r, hr, hrl⟩ := bind_lb_some hl
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hP r lb0 hr hrl
  dsimp only
  split
  · exact recoveryCommit_q hS alive x _ _ _
  next h1 =>
  split
  · exact recoveryAccept_q hS alive x _ _ _ _
  next h2 =>
  split
  · exact recoveryAccept_q hS alive x _ _ _ _
  next h3 =>
  split
  · exact recoveryAccept_q hS alive x _ _ _ _
  next ch hch =>
  split
  · exact recoveryAccept_q hS alive x _ _ _ _
  next h5 =>
  refine rfq_tail_q alive x _ _ _ _ _ (fun _ _ h => by simp at h) (fun hv => ?_)
  exact hS.modLb_at hr hrl _ (qlb_new p1 p3 p4 p5 p6 (dam_false h1 h2) (not_inQuorum h3) hch h5
    ⟨_, hv⟩)

theorem hPrepareReply_q {τ : RState C} (hS : QSt Rp E τ) (alive : Nat → Bool) (m : PrepareReply C)
    (hm : Rp m) (h2 : 2 ≤ slowQuorum)
    (hrep : ∀ r lb, τ.inst m.x = some r → r.lb = some lb →
      (lb.prepareReplies.map (·.acceptorId)).Nodup ∧
        ∀ e ∈ lb.prepareReplies, Rp e ∧ e.x = m.x ∧ e.ballot = lb.lastTriedBallot) :
    QB Rp E (hPrepareReply τ alive m) := by
  unfold hPrepareReply
  dsimp only
  have h0 := hS.bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact QB.nil (recoveryLB_q h0 hr)
  · obtain ⟨he, r, hrr, hlb, hb, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hQ := h0 m.x r lb hrr hlb
    have hrr' : τ.inst m.x = some r := by simpa using hrr
    obtain ⟨hnd, hpr⟩ := hrep r lb hrr' hlb
    split
    · exact QB.nil h0
    split
    · exact QB.nil h0
    next hany =>
    have hnew : m.acceptorId ∉ lb.prepareReplies.map (·.acceptorId) := by
      intro hmem
      obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
      exact hany (List.any_eq_true.mpr ⟨e, he, by simp [heq]⟩)
    -- the bookkeeping with `m` appended, when not preparing
    have happ : lb.preparing = false →
        QLb Rp E m.x { lb with prepareReplies := lb.prepareReplies ++ [m] } := by
      intro hpf
      refine ⟨fun h => (by simp only at h; rw [hpf] at h; cases h), fun hf => ?_⟩
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hQ.2 hf
      have hq : qOf { lb with prepareReplies := lb.prepareReplies ++ [m] } = qOf lb := by
        unfold qOf; exact List.take_append_of_le_length g2
      refine ⟨g1, ?_, by rw [hq]; exact g3, by rw [hq]; exact g4, by rw [hq]; exact g5, g6,
        by rw [hq]; exact g7, g8, by rw [hq]; exact g9, g10⟩
      simp only [List.length_append]; omega
    split
    · next hw =>
      have hpf : lb.preparing = false := by
        cases hp : lb.preparing
        · rfl
        · have := (hQ.1 hp).2.1; rw [hw] at this; cases this
      exact checkWaiting_q (h0.modLb_at hrr hlb _ (happ hpf)) alive
    split
    · next hc =>
      refine QB.nil (h0.modLb_at hrr hlb _ ?_)
      by_cases hp : lb.preparing = true
      · obtain ⟨a, b, -⟩ := hQ.1 hp
        refine ⟨fun _ => ⟨a, b, Or.inl ?_⟩, fun h => ?_⟩
        · simp only [hp, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hc; exact hc
        · simp only at h; rw [a, b] at h; simp at h
      · exact happ (by simpa using hp)
    next hc =>
    have hp : lb.preparing = true := by
      revert hc; cases lb.preparing <;> simp
    have hlen : ¬ (lb.prepareReplies ++ [m]).length < slowQuorum := by
      intro h; apply hc
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]; exact Or.inr h
    obtain ⟨hv, hw, hl⟩ := hQ.1 hp
    have hL : (lb.prepareReplies ++ [m]).length = slowQuorum := by
      simp only [List.length_append, List.length_singleton] at hlen ⊢; omega
    rw [modLb_modLb hrr hlb]
    refine QB.seq (recoverFromQuorum_q (h0.setInst_off _ _ (fun lb' h' => ?_)) (fun r1 lb1 h1 h1l => ?_)
      alive) (fun h => checkWaiting_q h alive)
    · simp only [Option.some.injEq] at h'; subst h'; exact ⟨rfl, hv, hw⟩
    · simp only [setInst_inst, upd_same, Option.some.injEq] at h1
      subst h1
      simp only [Option.some.injEq] at h1l
      subst h1l
      refine ⟨rfl, hv, hw, hL, Nat.le_refl _, ?_⟩
      have hq : qOf { { lb with prepareReplies := lb.prepareReplies ++ [m] } with preparing := false, qSize := (lb.prepareReplies ++ [m]).length } = lb.prepareReplies ++ [m] := by
        unfold qOf; exact List.take_length
      rw [hq]
      refine ⟨?_, fun e he => ?_⟩
      · rw [List.map_append]
        exact List.nodup_append.mpr ⟨hnd, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
          fun a ha b hb hab => by
            simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb; subst hb; subst hab
            exact hnew ha⟩
      · rcases List.mem_append.mp he with he | he
        · exact hpr e he
        · simp only [List.mem_singleton] at he; subst he; exact ⟨hm, rfl, hb.symm⟩

theorem hRecover_q {τ : RState C} (hS : QSt Rp E τ) (alive : Nat → Bool) (x : InstId) :
    QB Rp E (hRecover τ alive x) := by
  unfold hRecover
  have key : ∀ (τ0 : RState C) (r0 : InstRec C) (stop : Bool), QSt Rp E τ0 →
      QB Rp E (if stop = true then (τ0, ([] : List (Out C))) else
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
    · exact QB.nil h0
    · split
      · exact QB.nil h0
      · refine QB.mk (h0.setInst _ _ (fun lb' h' => ?_))
          (WO.append (wo_ev (fun _ _ h => by cases h)) (wo_sendAll _ _))
        simp only [Option.some.injEq] at h'; subst h'
        exact ⟨fun _ => ⟨rfl, rfl, Or.inr rfl⟩, fun h => by simp [lbDefault] at h⟩
  rcases hh : τ.inst x with _ | r0
  · exact key _ newInstanceDefault false
      (hS.setInst _ _ (fun lb h' => by simp [newInstanceDefault] at h'))
  · exact key _ _ _ hS

theorem startPhase1_q {σ : RState C} (h : QSt Rp E σ) (alive : Nat → Bool) (cmds : List C)
    (x : InstId) (props : List (Proposal C)) : QB Rp E (startPhase1 σ alive cmds x props) := by
  unfold startPhase1
  dsimp only
  exact QB.mk ((h.setInst_off _ _ (fun lb' h' => by
    simp only [Option.some.injEq] at h'; subst h'; exact ⟨rfl, rfl, rfl⟩)).updateConflicts _ _ _)
    (WO.append (wo_ev (fun _ _ h => by cases h)) (wo_sendAll _ _))

theorem hPropose_q {τ : RState C} (hS : QSt Rp E τ) (alive : Nat → Bool)
    (props : List (Proposal C)) : QB Rp E (hPropose τ alive props) := by
  unfold hPropose
  split
  · exact QB.nil hS
  · exact startPhase1_q (hS.crtSet _) alive _ _ _

theorem off_of_fl {τ : RState C} (hfl : One.Fl τ) {x : InstId} {r : InstRec C} {lb : LbRec C}
    (hr : τ.inst x = some r) (hl : r.lb = some lb) (hs : lb.status ≠ stNONE) :
    lb.preparing = false ∧ lb.validating = false ∧ lb.waiting = false := by
  have h : ¬ One.lbFlag lb := fun hf => hs (hfl x r lb hr hl hf)
  simp only [One.lbFlag, not_or, Bool.not_eq_true] at h
  exact h

theorem hPreAcceptReply_q {τ : RState C} (hS : QSt Rp E τ) (hfl : One.Fl τ) (alive : Nat → Bool)
    (m : PreAcceptReply) : QB Rp E (hPreAcceptReply τ alive m) := by
  unfold hPreAcceptReply
  split
  · exact QB.nil hS
  · rename_i r hr
    split
    · exact QB.nil hS
    · rename_i lb hlb
      have h0 := hS.bumpRecv m.ballot
      dsimp only
      split
      · exact QB.nil h0
      split
      · exact QB.nil h0
      split
      · exact QB.nil h0
      split
      · exact QB.nil h0
      split
      · exact QB.nil h0
      rename_i hg5
      have hoff := off_of_fl hfl hr hlb (fun h => hg5 (by rw [h]; decide))
      split
      · refine QB.seq (QB.seq (QB.seq (QB.mk (h0.setInst_off m.x _ (fun lb' h' => ?pafoff)) ?pawo)
          (fun h => committedHere_q h m.x)) (fun h => checkWaiting_q h alive))
          (fun h => QB.mk h (wo_sendAll _ _))
        case pafoff => simp only [Option.some.injEq] at h'; subst h'; exact hoff
        case pawo => intro _ _ hw; simp at hw
      split
      · exact QB.mk (h0.setInst_off _ _ (fun lb' h' => by
          simp only [Option.some.injEq] at h'; subst h'; exact hoff))
          (WO.append (wo_ev (fun _ _ h => by cases h)) (wo_sendAll _ _))
      · exact QB.nil (h0.setInst_off _ _ (fun lb' h' => by
          simp only [Option.some.injEq] at h'; subst h'; exact hoff))

theorem hAcceptReply_q {τ : RState C} (hS : QSt Rp E τ) (hfl : One.Fl τ) (alive : Nat → Bool)
    (m : AcceptReply) : QB Rp E (hAcceptReply τ alive m) := by
  unfold hAcceptReply
  split
  · exact QB.nil hS
  · rename_i r hr
    split
    · exact QB.nil hS
    · rename_i lb hlb
      have h0 := hS.bumpRecv m.ballot
      dsimp only
      split
      · exact QB.nil h0
      rename_i hg
      have hst : lb.status = stACCEPTED := by
        revert hg; unfold stACCEPTED stCOMMITTED; intro hg; omega
      have hoff := off_of_fl hfl hr hlb (by rw [hst]; decide)
      split
      · exact QB.nil h0
      split
      · exact QB.nil h0
      split
      · refine QB.seq (QB.seq (QB.seq (QB.mk (h0.setInst_off m.x _ (fun lb' h' => ?arfoff))
          (wo_ev (fun _ _ h => by cases h))) (fun h => committedHere_q h m.x))
          (fun h => QB.mk h (wo_sendAll _ _))) (fun h => checkWaiting_q h alive)
        case arfoff => simp only [Option.some.injEq] at h'; subst h'; exact hoff
      · exact QB.nil (h0.setInst_off _ _ (fun lb' h' => by
          simp only [Option.some.injEq] at h'; subst h'; exact hoff))

/-- What a delivered RecoverOK brings (from the invariants of the pre-state). -/
def PRok (Rp : PrepareReply C → Prop) (τ : RState C) (p : PrepareReply C) : Prop :=
  Rp p ∧ 2 ≤ slowQuorum ∧ ∀ r lb, τ.inst p.x = some r → r.lb = some lb →
    (lb.prepareReplies.map (·.acceptorId)).Nodup ∧
      ∀ e ∈ lb.prepareReplies, Rp e ∧ e.x = p.x ∧ e.ballot = lb.lastTriedBallot

theorem hMsg_q {τ : RState C} (hS : QSt Rp E τ) (hfl : One.Fl τ) (alive : Nat → Bool) (m : Msg C)
    (hpr : ∀ p, m = .prepareReply p → PRok Rp τ p) : QB Rp E (hMsg τ alive m) := by
  cases m with
  | prepareReply p =>
    obtain ⟨a, b, c⟩ := hpr p rfl
    exact hPrepareReply_q hS alive p a b c
  | preAcceptReply a => exact hPreAcceptReply_q hS hfl alive a
  | acceptReply a => exact hAcceptReply_q hS hfl alive a
  | validateOK a => exact hValidateOK_q hS alive a
  | prepare m =>
    unfold hMsg hPrepare; dsimp only; split
    · exact QB.nil (hS.bumpRecv _ |>.getOrDefault _)
    · refine QB.mk ((hS.bumpRecv _ |>.getOrDefault _).setInst_keep (Mono.getOrDefault_snd_eq _ _)
        _ (by rfl)) ?_
      intro _ _ h; simp at h
  | preAccept m =>
    unfold hMsg hPreAccept; dsimp only; split
    · exact QB.nil ((hS.bumpRecv _ |>.bumpCrt _ _).getOrDefault _)
    · refine QB.mk ((((hS.bumpRecv _ |>.bumpCrt _ _).getOrDefault _).setInst_keep
        (Mono.getOrDefault_snd_eq _ _) _ (by rfl)).updateConflicts _ _ _) ?_
      intro _ _ h; simp at h
  | accept m =>
    unfold hMsg hAccept; dsimp only; split
    · exact QB.nil ((hS.bumpRecv _ |>.bumpCrt _ _).getOrDefault _)
    · split
      · refine QB.mk ((hS.bumpRecv _ |>.bumpCrt _ _).getOrDefault _) ?_
        intro _ _ h; simp at h
      · refine QB.mk (((hS.bumpRecv _ |>.bumpCrt _ _).getOrDefault _ |>.setInst_keep
          (Mono.getOrDefault_snd_eq _ _) _ (by rfl)).updateConflicts _ _ _) ?_
        intro _ _ h; simp at h
  | commit m =>
    unfold hMsg hCommit; dsimp only; split
    · exact QB.nil ((hS.bumpCrt _ _ |>.bumpRecv _).getOrDefault _)
    · split
      · exact QB.nil ((hS.bumpCrt _ _ |>.bumpRecv _).getOrDefault _)
      · refine QB.seq (QB.seq (QB.mk (((hS.bumpCrt _ _ |>.bumpRecv _).getOrDefault _ |>.setInst_keep
          (Mono.getOrDefault_snd_eq _ _) _ (by rfl)).updateConflicts _ _ _)
            (wo_ev (fun _ _ h => by cases h))) (fun h => committedHere_q h _))
          (fun h => checkWaiting_q h alive)
  | validate m =>
    unfold hMsg hValidate; dsimp only; split
    · exact QB.nil (hS.bumpRecv _ |>.getOrDefault _)
    · refine QB.mk (validateHere_q (hS.bumpRecv _ |>.getOrDefault _) m.x m.ballot m.command m.seq
        m.deps) ?_
      intro _ _ h; unfold validateHere at h; simp at h
  | waiting m =>
    unfold hMsg hWaiting; dsimp only; split
    · exact QB.nil hS
    · refine checkWaiting_q ?_ alive
      split
      · exact (hS.getOrDefault _).setInst_keep (Mono.getOrDefault_snd_eq _ _) _ rfl
      · exact hS.getOrDefault _

/-! ## The system invariant -/

/-- **A-lb past l. 57** (the inductive part): every replica's bookkeepings are `QLb` (RecoverOKs
of the history, the replica's events), and every `waitingSent` is backed by a quorum reaching l. 57. -/
def QInv (S : Sys C) : Prop :=
  (∀ l, QSt (recReply S) (fun e => (l, e) ∈ S.evs) (S.rs l)) ∧
    ∀ p x k, (p, Ev.waitingSent x k) ∈ S.evs → WQ (recReply S) x k

theorem recReply_apply {S S1 : Sys C} (hevs : S1.evs = S.evs) (hsent : S1.sent = S.sent)
    (i : Nat) (σ : RState C) (os : List (Out C)) {m : PrepareReply C} (h : recReply S m) :
    recReply (S1.apply i σ os) m := by
  rcases h with ⟨fr, to, h⟩ | ⟨p, h⟩
  · exact Or.inl ⟨fr, to, One.apply_sent_mem.mpr (Or.inl (by rw [hsent]; exact h))⟩
  · exact Or.inr ⟨p, mem_apply_evs.mpr (Or.inl (by rw [hevs]; exact h))⟩

theorem QInv.apply {S S1 : Sys C} (hI : QInv S) (hevs : S1.evs = S.evs) (hsent : S1.sent = S.sent)
    (hrs : S1.rs = S.rs) (i : Nat) (σ : RState C) (os : List (Out C))
    (hk : QSt (recReply (S1.apply i σ os)) (fun e => (i, e) ∈ (S1.apply i σ os).evs) (S.rs i) →
      QB (recReply (S1.apply i σ os)) (fun e => (i, e) ∈ (S1.apply i σ os).evs) (σ, os)) :
    QInv (S1.apply i σ os) := by
  have hRm : ∀ m, recReply S m → recReply (S1.apply i σ os) m :=
    fun m h => recReply_apply hevs hsent i σ os h
  have hEm : ∀ l e, (l, e) ∈ S.evs → (l, e) ∈ (S1.apply i σ os).evs :=
    fun l e h => mem_apply_evs.mpr (Or.inl (by rw [hevs]; exact h))
  have hEO : EO (fun e => (i, e) ∈ (S1.apply i σ os).evs) os :=
    fun e h => mem_apply_evs.mpr (Or.inr ⟨rfl, h⟩)
  obtain ⟨hst, hwo⟩ := hk ((hI.1 i).mono hRm (hEm i)) hEO
  refine ⟨fun l => ?_, fun p x k h => ?_⟩
  · simp only [Sys.apply_rs, upd_apply]
    split
    · rename_i hli; subst hli; exact hst
    · rw [hrs]; exact (hI.1 l).mono hRm (hEm l)
  · rcases mem_apply_evs.mp h with h | ⟨-, ho⟩
    · rw [hevs] at h; exact (hI.2 p x k h).mono hRm
    · exact hwo x k ho

theorem qInv_step {S S' : Sys C} (hR : Reachable S) (hI : QInv S) (hs : Step S S') : QInv S' := by
  have hO := oneInv_reachable S hR
  have hfl : ∀ l, One.Fl (S.rs l) := fun l => (hO.st l).1
  have hRep := repInv_reachable S hR
  cases hs with
  | propose i alive props _ _ _ =>
    exact hI.apply rfl rfl rfl i _ _ (fun h => hPropose_q h alive props)
  | deliver fr to alive m rest hto hnet =>
    have hmem : (fr, to, m) ∈ S.sent :=
      (ballotInv_reachable S hR).net fr to m (by rw [hnet]; exact List.mem_cons_self ..)
    refine QInv.apply (S1 := { S with net := upd S.net fr (upd (S.net fr) to rest) }) hI rfl rfl rfl
      to _ _ (fun h => hMsg_q h (hfl to) alive m ?_)
    intro p hp
    subst hp
    refine ⟨Or.inl ⟨fr, to, One.apply_sent_mem.mpr (Or.inl hmem)⟩, ?_, fun r lb hr hl => ?_⟩
    · have h1 := (no_self_sends S hR fr to _ hmem).1
      have h2 := (LbQ.lowInv_reachable S hR).2 fr to _ hmem
      unfold slowQuorum; ep_n; omega
    · obtain ⟨a, b, -, -⟩ := hRep.st to p.x r lb hr hl
      refine ⟨b, fun e he => ?_⟩
      obtain ⟨e1, e2, e3⟩ := a e he
      refine ⟨?_, e1, e2⟩
      rcases e3 with ⟨-, h⟩ | h
      · exact Or.inr ⟨to, mem_apply_evs.mpr (Or.inl h)⟩
      · exact Or.inl ⟨_, _, One.apply_sent_mem.mpr (Or.inl h)⟩
  | lose fr to m rest _ => exact hI
  | recover i alive x _ _ _ =>
    exact hI.apply rfl rfl rfl i _ _ (fun h => hRecover_q h alive x)
  | beLeader i _ =>
    refine ⟨fun l => ?_, hI.2⟩
    by_cases h : l = i
    · subst h; simp only [upd_same]; exact (hI.1 l).of_inst rfl
    · simp only [upd_other _ _ _ _ h]; exact hI.1 l

theorem qInv_init (t : Bool) : QInv (Sys.init (C := C) t) :=
  ⟨fun l x r lb h => by simp [Sys.init, RState.init] at h, fun p x k h => by simp [Sys.init] at h⟩

/-- Every reachable system satisfies `QInv`. -/
theorem qInv_reachable : ∀ S : Sys C, Reachable S → QInv S :=
  reachable_induction _ qInv_init (fun _ _ hR hI hs => qInv_step hR hI hs)

/-- A duplicate-free list of `|A|` members of `A` is all of `A`. -/
theorem all_of_nodup {A V : List Nat} (hV : V.Nodup) (hsub : ∀ a ∈ V, a ∈ A)
    (hlen : A.length ≤ V.length) : ∀ a ∈ A, a ∈ V := by
  intro a ha
  refine Classical.byContradiction (fun hn => ?_)
  have hs : V ⊆ A.erase a := fun v hv => by
    have hva : v ≠ a := fun h => hn (h ▸ hv)
    exact (List.mem_erase_of_ne hva).mpr (hsub v hv)
  have := hV.length_le_of_subset hs
  rw [List.length_erase_of_mem ha] at this
  have : 0 < A.length := List.length_pos_of_mem ha
  omega

end LbQ2

open LbQ2 in
/-- **A-lb past l. 57** (§11.2): a bookkeeping `lb` of `x` at `l` that is validating or waiting,
with `β = lb.lastTriedBallot` and `Q` its first `qSize` RecoverOKs: `qSize = n - f`; `Q` is a
recovery quorum for `x` at `β` reaching l. 57; `rmax = |rset Q| ≥ qSize - e`; the bookkeeping's
value is the head of `rset Q`, which `l` validated at `β`; its `validateOKs` are distinct acceptors
of `Q`; once `waiting`, every acceptor of `Q` is among them and `l` logged `waitingSent x rmax`; and
no value is slowChosen for `x` below `β`. -/
theorem lbQ_reachable (S : Sys C) (hR : Reachable S) (l : Nat) (x : InstId) (r : InstRec C)
    (lb : LbRec C) (hr : (S.rs l).inst x = some r) (hl : r.lb = some lb)
    (hf : lb.validating = true ∨ lb.waiting = true) :
    lb.qSize = slowQuorum ∧
    recQuorum S (lb.prepareReplies.take lb.qSize) x lb.lastTriedBallot ∧
    reaches57 (lb.prepareReplies.take lb.qSize) x ∧
    lb.rmax = (rset (lb.prepareReplies.take lb.qSize)).length ∧ lb.qSize - eR ≤ lb.rmax ∧
    (∃ ch rest, rset (lb.prepareReplies.take lb.qSize) = ch :: rest ∧ lb.cmds = some ch.command ∧
      lb.seq = ch.seq ∧ lb.deps = ch.deps ∧
      ∃ inv, evAt S l (.validated x lb.lastTriedBallot ch.command ch.seq ch.deps inv)) ∧
    lb.validateOKs.Nodup ∧
    (∀ a ∈ lb.validateOKs, a ∈ (lb.prepareReplies.take lb.qSize).map (·.acceptorId)) ∧
    (lb.waiting = true → (∀ a ∈ (lb.prepareReplies.take lb.qSize).map (·.acceptorId),
      a ∈ lb.validateOKs) ∧ evAt S l (.waitingSent x (lb.rmax : Int))) ∧
    ∀ b v, b < lb.lastTriedBallot → ¬ slowChosen S x b v := by
  obtain ⟨g1, g2, ⟨g3a, g3b⟩, g4, g5, g6, g7, g8, g9, g10⟩ :=
    ((qInv_reachable S hR).1 l x r lb hr hl).2 hf
  have hQ : recQuorum S (lb.prepareReplies.take lb.qSize) x lb.lastTriedBallot :=
    ⟨by rw [List.length_take]; omega, g3a, g3b⟩
  refine ⟨g1, hQ, g4, g5, g6, g7, g8, g9, fun hw => ?_,
    fun b v hb => noSlowBelow_reachable S hR _ x _ hQ g4 b v hb⟩
  obtain ⟨a, b⟩ := g10 hw
  refine ⟨all_of_nodup g8 g9 ?_, b⟩
  rw [List.length_map, List.length_take]; omega

open LbQ2 in
/-- Every `waitingSent x k` event stands on a recovery quorum for `x` reaching l. 57 whose `rset`
has `k` members (what Lemma 12 counts). -/
theorem waitingQ_reachable (S : Sys C) (hR : Reachable S) (p : Nat) (x : InstId) (k : Int)
    (h : evAt S p (.waitingSent x k)) :
    ∃ Q b, recQuorum S Q x b ∧ reaches57 Q x ∧ k = ((rset Q).length : Int) := by
  obtain ⟨Q, b, h1, ⟨h2, h3⟩, h4, h5⟩ := (qInv_reachable S hR).2 p x k h
  exact ⟨Q, b, ⟨h1, h2, h3⟩, h4, h5⟩

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

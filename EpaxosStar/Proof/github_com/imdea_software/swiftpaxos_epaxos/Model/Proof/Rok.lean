/-
**RecoverOK soundness**, A-rok 1-4 (notes/epaxos-optimized-quorum-plan.md §11.2; A-rok 5 is
`Valid.lean`'s `rok5`): for a RecoverOK `m` of `p` (sent, or `p`'s own `selfReply`) for `x` at ballot
`b = m.ballot`,
1. `m.status ≥ ACCEPTED` ⇒ the Accept/Commit of `m`'s value at `m.vballot` was issued;
2. `p` accepted or committed `x` at `w < b` ⇒ `m.status ≥ ACCEPTED ∧ w ≤ m.vballot`;
3. `p` pre-accepted `x` with `(c, s, d, v)` ⇒ `m.status ≥ PREACCEPTED`, and below ACCEPTED `m`
   reports `c`, `v`'s attributes and `(s, d)`;
4. `isPreAccepted m.status` ⇒ `p` pre-accepted `x` with `m`'s payload and attributes.

`p` answers (`hPrepare`, `hRecover`) only when its promise rises to `b ≥ n`, reporting its record of
`x`; afterwards no event of `p` about `x` can be at a ballot `< b`: a pre-accept needs an initial
promise, an acceptance or commit is at a ballot at least the promise, except `hAcceptReply`'s commit
at `vbal`, which is the decided value it reported or at least `b` (`rep` below). Item 1 is
`stateRecorded` at the reply's time; 3-4 the record's own pre-accept (`RRec`'s third part) with
`initUnique` (`validateHere` rewrites the payload of a pre-accepted record with the same triple) and
`preAcceptOnce`.

The handlers are proved in the style of `Bal.lean` (state relation `VRel`, `liveAt` threaded to
`recoveryAccept`/`recoveryCommit`); outputs judged against the block's input (`LowOut`) and its final
state (`DvOut`).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Unique

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

/-! ## Vocabulary -/

/-- The instance and ballot of an acceptance or commit event. -/
def Ev.decAt : Ev C → Option (InstId × Int)
  | .accepted x b _ => some (x, b)
  | .committed x b _ => some (x, b)
  | _ => none

def Out.decAt : Out C → Option (InstId × Int)
  | .ev e => e.decAt
  | _ => none

/-- The instance of a pre-accept event. -/
def Out.paAt : Out C → Option InstId
  | .ev (.preAccepted x ..) => some x
  | _ => none

/-- A record's facts: `vbal ≤ bal`; a decided bookkeeping only on a decided record; a pre-accepted
record is backed by its replica's pre-accept (in `E`) reporting its `seq` and `deps`. -/
def RRec (E : Ev C → Prop) (x : InstId) (r : InstRec C) : Prop :=
  r.vbal ≤ r.bal ∧
  (∀ lb, r.lb = some lb → stACCEPTED ≤ lb.status → stACCEPTED ≤ r.status) ∧
  (isPreAccepted r.status = true → ∃ b c s d, E (.preAccepted x b c s d ⟨c, r.seq, r.deps⟩))

def RSt (E : Ev C → Prop) (σ : RState C) : Prop := ∀ x r, σ.inst x = some r → RRec E x r

/-- A record `r0` becomes `r`: `bal`, `vbal` and decidedness only rise, and either `vbal` and
decidedness are kept or `vbal` reaches `r0`'s promise. -/
def VR (r0 r : InstRec C) : Prop :=
  r0.bal ≤ r.bal ∧ r0.vbal ≤ r.vbal ∧ (stACCEPTED ≤ r0.status → stACCEPTED ≤ r.status) ∧
  ((r.vbal = r0.vbal ∧ (stACCEPTED ≤ r.status → stACCEPTED ≤ r0.status)) ∨ r0.bal ≤ r.vbal)

def VRel (τ σ : RState C) : Prop := ∀ x r0, τ.inst x = some r0 → ∃ r, σ.inst x = some r ∧ VR r0 r

/-- An output's acceptance or commit is at a ballot at least the input's promise, or at the
input's decided `vbal`; its pre-accept meets an initial promise. -/
def LowOut (τ : RState C) (o : Out C) : Prop :=
  (∀ x w, o.decAt = some (x, w) → ∀ r0, τ.inst x = some r0 →
    r0.bal ≤ w ∨ (w = r0.vbal ∧ stACCEPTED ≤ r0.status)) ∧
  (∀ x, o.paAt = some x → ∀ r0, τ.inst x = some r0 → r0.bal < nR)

/-- An output's acceptance or commit is held decided in `σ` at a `vbal` at least its ballot. -/
def DvOut (σ : RState C) (o : Out C) : Prop :=
  ∀ x w, o.decAt = some (x, w) → ∃ r, σ.inst x = some r ∧ stACCEPTED ≤ r.status ∧ w ≤ r.vbal

def OutR (τ σ : RState C) (o : Out C) : Prop := LowOut τ o ∧ DvOut σ o ∧ NoRok o

/-- No acceptance, commit, pre-accept or RecoverOK. -/
def Triv (o : Out C) : Prop := o.decAt = none ∧ o.paAt = none ∧ NoRok o

/-- `E` with the events of `os`. -/
def Eo (E : Ev C → Prop) (os : List (Out C)) : Ev C → Prop := fun e => E e ∨ Out.ev e ∈ os

def QK (E : Ev C → Prop) (τ σ : RState C) : Prop := RSt E σ ∧ VRel τ σ

def QKP (E : Ev C → Prop) (τ : RState C) (p : RState C × List (Out C)) : Prop :=
  RSt (Eo E p.2) p.1 ∧ VRel τ p.1 ∧ ∀ o ∈ p.2, OutR τ p.1 o

/-! ## Basics -/

theorem VR.refl (r : InstRec C) : VR r r :=
  ⟨Int.le_refl _, Int.le_refl _, id, Or.inl ⟨rfl, id⟩⟩

theorem VR.trans {r0 r1 r2 : InstRec C} (h1 : VR r0 r1) (h2 : VR r1 r2) : VR r0 r2 := by
  obtain ⟨a1, b1, c1, d1⟩ := h1
  obtain ⟨a2, b2, c2, d2⟩ := h2
  refine ⟨Int.le_trans a1 a2, Int.le_trans b1 b2, fun h => c2 (c1 h), ?_⟩
  rcases d2 with ⟨e2, f2⟩ | e2
  · rcases d1 with ⟨e1, f1⟩ | e1
    · exact Or.inl ⟨e2.trans e1, fun h => f1 (f2 h)⟩
    · exact Or.inr (by rw [e2]; exact e1)
  · exact Or.inr (Int.le_trans a1 e2)

theorem VRel.refl (σ : RState C) : VRel σ σ := fun _ r h => ⟨r, h, VR.refl r⟩

theorem VRel.trans {τ σ υ : RState C} (h : VRel τ σ) (h' : VRel σ υ) : VRel τ υ := by
  intro x r0 h0
  obtain ⟨r1, h1, v1⟩ := h x r0 h0
  obtain ⟨r2, h2, v2⟩ := h' x r1 h1
  exact ⟨r2, h2, v1.trans v2⟩

theorem RRec.mono {E E' : Ev C → Prop} (hE : ∀ e, E e → E' e) {x : InstId} {r : InstRec C}
    (h : RRec E x r) : RRec E' x r :=
  ⟨h.1, h.2.1, fun hp => by obtain ⟨b, c, s, d, he⟩ := h.2.2 hp; exact ⟨b, c, s, d, hE _ he⟩⟩

theorem RSt.mono {E E' : Ev C → Prop} (hE : ∀ e, E e → E' e) {σ : RState C} (h : RSt E σ) :
    RSt E' σ := fun x r hr => (h x r hr).mono hE

theorem RSt.eo {E : Ev C → Prop} {σ : RState C} (h : RSt E σ) (os : List (Out C)) :
    RSt (Eo E os) σ := h.mono (fun _ he => Or.inl he)

theorem LowOut.back {τ σ : RState C} (h : VRel τ σ) {o : Out C} (ho : LowOut σ o) : LowOut τ o := by
  refine ⟨fun x w hw r0 h0 => ?_, fun x hx r0 h0 => ?_⟩
  · obtain ⟨r1, h1, a, -, -, d⟩ := h x r0 h0
    rcases ho.1 x w hw r1 h1 with e | ⟨e, f⟩
    · exact Or.inl (Int.le_trans a e)
    · rcases d with ⟨g, k⟩ | g
      · exact Or.inr ⟨e.trans g, k f⟩
      · exact Or.inl (by rw [e]; exact g)
  · obtain ⟨r1, h1, a, -⟩ := h x r0 h0
    have := ho.2 x hx r1 h1; omega

theorem DvOut.fwd {σ υ : RState C} (h : VRel σ υ) {o : Out C} (ho : DvOut σ o) : DvOut υ o := by
  intro x w hw
  obtain ⟨r, hr, hs, hv⟩ := ho x w hw
  obtain ⟨r', hr', -, b, c, -⟩ := h x r hr
  exact ⟨r', hr', c hs, Int.le_trans hv b⟩

theorem Triv.outR {τ σ : RState C} {o : Out C} (h : Triv o) : OutR τ σ o :=
  ⟨⟨fun x w hw => (by rw [h.1] at hw; cases hw), fun x hx => (by rw [h.2.1] at hx; cases hx)⟩,
   fun x w hw => (by rw [h.1] at hw; cases hw), h.2.2⟩

theorem triv_send {q : Nat} {m : Msg C} (hm : ∀ e, m ≠ .prepareReply e) : Triv (.send q m) :=
  ⟨rfl, rfl, noRok_send hm⟩

theorem triv_sendAll {to : List Nat} {m : Msg C} (hm : ∀ e, m ≠ .prepareReply e) :
    ∀ o ∈ sendAll to m, Triv o := by
  intro o ho
  obtain ⟨q, _, rfl⟩ := mem_sendAll.mp ho
  exact triv_send hm

theorem triv_rep (p : Proposal C) : Triv (.repropose p) := ⟨rfl, rfl, noRok_rep p⟩

theorem triv_map_rep (ps : List (Proposal C)) : ∀ o ∈ ps.map Out.repropose, Triv o := by
  intro o ho; simp only [List.mem_map] at ho; obtain ⟨p, _, rfl⟩ := ho; exact triv_rep p

theorem triv_fast (x : InstId) (v : Val C) : Triv (.ev (.fastCommit x v)) :=
  ⟨rfl, rfl, noRok_ev (fun _ h => by cases h)⟩
theorem triv_recAcc (x : InstId) (b : Int) (v : Val C) : Triv (.ev (.recAccept x b v)) :=
  ⟨rfl, rfl, noRok_ev (fun _ h => by cases h)⟩
theorem triv_val (x : InstId) (b : Int) (c : List C) (s : Int) (d : List Int)
    (inv : List (Nat × Nat × Nat)) : Triv (.ev (.validated x b c s d inv)) :=
  ⟨rfl, rfl, noRok_ev (fun _ h => by cases h)⟩
theorem triv_wait (x : InstId) (k : Int) : Triv (.ev (Ev.waitingSent (C := C) x k)) :=
  ⟨rfl, rfl, noRok_ev (fun _ h => by cases h)⟩

theorem outR_acc {τ σ : RState C} {x : InstId} {w : Int} {v : Val C}
    (hlow : ∀ r0, τ.inst x = some r0 → r0.bal ≤ w ∨ (w = r0.vbal ∧ stACCEPTED ≤ r0.status))
    (hdv : ∃ r, σ.inst x = some r ∧ stACCEPTED ≤ r.status ∧ w ≤ r.vbal) :
    OutR τ σ (.ev (.accepted x w v)) := by
  refine ⟨⟨fun x' w' hw => ?_, fun x' hx => by cases hx⟩, fun x' w' hw => ?_,
    noRok_ev (fun _ h => by cases h)⟩
  · simp only [Out.decAt, Ev.decAt, Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw; exact hlow
  · simp only [Out.decAt, Ev.decAt, Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw; exact hdv

theorem outR_com {τ σ : RState C} {x : InstId} {w : Int} {v : Val C}
    (hlow : ∀ r0, τ.inst x = some r0 → r0.bal ≤ w ∨ (w = r0.vbal ∧ stACCEPTED ≤ r0.status))
    (hdv : ∃ r, σ.inst x = some r ∧ stACCEPTED ≤ r.status ∧ w ≤ r.vbal) :
    OutR τ σ (.ev (.committed x w v)) := by
  refine ⟨⟨fun x' w' hw => ?_, fun x' hx => by cases hx⟩, fun x' w' hw => ?_,
    noRok_ev (fun _ h => by cases h)⟩
  · simp only [Out.decAt, Ev.decAt, Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw; exact hlow
  · simp only [Out.decAt, Ev.decAt, Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw; exact hdv

theorem np_of_dec {s : Nat} (h : stACCEPTED ≤ s) : isPreAccepted s = false := by
  unfold isPreAccepted stACCEPTED stPREACCEPTED stPREACCEPTED_EQ at *
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; omega

theorem rrec_default (E : Ev C → Prop) (x : InstId) : RRec E x (newInstanceDefault : InstRec C) :=
  ⟨Int.le_refl _, fun lb h => by simp [newInstanceDefault] at h,
   fun h => by simp [newInstanceDefault, isPreAccepted, stNONE, stPREACCEPTED, stPREACCEPTED_EQ] at h⟩

/-- A record of a decided write at its own promise, raised from `r1`'s. -/
theorem rrec_dec {E : Ev C → Prop} {x : InstId} {r : InstRec C} (hv : r.vbal = r.bal)
    (hs : stACCEPTED ≤ r.status) : RRec E x r :=
  ⟨by omega, fun _ _ _ => hs, fun hp => by rw [np_of_dec hs] at hp; cases hp⟩

theorem vr_dec {E : Ev C → Prop} {x : InstId} {r1 r : InstRec C} (h1 : RRec E x r1) (hv : r.vbal = r.bal) (hb : r1.bal ≤ r.bal)
    (hs : stACCEPTED ≤ r.status) : VR r1 r :=
  ⟨hb, by have := h1.1; omega, fun _ => hs, Or.inr (by omega)⟩

/-- A record with `r1`'s ballots, status, attributes and bookkeeping status. -/
theorem rrec_keep {E : Ev C → Prop} {x : InstId} {r1 r : InstRec C} (h : RRec E x r1)
    (hb : r.bal = r1.bal) (hv : r.vbal = r1.vbal) (hs : r.status = r1.status) (hseq : r.seq = r1.seq)
    (hdeps : r.deps = r1.deps)
    (hl : ∀ lb, r.lb = some lb → ∃ lb0, r1.lb = some lb0 ∧ lb0.status = lb.status) : RRec E x r := by
  refine ⟨by rw [hb, hv]; exact h.1, fun lb hlb hls => ?_, fun hp => ?_⟩
  · obtain ⟨lb0, h0, he⟩ := hl lb hlb
    rw [hs]; exact h.2.1 lb0 h0 (he ▸ hls)
  · rw [hs] at hp; rw [hseq, hdeps]; exact h.2.2 hp

theorem vr_keep {r1 r : InstRec C} (hb : r.bal = r1.bal) (hv : r.vbal = r1.vbal)
    (hs : r.status = r1.status) : VR r1 r :=
  ⟨by omega, by omega, fun h => by rw [hs]; exact h, Or.inl ⟨hv, fun h => by rw [← hs]; exact h⟩⟩

theorem lb_same {r1 r : InstRec C} (h : r.lb = r1.lb) :
    ∀ lb, r.lb = some lb → ∃ lb0, r1.lb = some lb0 ∧ lb0.status = lb.status :=
  fun lb hl => ⟨lb, h ▸ hl, rfl⟩

theorem lb_with {r1 : InstRec C} {lb0 lb' : LbRec C} (h0 : r1.lb = some lb0)
    (hs : lb'.status = lb0.status) :
    ∀ lb, (some lb' : Option (LbRec C)) = some lb → ∃ l0, r1.lb = some l0 ∧ l0.status = lb.status := by
  intro lb hl
  simp only [Option.some.injEq] at hl; subst hl
  exact ⟨lb0, h0, hs.symm⟩

/-! ## The state relation -/

namespace QK

variable {E : Ev C → Prop} {τ σ υ : RState C}

theorem refl (h : RSt E σ) : QK E σ σ := ⟨h, VRel.refl σ⟩

theorem of_inst (h : QK E τ σ) {σ' : RState C} (hi : σ'.inst = σ.inst) : QK E τ σ' := by
  refine ⟨fun x r hr => ?_, fun x r0 h0 => ?_⟩
  · rw [hi] at hr; exact h.1 x r hr
  · obtain ⟨r, hr, v⟩ := h.2 x r0 h0; exact ⟨r, by rw [hi]; exact hr, v⟩

theorem bumpRecv (h : QK E τ σ) (b : Int) : QK E τ (σ.bumpRecv b) := h.of_inst (by simp)
theorem bumpCrt (h : QK E τ σ) (q : Nat) (n : Int) : QK E τ (σ.bumpCrt q n) := h.of_inst (by simp)
theorem updateConflicts (h : QK E τ σ) (cmds : List C) (x : InstId) (seq : Int) :
    QK E τ (model.updateConflicts σ cmds x seq) := h.of_inst rfl
theorem waitingRecoveries (h : QK E τ σ) (l : List InstId) :
    QK E τ { σ with waitingRecoveries := l } := h.of_inst rfl
theorem crtSet (h : QK E τ σ) (f : Nat → Int) : QK E τ { σ with crtInstance := f } := h.of_inst rfl

theorem trans (h : QK E τ σ) (h' : QK E σ υ) : QK E τ υ := ⟨h'.1, h.2.trans h'.2⟩

theorem setInst (h : QK E τ σ) (x : InstId) (r : InstRec C) (hr : RRec E x r)
    (hv : ∀ r1, σ.inst x = some r1 → VR r1 r) : QK E τ (σ.setInst x r) := by
  refine ⟨fun y r' hy => ?_, fun y r0 h0 => ?_⟩
  · simp only [setInst_inst, upd_apply] at hy
    split at hy
    · rename_i hyx; subst hyx; cases hy; exact hr
    · exact h.1 y r' hy
  · obtain ⟨r1, h1, v1⟩ := h.2 y r0 h0
    by_cases he : y = x
    · subst he; exact ⟨r, by simp, v1.trans (hv r1 h1)⟩
    · exact ⟨r1, by simp [upd_other _ _ _ _ he, h1], v1⟩

theorem setInst_keep (h : QK E τ σ) {x : InstId} {r1 : InstRec C} (hx : σ.inst x = some r1)
    (r : InstRec C) (hb : r.bal = r1.bal) (hv : r.vbal = r1.vbal) (hs : r.status = r1.status)
    (hseq : r.seq = r1.seq) (hdeps : r.deps = r1.deps)
    (hl : ∀ lb, r.lb = some lb → ∃ lb0, r1.lb = some lb0 ∧ lb0.status = lb.status) :
    QK E τ (σ.setInst x r) :=
  h.setInst x r (rrec_keep (h.1 x r1 hx) hb hv hs hseq hdeps hl)
    (fun r2 h2 => by rw [hx] at h2; cases h2; exact vr_keep hb hv hs)

theorem setInst_dec (h : QK E τ σ) {x : InstId} {r1 : InstRec C} (hx : σ.inst x = some r1)
    (r : InstRec C) (hv : r.vbal = r.bal) (hb : r1.bal ≤ r.bal) (hs : stACCEPTED ≤ r.status) :
    QK E τ (σ.setInst x r) :=
  h.setInst x r (rrec_dec hv hs)
    (fun r2 h2 => by rw [hx] at h2; cases h2; exact vr_dec (h.1 x r1 hx) hv hb hs)

theorem getOrDefault (h : QK E τ σ) (x : InstId) : QK E τ (model.getOrDefault σ x).1 := by
  unfold model.getOrDefault
  split
  · exact h
  · rename_i hn
    exact h.setInst _ _ (rrec_default E x) (fun r1 h1 => by rw [hn] at h1; cases h1)

theorem modLb (h : QK E τ σ) (x : InstId) (f : LbRec C → LbRec C) (hf : BK.LbFix σ x f) :
    QK E τ (model.modLb σ x f) := by
  unfold model.modLb
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      exact h.setInst_keep hr _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
        (lb_with hlb (hf r lb hr hlb).2.2)
    · exact h
  · exact h

theorem wKk (h : QK E τ σ) (x : InstId) (k : Int) : QK E τ (wK σ x k) := by
  unfold wK
  split
  · rename_i r hr
    split
    · exact h.setInst_keep hr _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (lb_same (by rfl))
    · exact h
  · exact h

end QK

namespace QKP

variable {E : Ev C → Prop} {τ σ : RState C}

theorem mk {os : List (Out C)} (h : QK (Eo E os) τ σ) (ho : ∀ o ∈ os, OutR τ σ o) :
    QKP E τ (σ, os) := ⟨h.1, h.2, ho⟩

theorem ofRK {os : List (Out C)} (h : QK E τ σ) (ho : ∀ o ∈ os, Triv o) : QKP E τ (σ, os) :=
  ⟨h.1.eo os, h.2, fun o h' => (ho o h').outR⟩

theorem nil (h : QK E τ σ) : QKP E τ (σ, []) := ofRK h (fun _ h => by cases h)

theorem of (h : VRel τ σ) {p : RState C × List (Out C)} (hk : QKP E σ p) : QKP E τ p :=
  ⟨hk.1, h.trans hk.2.1, fun o ho => ⟨LowOut.back h (hk.2.2 o ho).1, (hk.2.2 o ho).2⟩⟩

theorem seq {σ1 σ2 : RState C} {o1 o2 : List (Out C)} (h1 : QKP E τ (σ1, o1))
    (h2 : QKP (Eo E o1) σ1 (σ2, o2)) : QKP E τ (σ2, o1 ++ o2) := by
  refine ⟨h2.1.mono (fun e he => ?_), h1.2.1.trans h2.2.1, fun o ho => ?_⟩
  · rcases he with (he | he) | he
    · exact Or.inl he
    · exact Or.inr (List.mem_append_left _ he)
    · exact Or.inr (List.mem_append_right _ he)
  · rcases List.mem_append.mp ho with ho | ho
    · exact ⟨(h1.2.2 o ho).1, DvOut.fwd h2.2.1 (h1.2.2 o ho).2.1, (h1.2.2 o ho).2.2⟩
    · exact ⟨LowOut.back h1.2.1 (h2.2.2 o ho).1, (h2.2.2 o ho).2⟩

/-- A state change after the outputs. -/
theorem then_ {σ1 σ2 : RState C} {os : List (Out C)} (h1 : QKP E τ (σ1, os))
    (h2 : QK (Eo E os) σ1 σ2) : QKP E τ (σ2, os) :=
  ⟨h2.1, h1.2.1.trans h2.2, fun o ho =>
    ⟨(h1.2.2 o ho).1, DvOut.fwd h2.2 (h1.2.2 o ho).2.1, (h1.2.2 o ho).2.2⟩⟩

theorem app {os l : List (Out C)} (h : QKP E τ (σ, os)) (hl : ∀ o ∈ l, Triv o) :
    QKP E τ (σ, os ++ l) := by
  have := seq h (ofRK (QK.refl h.1) hl)
  exact ⟨this.1, by simpa using this.2.1, this.2.2⟩

theorem pre {l os : List (Out C)} (hl : ∀ o ∈ l, Triv o) (h : QKP E τ (σ, os)) :
    QKP E τ (σ, l ++ os) := by
  refine ⟨h.1.mono (fun e he => ?_), h.2.1, fun o ho => ?_⟩
  · rcases he with he | he
    · exact Or.inl he
    · exact Or.inr (List.mem_append_right _ he)
  · rcases List.mem_append.mp ho with ho | ho
    · exact (hl o ho).outR
    · exact h.2.2 o ho

end QKP

/-! ## The building blocks -/

section Blocks

variable {E : Ev C → Prop}

theorem committedHere_qk {τ : RState C} (hR : RSt E τ) (x : InstId) :
    QKP E τ (committedHere τ x) := by
  unfold committedHere
  repeat' split
  all_goals first
    | exact QKP.nil (QK.refl hR)
    | skip
  rename_i r hr _ _ lb hlb _ ps _
  exact QKP.ofRK ((QK.refl hR).setInst_keep hr _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
    (lb_with hlb (by rfl))) (triv_map_rep ps)

theorem recoveryAccept_qk {τ : RState C} (hR : RSt E τ) (alive : Nat → Bool) (x : InstId)
    (hl : liveAt τ x) (cmds : List C) (seq : Int) (deps : List Int) (fv : Bool) :
    QKP E τ (recoveryAccept τ alive x cmds seq deps fv) := by
  unfold recoveryAccept
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      have hle := hl r lb hr hlb
      dsimp only
      refine QKP.mk ((((QK.refl (hR.eo _)).setInst_dec hr _ ?hv hle ?hs).bumpCrt
        x.q x.i).updateConflicts cmds x seq) (fun o ho => ?_)
      case hv => rfl
      case hs => simp [stACCEPTED]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with (ho | ho) | ho
      · subst ho
        exact outR_acc (fun r0 h0 => by rw [hr] at h0; cases h0; exact Or.inl hle)
          ⟨_, ucb_setInst_self .., by simp [stACCEPTED], Int.le_refl _⟩
      · split at ho
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; subst ho
          exact (triv_recAcc _ _ _).outR
        · cases ho
      · unfold bcastAcceptOf at ho
        exact (triv_sendAll (fun _ h => by cases h) o ho).outR
    · exact QKP.nil (QK.refl hR)
  · exact QKP.nil (QK.refl hR)

/-- `committedHere` after a commit's write, then the commit's broadcast. -/
theorem rc_tail_qk {τ σ1 : RState C} {o : Out C} (h1 : QKP E τ (σ1, [o])) (x : InstId)
    (l : List (Out C)) (hl : ∀ o ∈ l, Triv o) :
    QKP E τ ((committedHere σ1 x).1, [o] ++ (committedHere σ1 x).2 ++ l) :=
  (h1.seq (committedHere_qk h1.1 x)).app hl

theorem recoveryCommit_qk {τ : RState C} (hR : RSt E τ) (alive : Nat → Bool) (x : InstId)
    (hl : liveAt τ x) (cmds : List C) (seq : Int) (deps : List Int) :
    QKP E τ (recoveryCommit τ alive x cmds seq deps) := by
  unfold recoveryCommit
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      have hle := hl r lb hr hlb
      dsimp only
      refine rc_tail_qk (QKP.mk ((((QK.refl (hR.eo _)).setInst_dec hr _ ?hv hle ?hs).bumpCrt
        x.q x.i).updateConflicts cmds x seq) (fun o ho => ?_)) x _
        (triv_sendAll (fun _ h => by cases h))
      case hv => rfl
      case hs => simp [stACCEPTED, stCOMMITTED]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; subst ho
      exact outR_com (fun r0 h0 => by rw [hr] at h0; cases h0; exact Or.inl hle)
        ⟨_, ucb_setInst_self .., by simp [stACCEPTED, stCOMMITTED], Int.le_refl _⟩
    · exact QKP.nil (QK.refl hR)
  · exact QKP.nil (QK.refl hR)

theorem endWait_qk {τ : RState C} (hR : RSt E τ) (alive : Nat → Bool) (x : InstId)
    (hl : liveAt τ x) {p : RState C × List (Out C)} (he : endWait τ alive x = some p) :
    QKP E τ p := by
  unfold endWait at he
  dsimp only at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (injection he with he; subst he
       first | exact recoveryCommit_qk hR alive x hl .. | exact recoveryAccept_qk hR alive x hl ..)

theorem recoveryLB_qk {τ τ' : RState C} (hR : RSt E τ) {x : InstId} {b : Int}
    {o : Option (LbRec C)} (hh : recoveryLB τ x b = (τ', o)) : QK E τ τ' := by
  rcases o with _ | lb
  · rcases recoveryLB_none hh with h | ⟨r, lb, hr, hlb, h⟩
    · rw [h]; exact QK.refl hR
    · rw [h]
      exact (QK.refl hR).setInst_keep hr _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
        (lb_with hlb (by rfl))
  · rw [(recoveryLB_some hh).1]; exact QK.refl hR

theorem checkWaitingPass_qk {τ : RState C} (hR : RSt E τ) (alive : Nat → Bool) :
    QKP E τ ((checkWaitingPass τ alive).1, (checkWaitingPass τ alive).2.1) := by
  unfold checkWaitingPass
  dsimp only
  have key := foldl_inv
    (fun acc : RState C × List (Out C) × List InstId × Bool => QKP E τ (acc.1, acc.2.1))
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
    τ.waitingRecoveries (τ, [], [], false) (QKP.nil (QK.refl hR)) ?_
  · exact key.then_ ((QK.refl key.1).waitingRecoveries _)
  · intro acc iid _ hacc
    rcases acc with ⟨σ1, outs, still, pr⟩
    dsimp only at hacc ⊢
    split
    · exact hacc
    · split
      · exact hacc
      · rcases hr : recoveryLB σ1 iid _ with ⟨σ2, _ | lb⟩
        · dsimp only
          exact hacc.then_ (recoveryLB_qk hacc.1 hr)
        · dsimp only
          have hlv := liveAt_of_recoveryLB hr
          have he2 := (recoveryLB_some hr).1
          subst he2
          rcases he : endWait σ2 alive iid with _ | ⟨σ3, o⟩
          · exact hacc
          · dsimp only
            have hk := QKP.seq hacc (endWait_qk hacc.1 alive iid hlv he)
            exact hk.then_ ((QK.refl hk.1).modLb iid (fun lb => { lb with waiting := false })
              (LbFix.flags (fun _ => ⟨rfl, rfl, rfl⟩)))

theorem checkWaitingN_qk (alive : Nat → Bool) (k : Nat) {τ : RState C} (hR : RSt E τ) :
    QKP E τ (checkWaitingN alive k τ) := by
  induction k generalizing E τ with
  | zero => exact QKP.nil (QK.refl hR)
  | succ k ih =>
    unfold checkWaitingN
    dsimp only
    split
    · exact QKP.seq (checkWaitingPass_qk hR alive) (ih (checkWaitingPass_qk hR alive).1)
    · have := checkWaitingPass_qk hR alive
      simpa using this

theorem checkWaiting_qk {τ : RState C} (hR : RSt E τ) (alive : Nat → Bool) :
    QKP E τ (checkWaiting τ alive) :=
  checkWaitingN_qk alive _ hR

/-- A commit's tail: `committedHere`, then `checkWaiting`. -/
theorem commit_chain_qk {τ σ1 : RState C} {o : Out C} (h1 : QKP E τ (σ1, [o])) (x : InstId)
    (alive : Nat → Bool) :
    QKP E τ ((checkWaiting (committedHere σ1 x).1 alive).1,
      [o] ++ (committedHere σ1 x).2 ++ (checkWaiting (committedHere σ1 x).1 alive).2) := by
  have h2 := h1.seq (committedHere_qk h1.1 x)
  exact h2.seq (checkWaiting_qk h2.1 alive)

theorem validateHere_qk {τ : RState C} (hR : RSt E τ) (x : InstId) (b : Int) (cmds : List C)
    (seq : Int) (deps : List Int) :
    QK E τ (validateHere τ x b cmds seq deps).1 ∧
      ∀ o ∈ (validateHere τ x b cmds seq deps).2.2, Triv o := by
  unfold validateHere
  dsimp only
  have h1 := (QK.refl hR).getOrDefault x
  have h2 := Mono.getOrDefault_snd_eq τ x
  refine ⟨((h1.setInst_keep h2 _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
    (lb_same (by rfl))).bumpCrt _ _).updateConflicts _ _ _, ?_⟩
  intro o ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  subst ho; exact triv_val _ _ _ _ _ _

end Blocks

/-! ## The handlers -/

section Handlers

variable {E : Ev C → Prop}

theorem QK.eo {τ σ : RState C} (h : QK E τ σ) (os : List (Out C)) : QK (Eo E os) τ σ :=
  ⟨h.1.eo os, h.2⟩

theorem triv_bcastCommit (σ : RState C) (alive : Nat → Bool) (x : InstId) (lb : LbRec C) :
    ∀ o ∈ bcastCommitOf σ alive x lb, Triv o := by
  unfold bcastCommitOf; exact triv_sendAll (fun _ h => by cases h)

theorem triv_bcastAccept (σ : RState C) (alive : Nat → Bool) (x : InstId) (lb : LbRec C) :
    ∀ o ∈ bcastAcceptOf σ alive x lb, Triv o := by
  unfold bcastAcceptOf; exact triv_sendAll (fun _ h => by cases h)

/-- A commit's tail with a broadcast: `committedHere`, `checkWaiting`, then the broadcast. -/
theorem cw_tail_qk {τ σ1 : RState C} {os : List (Out C)} (h1 : QKP E τ (σ1, os)) (x : InstId)
    (alive : Nat → Bool) (l : List (Out C)) (hl : ∀ o ∈ l, Triv o) :
    QKP E τ ((checkWaiting (committedHere σ1 x).1 alive).1,
      os ++ (committedHere σ1 x).2 ++ (checkWaiting (committedHere σ1 x).1 alive).2 ++ l) := by
  have h2 := h1.seq (committedHere_qk h1.1 x)
  exact (h2.seq (checkWaiting_qk h2.1 alive)).app hl

/-- `hAcceptReply`'s tail: `committedHere`, the broadcast, `checkWaiting`. -/
theorem ar_tail_qk {τ σ1 : RState C} {os : List (Out C)} (h1 : QKP E τ (σ1, os)) (x : InstId)
    (alive : Nat → Bool) (l : List (Out C)) (hl : ∀ o ∈ l, Triv o) :
    QKP E τ ((checkWaiting (committedHere σ1 x).1 alive).1,
      os ++ (committedHere σ1 x).2 ++ l ++ (checkWaiting (committedHere σ1 x).1 alive).2) := by
  have h2 := (h1.seq (committedHere_qk h1.1 x)).app hl
  exact h2.seq (checkWaiting_qk h2.1 alive)

theorem rrec_decided {x : InstId} {r : InstRec C} (hv : r.vbal ≤ r.bal)
    (hs : stACCEPTED ≤ r.status) : RRec E x r :=
  ⟨hv, fun _ _ _ => hs, fun hp => by rw [np_of_dec hs] at hp; cases hp⟩

theorem hValidate_qk {τ : RState C} (hR : RSt E τ) (m : Accept C) : QKP E τ (hValidate τ m) := by
  unfold hValidate
  dsimp only
  have h0 := ((QK.refl hR).bumpRecv m.ballot).getOrDefault m.x
  split
  · exact QKP.nil h0
  · have hv := validateHere_qk h0.1 m.x m.ballot m.command m.seq m.deps
    refine QKP.ofRK (h0.trans hv.1) (fun o ho => ?_)
    rcases List.mem_append.mp ho with ho | ho
    · exact hv.2 o ho
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho; exact triv_send (fun _ h => by cases h)

theorem hWaiting_qk {τ : RState C} (hR : RSt E τ) (alive : Nat → Bool) (m : Waiting) :
    QKP E τ (hWaiting τ alive m) := by
  unfold hWaiting
  dsimp only
  split
  · exact QKP.nil (QK.refl hR)
  · have h1 := (QK.refl hR).getOrDefault m.x
    have h2 := Mono.getOrDefault_snd_eq τ m.x
    have h3 : QK E τ (if m.k > (getOrDefault τ m.x).2.waitingK then
        (getOrDefault τ m.x).1.setInst m.x { (getOrDefault τ m.x).2 with waitingK := m.k }
        else (getOrDefault τ m.x).1) := by
      split
      · exact h1.setInst_keep h2 _ rfl rfl rfl rfl rfl (lb_same rfl)
      · exact h1
    exact QKP.of h3.2 (checkWaiting_qk h3.1 alive)

theorem hCommit_qk {τ : RState C} (hR : RSt E τ) (alive : Nat → Bool) (m : Accept C) :
    QKP E τ (hCommit τ alive m) := by
  unfold hCommit
  dsimp only
  have h0 := (((QK.refl hR).bumpCrt m.x.q m.x.i).bumpRecv m.ballot).getOrDefault m.x
  have h2 := Mono.getOrDefault_snd_eq ((τ.bumpCrt m.x.q m.x.i).bumpRecv m.ballot) m.x
  have hτ : ∀ r0, τ.inst m.x = some r0 →
      (getOrDefault ((τ.bumpCrt m.x.q m.x.i).bumpRecv m.ballot) m.x).2 = r0 :=
    fun r0 h => getOrDefault_snd_of (by simp [h])
  split
  · exact QKP.nil h0
  · split
    · exact QKP.nil h0
    · rename_i hge
      refine commit_chain_qk (QKP.mk (((h0.eo _).setInst_dec h2 _ ?hv ?hb ?hs).updateConflicts
        _ _ _) (fun o ho => ?_)) m.x alive
      case hv => rfl
      case hb => dsimp only; omega
      case hs => simp [stACCEPTED, stCOMMITTED]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; subst ho
      exact outR_com (fun r0 h0' => Or.inl (by rw [← hτ r0 h0']; omega))
        ⟨_, updateConflicts_setInst_self .., by simp [stACCEPTED, stCOMMITTED], Int.le_refl _⟩

theorem hAccept_qk {τ : RState C} (hR : RSt E τ) (m : Accept C) : QKP E τ (hAccept τ m) := by
  unfold hAccept
  dsimp only
  have h0 := (((QK.refl hR).bumpRecv m.ballot).bumpCrt m.x.q m.x.i).getOrDefault m.x
  have h2 := Mono.getOrDefault_snd_eq ((τ.bumpRecv m.ballot).bumpCrt m.x.q m.x.i) m.x
  have hτ : ∀ r0, τ.inst m.x = some r0 →
      (getOrDefault ((τ.bumpRecv m.ballot).bumpCrt m.x.q m.x.i) m.x).2 = r0 :=
    fun r0 h => getOrDefault_snd_of (by simp [h])
  split
  · exact QKP.nil h0
  · rename_i hge
    split
    · refine QKP.ofRK h0 (fun o ho => ?_)
      simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho; exact triv_send (fun _ h => by cases h)
    · refine QKP.mk (((h0.eo _).setInst_dec h2 _ ?hv ?hb ?hs).updateConflicts _ _ _)
        (fun o ho => ?_)
      case hv => rfl
      case hb => dsimp only; omega
      case hs => simp [stACCEPTED]
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at ho
      rcases ho with rfl | rfl
      · exact outR_acc (fun r0 h0' => Or.inl (by rw [← hτ r0 h0']; omega))
          ⟨_, updateConflicts_setInst_self .., by simp [stACCEPTED], Int.le_refl _⟩
      · exact (triv_send (fun _ h => by cases h)).outR

theorem hAcceptReply_qk {τ : RState C} (hR : RSt E τ) (alive : Nat → Bool) (m : AcceptReply) :
    QKP E τ (hAcceptReply τ alive m) := by
  unfold hAcceptReply
  split
  · exact QKP.nil (QK.refl hR)
  · rename_i r hr
    split
    · exact QKP.nil (QK.refl hR)
    · rename_i lb hlb
      have h0 := (QK.refl hR).bumpRecv m.ballot
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have hr0 := hR m.x r hr
      dsimp only
      split
      · exact QKP.nil h0
      rename_i hc1
      split
      · exact QKP.nil h0
      split
      · exact QKP.nil h0
      split
      · simp only [not_or, ne_eq, Decidable.not_not] at hc1
        have hacc : stACCEPTED ≤ r.status := hr0.2.1 lb hlb (Nat.le_of_eq hc1.1.symm)
        refine ar_tail_qk (QKP.mk ((h0.eo _).setInst m.x _ (rrec_decided ?hv ?hs)
          (fun r1 h1 => ?hvr)) (fun o ho => ?_)) m.x alive _ (triv_bcastCommit _ _ _ _)
        case hv => exact hr0.1
        case hs => simp [stACCEPTED, stCOMMITTED]
        case hvr =>
          rw [hr'] at h1; cases h1
          exact ⟨Int.le_refl _, Int.le_refl _, fun _ => by simp [stACCEPTED, stCOMMITTED],
            Or.inl ⟨rfl, fun _ => hacc⟩⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; subst ho
        exact outR_com (fun r0 h0' => by rw [hr] at h0'; cases h0'; exact Or.inr ⟨rfl, hacc⟩)
          ⟨_, setInst_inst_self .., by simp [stACCEPTED, stCOMMITTED], Int.le_refl _⟩
      · exact QKP.nil (h0.setInst_keep hr' _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
          (lb_with hlb (by rfl)))

theorem hPreAcceptReply_qk {τ : RState C} (hR : RSt E τ) (alive : Nat → Bool)
    (m : PreAcceptReply) : QKP E τ (hPreAcceptReply τ alive m) := by
  unfold hPreAcceptReply
  split
  · exact QKP.nil (QK.refl hR)
  · rename_i r hr
    split
    · exact QKP.nil (QK.refl hR)
    · rename_i lb hlb
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have h0 := (QK.refl hR).bumpRecv m.ballot
      dsimp only
      split
      · exact QKP.nil h0
      split
      · exact QKP.nil h0
      split
      · exact QKP.nil h0
      rename_i hc3
      simp only [not_or, ne_eq, Decidable.not_not] at hc3
      have hbal := hc3.1
      split
      · exact QKP.nil h0
      split
      · exact QKP.nil h0
      split
      · refine cw_tail_qk (QKP.mk ((h0.eo _).setInst_dec hr' _ ?hv ?hb ?hs) (fun o ho => ?_))
          m.x alive _ (triv_bcastCommit _ _ _ _)
        case hv => dsimp only; omega
        case hb => dsimp only; omega
        case hs => simp [stACCEPTED, stCOMMITTED]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl
        · exact outR_com (fun r0 h0' => by rw [hr] at h0'; cases h0'; exact Or.inl (by omega))
            ⟨_, setInst_inst_self .., by simp [stACCEPTED, stCOMMITTED], by dsimp only; omega⟩
        · exact (triv_fast _ _).outR
      split
      · refine QKP.app (QKP.mk ((h0.eo _).setInst_dec hr' _ ?hv ?hb ?hs) (fun o ho => ?_))
          (triv_bcastAccept _ _ _ _)
        case hv => dsimp only; omega
        case hb => dsimp only; omega
        case hs => simp [stACCEPTED]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; subst ho
        exact outR_acc (fun r0 h0' => by rw [hr] at h0'; cases h0'; exact Or.inl (by omega))
          ⟨_, setInst_inst_self .., by simp [stACCEPTED], by dsimp only; omega⟩
      · exact QKP.nil (h0.setInst_keep hr' _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
          (lb_with hlb (by rfl)))

/-- `hValidateOK`'s wait (l. 67-68). -/
theorem wait_tail_qk {σ : RState C} (hS : RSt E σ) (x : InstId) (k : Int)
    (alive : Nat → Bool) (e : Ev C) (he : Triv (.ev e)) :
    QKP E σ ((checkWaiting { wK σ x k with waitingRecoveries := (wK σ x k).waitingRecoveries ++ [x] }
        alive).1,
      [.ev e] ++ ((List.range nR).filter (· ≠ (wK σ x k).id)).map
        (fun q => Out.send q (.waiting ⟨x, k⟩)) ++
      (checkWaiting { wK σ x k with waitingRecoveries := (wK σ x k).waitingRecoveries ++ [x] }
        alive).2) := by
  have h1 := ((QK.refl hS).wKk x k).waitingRecoveries ((wK σ x k).waitingRecoveries ++ [x])
  refine QKP.pre (fun o ho => ?_) (QKP.of h1.2 (checkWaiting_qk h1.1 alive))
  rcases List.mem_append.mp ho with ho | ho
  · simp only [List.mem_singleton] at ho; subst ho; exact he
  · simp only [List.mem_map] at ho; obtain ⟨q, _, rfl⟩ := ho
    exact triv_send (fun _ h => by cases h)

theorem hValidateOK_qk {τ : RState C} (hR : RSt E τ) (alive : Nat → Bool) (m : ValidateOK) :
    QKP E τ (hValidateOK τ alive m) := by
  unfold hValidateOK
  dsimp only
  have h0 := (QK.refl hR).bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact QKP.nil (h0.trans (recoveryLB_qk h0.1 hr))
  · have hlv := liveAt_of_recoveryLB hr
    obtain ⟨he, r, hrr, hlb, -, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hf1 : BK.LbFix (τ.bumpRecv m.ballot) m.x (fun _ => { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv }) :=
      LbFix.const hrr hlb rfl rfl rfl
    have hm := h0.modLb m.x _ hf1
    have hlv1 := liveAt_modLb hlv hf1
    split
    · exact QKP.nil h0
    split
    · exact QKP.nil h0
    split
    · exact QKP.nil hm
    have hf2 : ∀ σ : RState C, BK.LbFix σ m.x (fun lb => { lb with validating := false }) :=
      fun _ => LbFix.flags (fun _ => ⟨rfl, rfl, rfl⟩)
    have hm2 := hm.modLb m.x _ (hf2 _)
    have hlv2 := liveAt_modLb hlv1 (hf2 _)
    split
    · exact QKP.of hm2.2 (recoveryAccept_qk hm2.1 alive m.x hlv2 _ _ _ _)
    split
    · exact QKP.of hm2.2 (recoveryAccept_qk hm2.1 alive m.x hlv2 _ _ _ _)
    have hm3 := hm2.modLb m.x (fun lb => { lb with waiting := true })
      (LbFix.flags (fun _ => ⟨rfl, rfl, rfl⟩))
    exact QKP.of hm3.2 (wait_tail_qk hm3.1 m.x _ alive _ (triv_wait _ _))

theorem rfq_val_core_qk {τ σa : RState C} (hS : QK E τ σa) (alive : Nat → Bool) (x : InstId)
    (b : Int) (cmd : List C) (seq : Int) (deps : List Int) (sends : List (Out C))
    (hs : ∀ o ∈ sends, Triv o) :
    QKP E τ ((hValidateOK (validateHere σa x b cmd seq deps).1 alive
        (validateHere σa x b cmd seq deps).2.1).1,
      (validateHere σa x b cmd seq deps).2.2 ++ sends ++
        (hValidateOK (validateHere σa x b cmd seq deps).1 alive
          (validateHere σa x b cmd seq deps).2.1).2) := by
  have hv := validateHere_qk hS.1 x b cmd seq deps
  have h1 : QKP E σa ((validateHere σa x b cmd seq deps).1,
      (validateHere σa x b cmd seq deps).2.2 ++ sends) :=
    QKP.ofRK hv.1 (fun o ho => (List.mem_append.mp ho).elim (hv.2 o) (hs o))
  exact QKP.of hS.2 (h1.seq (hValidateOK_qk h1.1 alive _))

theorem recoverFromQuorum_qk {τ : RState C} (hR : RSt E τ) (alive : Nat → Bool) (x : InstId)
    (hl : liveAt τ x) : QKP E τ (recoverFromQuorum τ alive x) := by
  unfold recoverFromQuorum
  split
  · exact QKP.nil (QK.refl hR)
  · rename_i lb hlb
    obtain ⟨r, hr, hrl⟩ := bind_lb_some hlb
    dsimp only
    split
    · exact recoveryCommit_qk hR alive x hl ..
    split
    · exact recoveryAccept_qk hR alive x hl ..
    split
    · exact recoveryAccept_qk hR alive x hl ..
    split
    · exact recoveryAccept_qk hR alive x hl ..
    split
    · exact recoveryAccept_qk hR alive x hl ..
    refine rfq_val_core_qk ((QK.refl hR).modLb x _ ?hf) alive x _ _ _ _ _ ?hs
    case hf => exact LbFix.const hr hrl (by rfl) (by rfl) (by rfl)
    case hs =>
      intro o ho; simp only [List.mem_map] at ho; obtain ⟨e, _, rfl⟩ := ho
      exact triv_send (fun _ h => by cases h)

theorem hPrepareReply_qk {τ : RState C} (hR : RSt E τ) (alive : Nat → Bool)
    (m : PrepareReply C) : QKP E τ (hPrepareReply τ alive m) := by
  unfold hPrepareReply
  dsimp only
  have h0 := (QK.refl hR).bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact QKP.nil (h0.trans (recoveryLB_qk h0.1 hr))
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
    · exact QKP.nil h0
    split
    · exact QKP.nil h0
    split
    · exact QKP.of hm.2 (checkWaiting_qk hm.1 alive)
    split
    · exact QKP.nil hm
    have hf2 : ∀ σ : RState C, BK.LbFix σ m.x
        (fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length }) :=
      fun _ => LbFix.flags (fun _ => ⟨rfl, rfl, rfl⟩)
    have hm2 := hm.modLb m.x _ (hf2 _)
    have hlv2 := liveAt_modLb hlv1 (hf2 _)
    have hq := QKP.of hm2.2 (recoverFromQuorum_qk hm2.1 alive m.x hlv2)
    exact QKP.seq hq (checkWaiting_qk hq.1 alive)

theorem hPreAccept_qk {τ : RState C} (hR : RSt E τ) (hB : BalSt τ) (m : PreAccept C) :
    QKP E τ (hPreAccept τ m) := by
  unfold hPreAccept
  dsimp only
  have h0 := (((QK.refl hR).bumpRecv m.ballot).bumpCrt m.x.q m.x.i).getOrDefault m.x
  have h2 := Mono.getOrDefault_snd_eq ((τ.bumpRecv m.ballot).bumpCrt m.x.q m.x.i) m.x
  have hb0 := (((BK.refl hB).bumpRecv m.ballot).bumpCrt m.x.q m.x.i).getOrDefault m.x
  have hc := getOrDefault_cases ((τ.bumpRecv m.ballot).bumpCrt m.x.q m.x.i) m.x
  simp only [bumpCrt_inst, bumpRecv_inst] at hc
  split
  · exact QKP.nil h0
  · rename_i hcond
    simp only [not_or, Bool.not_eq_false, ne_eq, Classical.not_not] at hcond
    have hb : m.ballot = (m.x.q : Int) := by
      have := hcond.1; simpa [isInitialBallot] using this
    have hini : (getOrDefault ((τ.bumpRecv m.ballot).bumpCrt m.x.q m.x.i) m.x).2.bal < nR := by
      have := hcond.2.1; simpa [isInitial] using this
    have hr0 := hb0.1 _ _ h2
    have hm1 : (getOrDefault ((τ.bumpRecv m.ballot).bumpCrt m.x.q m.x.i) m.x).2.bal = -1 := by
      rcases hr0.2.2 hcond.2.2 with h' | h'
      · exact h'
      · omega
    have hrr := h0.1 _ _ h2
    refine QKP.mk (QK.updateConflicts ((h0.eo _).setInst m.x _ ⟨?pv1, ?pl1, ?pp1⟩ (fun r1 h1 => ?vr))
      _ _ _) (fun o ho => ?_)
    case pv1 => exact Int.le_refl _
    case pl1 =>
      intro lb hl hs
      have := hrr.2.1 lb hl hs
      rw [hcond.2.2] at this; simp [stACCEPTED, stNONE] at this
    case pp1 =>
      intro _
      exact ⟨_, _, _, _, Or.inr (List.mem_cons_self ..)⟩
    case vr =>
      rw [h2] at h1; cases h1
      have := hrr.1
      refine ⟨by dsimp only; omega, by dsimp only; omega, fun hs => ?_, Or.inr (by dsimp only; omega)⟩
      rw [hcond.2.2] at hs; simp [stACCEPTED, stNONE] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · refine ⟨⟨fun x w hw => (by simp [Out.decAt, Ev.decAt] at hw), fun x hx r0 h0' => ?_⟩,
        fun x w hw => (by simp [Out.decAt, Ev.decAt] at hw), noRok_ev (fun _ h => by cases h)⟩
      simp only [Out.paAt, Option.some.injEq] at hx; subst hx
      rcases hc with h | ⟨h, -⟩
      · rw [h] at h0'; cases h0'; exact hini
      · rw [h] at h0'; cases h0'
    · exact (triv_send (fun _ h => by cases h)).outR

theorem hPropose_qk {τ : RState C} (hR : RSt E τ) (alive : Nat → Bool) (props : List (Proposal C))
    (hlow : -1 ≤ τ.crtInstance τ.id)
    (hfr : ∀ i : Nat, (i : Int) > τ.crtInstance τ.id → τ.inst ⟨τ.id, i⟩ = none) :
    QKP E τ (hPropose τ alive props) := by
  unfold hPropose
  split
  · exact QKP.nil (QK.refl hR)
  · unfold startPhase1
    dsimp only
    have h1 : τ.inst ⟨τ.id, (τ.crtInstance τ.id + 1).toNat⟩ = none :=
      hfr _ (by rw [Int.toNat_of_nonneg (by omega)]; omega)
    refine QKP.mk (QK.updateConflicts (QK.setInst ((QK.refl (hR.eo _)).crtSet _) _ _ ⟨?pv1, ?pl1, ?pp1⟩
      (fun r1 h1' => ?vr)) _ _ _) (fun o ho => ?_)
    case pv1 => exact Int.le_refl _
    case pl1 =>
      intro lb hl hs
      simp only [Option.some.injEq] at hl; subst hl
      simp [stACCEPTED, stPREACCEPTED] at hs
    case pp1 =>
      intro _
      exact ⟨_, _, _, _, Or.inr (List.mem_cons_self ..)⟩
    case vr => simp [h1] at h1'
    simp only [List.cons_append, List.nil_append, List.mem_cons] at ho
    rcases ho with rfl | ho
    · refine ⟨⟨fun x w hw => (by simp [Out.decAt, Ev.decAt] at hw), fun x hx r0 h0' => ?_⟩,
        fun x w hw => (by simp [Out.decAt, Ev.decAt] at hw), noRok_ev (fun _ h => by cases h)⟩
      simp only [Out.paAt, Option.some.injEq] at hx; subst hx
      simp [h1] at h0'
    · exact (triv_sendAll (fun _ h => by cases h) o ho).outR

theorem hMsg_qk {τ : RState C} (hR : RSt E τ) (hB : BalSt τ) (alive : Nat → Bool) (m : Msg C)
    (hp : ∀ pm, m ≠ .prepare pm) : QKP E τ (hMsg τ alive m) := by
  cases m with
  | prepare pm => exact absurd rfl (hp pm)
  | prepareReply m => exact hPrepareReply_qk hR alive m
  | preAccept m => exact hPreAccept_qk hR hB m
  | preAcceptReply m => exact hPreAcceptReply_qk hR alive m
  | accept m => exact hAccept_qk hR m
  | acceptReply m => exact hAcceptReply_qk hR alive m
  | commit m => exact hCommit_qk hR alive m
  | validate m => exact hValidate_qk hR m
  | validateOK m => exact hValidateOK_qk hR alive m
  | waiting m => exact hWaiting_qk hR alive m

end Handlers

/-! ## The promises: `hPrepare`, `hRecover` -/

section Promises

variable {E : Ev C → Prop}

/-- A reply's fields: the record `r` of `x` with its promise raised to `b`. -/
def RepOf (r : InstRec C) (x : InstId) (b : Int) (e : PrepareReply C) : Prop :=
  e.x = x ∧ e.ballot = b ∧ e.vballot = r.vbal ∧ e.status = r.status ∧ e.command = r.cmds.getD [] ∧
  e.seq = r.seq ∧ e.deps = r.deps ∧ e.initSeq = r.initSeq ∧ e.initDeps = r.initDeps.getD []

theorem repOf_recoverOK (σ : RState C) (r : InstRec C) (x : InstId) (b : Int) :
    RepOf r x b (recoverOK σ { r with bal := b } x) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A new RecoverOK from `τ`: its sender, a recovery ballot above the record's promise, the
record's fields, and the record in `σ` promised the ballot with the same `vbal` and status. -/
def NewSt (τ σ : RState C) (e : PrepareReply C) : Prop :=
  e.acceptorId = τ.id ∧ (nR : Int) ≤ e.ballot ∧
  ∃ r, (τ.inst e.x = some r ∨ (τ.inst e.x = none ∧ r = newInstanceDefault)) ∧ r.bal < e.ballot ∧
    RepOf r e.x e.ballot e ∧
    ∃ r', σ.inst e.x = some r' ∧ r'.bal = e.ballot ∧ r'.vbal = r.vbal ∧ r'.status = r.status

def RepOut (o : Out C) (e : PrepareReply C) : Prop :=
  (∃ q, o = .send q (.prepareReply e)) ∨ o = .ev (.selfReply e)

theorem norep {o : Out C} (h : NoRok o) (m : PrepareReply C) : ¬ RepOut o m := by
  rintro (⟨q, rfl⟩ | rfl)
  · exact h.1 q m rfl
  · exact h.2 m rfl

def QKQ (E : Ev C → Prop) (τ : RState C) (p : RState C × List (Out C)) : Prop :=
  QK E τ p.1 ∧ ∀ o ∈ p.2, o.decAt = none ∧ o.paAt = none ∧ ∀ e, RepOut o e → NewSt τ p.1 e

theorem hPrepare_qkq {τ : RState C} (hR : RSt E τ) (m : Prepare) (hm : (nR : Int) ≤ m.ballot) :
    QKQ E τ (hPrepare τ m) := by
  unfold hPrepare
  dsimp only
  have h0 := ((QK.refl hR).bumpRecv m.ballot).getOrDefault m.x
  have h2 := Mono.getOrDefault_snd_eq (τ.bumpRecv m.ballot) m.x
  have hc := getOrDefault_cases (τ.bumpRecv m.ballot) m.x
  simp only [bumpRecv_inst] at hc
  split
  · exact ⟨h0, fun _ h => by cases h⟩
  · rename_i hlt
    have hrr := h0.1 _ _ h2
    refine ⟨h0.setInst m.x _ ?hrec (fun r1 h1 => ?hvr), fun o ho => ?_⟩
    case hrec =>
      refine ⟨?_, hrr.2.1, hrr.2.2⟩
      dsimp only; have := hrr.1; omega
    case hvr =>
      rw [h2] at h1; cases h1
      exact ⟨by dsimp only; omega, Int.le_refl _, id, Or.inl ⟨rfl, id⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    subst ho
    refine ⟨rfl, rfl, fun e he => ?_⟩
    rcases he with ⟨q, he⟩ | he
    · simp only [Out.send.injEq, Msg.prepareReply.injEq] at he
      obtain ⟨-, rfl⟩ := he
      exact ⟨by simp [recoverOK, getOrDefault_id], hm, _, hc, by dsimp only [recoverOK]; omega,
        repOf_recoverOK _ _ _ _, _, setInst_inst_self .., rfl, rfl, rfl⟩
    · cases he

theorem hRecover_qkq {τ : RState C} (hR : RSt E τ) (alive : Nat → Bool) (x : InstId) :
    QKQ E τ (hRecover τ alive x) := by
  unfold hRecover
  have key : ∀ (τ0 : RState C) (r0 : InstRec C) (stop : Bool), QK E τ τ0 → τ0.inst x = some r0 →
      τ0.id = τ.id → (τ.inst x = some r0 ∨ (τ.inst x = none ∧ r0 = newInstanceDefault)) →
      QKQ E τ (if stop = true then (τ0, ([] : List (Out C))) else
        match nextBallot τ0 r0.bal 0 with
        | none => (τ0, [])
        | some b =>
          (τ0.setInst x { r0 with bal := b, lb := some { (lbDefault : LbRec C) with
              clientProposals := r0.lb.bind (·.clientProposals), lastTriedBallot := b,
              prepareReplies := [recoverOK τ0 { r0 with bal := b } x], preparing := true } },
            [Out.ev (.selfReply (recoverOK τ0 { r0 with bal := b } x))] ++
              bcastPrepare τ0 alive x b)) := by
    intro τ0 r0 stop h0 hr0 hid hc
    split
    · exact ⟨h0, fun _ h => by cases h⟩
    · split
      · exact ⟨h0, fun _ h => by cases h⟩
      · rename_i b hb
        have hgt := nextBallot_gt hb
        have hrange := nextBallot_range hb
        have hrr := h0.1 x r0 hr0
        refine ⟨h0.setInst x _ ⟨?_, ?_, hrr.2.2⟩ (fun r1 h1 => ?_), fun o ho => ?_⟩
        · dsimp only; have := hrr.1; omega
        · intro lb hl hs
          simp only [Option.some.injEq] at hl; subst hl
          simp [lbDefault, stACCEPTED, stNONE] at hs
        · rw [hr0] at h1; cases h1
          exact ⟨by dsimp only; omega, Int.le_refl _, id, Or.inl ⟨rfl, id⟩⟩
        · simp only [List.cons_append, List.nil_append, List.mem_cons] at ho
          rcases ho with rfl | ho
          · refine ⟨rfl, rfl, fun e he => ?_⟩
            rcases he with ⟨q, he⟩ | he
            · cases he
            · simp only [Out.ev.injEq, Ev.selfReply.injEq] at he; subst he
              exact ⟨by simp [recoverOK, hid], hrange.1, r0, hc, by dsimp only [recoverOK]; omega,
                repOf_recoverOK _ _ _ _, _, setInst_inst_self .., rfl, rfl, rfl⟩
          · unfold bcastPrepare at ho
            obtain ⟨q, _, rfl⟩ := mem_sendAll.mp ho
            exact ⟨rfl, rfl, fun e he => by rcases he with ⟨q', he⟩ | he <;> cases he⟩
  rcases hh : τ.inst x with _ | r0
  · exact key _ _ _ ((QK.refl hR).setInst _ _ (rrec_default E x)
      (fun r1 h1 => by rw [hh] at h1; cases h1)) (by simp) rfl (Or.inr ⟨hh, rfl⟩)
  · exact key _ _ _ (QK.refl hR) hh rfl (Or.inl hh)

end Promises

/-! ## The system invariant -/

/-- `m` is a RecoverOK of `p`: sent by `p`, or `p`'s own. -/
def RokBy (S : Sys C) (p : Nat) (m : PrepareReply C) : Prop :=
  (∃ to, (p, to, Msg.prepareReply m) ∈ S.sent) ∨ (p, Ev.selfReply m) ∈ S.evs

/-- The sender's record now: promised at least `m.ballot`, and its `vbal` reached `m.ballot` or is
`m`'s with its decidedness reported. -/
def RepSt (σ : RState C) (m : PrepareReply C) : Prop :=
  ∃ r, σ.inst m.x = some r ∧ m.ballot ≤ r.bal ∧
    (m.ballot ≤ r.vbal ∨ (r.vbal = m.vballot ∧ (stACCEPTED ≤ r.status → stACCEPTED ≤ m.status)))

/-- A-rok 1. -/
def Rok1 (S : Sys C) (m : PrepareReply C) : Prop :=
  (m.status = stACCEPTED → acceptIssued S m.x m.vballot ⟨m.command, m.seq, m.deps⟩) ∧
  (stCOMMITTED ≤ m.status → commitIssued S m.x m.vballot ⟨m.command, m.seq, m.deps⟩)

/-- A-rok 2. -/
def Rok2 (S : Sys C) (p : Nat) (m : PrepareReply C) : Prop :=
  ∀ e w, (p, e) ∈ S.evs → e.decAt = some (m.x, w) → w < m.ballot →
    stACCEPTED ≤ m.status ∧ w ≤ m.vballot

/-- A-rok 3. -/
def Rok3 (S : Sys C) (p : Nat) (m : PrepareReply C) : Prop :=
  ∀ b c s d v, (p, Ev.preAccepted m.x b c s d v) ∈ S.evs → stPREACCEPTED ≤ m.status ∧
    (m.status < stACCEPTED → m.command = c ∧ m.seq = v.seq ∧ m.deps = v.deps ∧ m.initSeq = s ∧
      m.initDeps = d)

/-- A-rok 4. -/
def Rok4 (S : Sys C) (p : Nat) (m : PrepareReply C) : Prop :=
  isPreAccepted m.status = true → ∃ b,
    (p, Ev.preAccepted m.x b m.command m.initSeq m.initDeps ⟨m.command, m.seq, m.deps⟩) ∈ S.evs

def RepAll (S : Sys C) (p : Nat) (m : PrepareReply C) : Prop :=
  m.acceptorId = p ∧ (nR : Int) ≤ m.ballot ∧ Rok1 S m ∧ Rok2 S p m ∧ Rok3 S p m ∧ Rok4 S p m

/-- **RecoverOK soundness's invariant.** -/
structure RokInv (S : Sys C) : Prop where
  st : ∀ p, RSt (fun e => (p, e) ∈ S.evs) (S.rs p)
  dv : ∀ p e x w, (p, e) ∈ S.evs → e.decAt = some (x, w) →
    ∃ r, (S.rs p).inst x = some r ∧ stACCEPTED ≤ r.status ∧ w ≤ r.vbal
  rep : ∀ p m, RokBy S p m → RepSt (S.rs p) m ∧ RepAll S p m

theorem Rok1.mono {S S' : Sys C} (hs : ∀ a ∈ S.sent, a ∈ S'.sent) (he : ∀ a ∈ S.evs, a ∈ S'.evs)
    {m : PrepareReply C} (h : Rok1 S m) : Rok1 S' m := by
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · rcases h.1 h1 with ⟨l, fr, to, h2⟩ | ⟨p, h2⟩
    · exact Or.inl ⟨l, fr, to, hs _ h2⟩
    · exact Or.inr ⟨p, he _ h2⟩
  · rcases h.2 h1 with ⟨l, fr, to, h2⟩ | ⟨p, h2⟩
    · exact Or.inl ⟨l, fr, to, hs _ h2⟩
    · exact Or.inr ⟨p, he _ h2⟩

theorem Rok4.mono {S S' : Sys C} (he : ∀ a ∈ S.evs, a ∈ S'.evs) {p : Nat} {m : PrepareReply C}
    (h : Rok4 S p m) : Rok4 S' p m := fun hp => by
  obtain ⟨b, hb⟩ := h hp; exact ⟨b, he _ hb⟩

/-- Two pre-accepts of `x` by one replica are one (`preAcceptOnce`). -/
theorem pa_eq {S : Sys C} (hR : Reachable S) {p : Nat} {x : InstId} {b b' : Int} {c c' : List C}
    {s s' : Int} {d d' : List Int} {v v' : Val C} (h : (p, Ev.preAccepted x b c s d v) ∈ S.evs)
    (h' : (p, Ev.preAccepted x b' c' s' d' v') ∈ S.evs) :
    b = b' ∧ c = c' ∧ s = s' ∧ d = d' ∧ v = v' := by
  have hone := preAcceptOnce_reachable S hR p x
  have hf : ∀ b c s d v, (p, Ev.preAccepted x b c s d v) ∈ S.evs →
      (p, Ev.preAccepted x b c s d v) ∈ S.evs.filter (fun pe => decide (pe.1 = p) &&
        match pe.2 with
        | .preAccepted y .. => decide (y = x)
        | _ => false) := fun b c s d v h => List.mem_filter.mpr ⟨h, by simp⟩
  have heq := mem_le_one_eq hone (hf _ _ _ _ _ h) (hf _ _ _ _ _ h')
  simp only [Prod.mk.injEq, Ev.preAccepted.injEq, true_and] at heq
  exact heq

/-- A pre-accept by `p` of `x` carries the triple of `p`'s pre-accepted record (`initUnique`). -/
theorem pa_triple {S : Sys C} (hR : Reachable S) {p : Nat} {x : InstId} {r : InstRec C}
    (hr : (S.rs p).inst x = some r) (hpa : isPreAccepted r.status = true)
    {b : Int} {c : List C} {s : Int} {d : List Int} {v : Val C}
    (he : (p, Ev.preAccepted x b c s d v) ∈ S.evs) :
    r.cmds = some c ∧ r.initSeq = s ∧ r.initDeps = some d := by
  obtain ⟨c'', d'', h1, -, h3, hown⟩ := (initInv_reachable S hR).st p x r hr hpa
  obtain ⟨v'', hv''⟩ := hown
  obtain ⟨e1, e2, e3⟩ := initUnique_reachable S hR p x.q x c c'' s r.initSeq d d''
    (Or.inl ⟨v, b, he⟩) (Or.inl ⟨v'', _, hv''⟩)
  subst e1; subst e3
  exact ⟨h1, e2.symm, h3⟩

theorem pa_of_lt {s : Nat} (h0 : s ≠ stNONE) (h1 : s < stACCEPTED) : isPreAccepted s = true := by
  unfold isPreAccepted stPREACCEPTED stPREACCEPTED_EQ
  unfold stNONE stACCEPTED at *
  simp only [Bool.or_eq_true, beq_iff_eq]; omega

/-- A new RecoverOK's facts, from the system before the step. -/
theorem newRep_of {S : Sys C} (hR : Reachable S) (hI : RokInv S) {i : Nat} {σ : RState C}
    {m : PrepareReply C} (hn : NewSt (S.rs i) σ m) : RepSt σ m ∧ RepAll S i m := by
  have hN := namesInv_reachable S hR
  obtain ⟨hid, hbig, r, hc, hlt, ⟨-, -, hvb, hs, hcmd, hseq, hdeps, his, hidp⟩, r', h', hb', hv',
    hs'⟩ := hn
  have hsome : r.status ≠ stNONE → (S.rs i).inst m.x = some r := fun hne => by
    rcases hc with h1 | ⟨-, rfl⟩
    · exact h1
    · exact absurd rfl hne
  refine ⟨⟨r', h', by omega, Or.inr ⟨by rw [hv', hvb], fun h => by rw [hs]; rw [hs'] at h; exact h⟩⟩,
    by rw [hid, hN.id i], hbig, ⟨fun ha => ?_, fun hcm => ?_⟩, fun e w hev hd hw => ?_,
    fun b c s d v hev => ?_, fun hpa => ?_⟩
  · have hrs : r.status = stACCEPTED := by rw [← hs]; exact ha
    have hsr := stateRecorded_reachable S hR i m.x r (hsome (by rw [hrs]; decide))
    rw [hvb, hcmd, hseq, hdeps]; exact hsr.1 hrs
  · have hrs : stCOMMITTED ≤ r.status := by rw [← hs]; exact hcm
    have hsr := stateRecorded_reachable S hR i m.x r
      (hsome (by unfold stCOMMITTED at hrs; unfold stNONE; omega))
    rw [hvb, hcmd, hseq, hdeps]; exact hsr.2 hrs
  · obtain ⟨r0, hr0, h1, h2⟩ := hI.dv i e m.x w hev hd
    rcases hc with hc | ⟨hc, -⟩
    · rw [hc] at hr0; cases hr0
      exact ⟨by rw [hs]; exact h1, by rw [hvb]; exact h2⟩
    · rw [hc] at hr0; cases hr0
  · obtain ⟨r0, hr0, hne⟩ := hN.evPA i m.x b c s d v hev
    rcases hc with hc | ⟨hc, -⟩
    · rw [hc] at hr0; cases hr0
      refine ⟨by rw [hs]; unfold stNONE at hne; unfold stPREACCEPTED; omega, fun hl => ?_⟩
      have hpa := pa_of_lt hne (by rw [← hs]; exact hl)
      obtain ⟨b', c', s', d', he'⟩ := (hI.st i m.x r hc).2.2 hpa
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := pa_eq hR hev he'
      obtain ⟨h1, h2, h3⟩ := pa_triple hR hc hpa he'
      refine ⟨by rw [hcmd, h1]; rfl, hseq, hdeps, by rw [his, h2], by rw [hidp, h3]; rfl⟩
    · rw [hc] at hr0; cases hr0
  · rw [hs] at hpa
    have hne : r.status ≠ stNONE := fun h => by rw [h] at hpa; cases hpa
    have hr := hsome hne
    obtain ⟨b', c', s', d', he'⟩ := (hI.st i m.x r hr).2.2 hpa
    obtain ⟨h1, h2, h3⟩ := pa_triple hR hr hpa he'
    refine ⟨b', ?_⟩
    rw [hcmd, his, hidp, hseq, hdeps, h1, h3, h2]
    exact he'

theorem rokBy_apply {S : Sys C} {i p : Nat} {σ : RState C} {os : List (Out C)}
    {m : PrepareReply C} (h : RokBy (S.apply i σ os) p m) :
    RokBy S p m ∨ (p = i ∧ ∃ o ∈ os, RepOut o m) := by
  rcases h with ⟨to, h⟩ | h
  · rcases mem_apply_sent.mp h with h | ⟨rfl, ho⟩
    · exact Or.inl (Or.inl ⟨to, h⟩)
    · exact Or.inr ⟨rfl, _, ho, Or.inl ⟨to, rfl⟩⟩
  · rcases mem_apply_evs.mp h with h | ⟨rfl, ho⟩
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨rfl, _, ho, Or.inr rfl⟩

theorem RokInv.apply {S : Sys C} (hI : RokInv S) (i : Nat) (σ : RState C) (os : List (Out C))
    (hst : RSt (Eo (fun e => (i, e) ∈ S.evs) os) σ) (hv : VRel (S.rs i) σ)
    (ho : ∀ o ∈ os, LowOut (S.rs i) o ∧ DvOut σ o)
    (hnew : ∀ m, (∃ o ∈ os, RepOut o m) → RepSt σ m ∧ RepAll S i m)
    (hsep : (∃ m, ∃ o ∈ os, RepOut o m) → ∀ o ∈ os, o.decAt = none ∧ o.paAt = none) :
    RokInv (S.apply i σ os) := by
  have hse : ∀ a ∈ S.sent, a ∈ (S.apply i σ os).sent := fun a h => by
    rcases a with ⟨fr, to, m⟩; exact mem_apply_sent.mpr (Or.inl h)
  have hee : ∀ a ∈ S.evs, a ∈ (S.apply i σ os).evs := fun a h => by
    rcases a with ⟨p, e⟩; exact mem_apply_evs.mpr (Or.inl h)
  refine ⟨fun j => ?_, fun p e x w hev hd => ?_, fun p m hm => ?_⟩
  · rw [apply_rs_eq]
    split
    · rename_i hj; subst hj
      refine hst.mono (fun e he => mem_apply_evs.mpr ?_)
      rcases he with he | he
      · exact Or.inl he
      · exact Or.inr ⟨rfl, he⟩
    · exact (hI.st j).mono (fun e he => hee _ he)
  · rw [apply_rs_eq]
    rcases mem_apply_evs.mp hev with h | ⟨rfl, h⟩
    · obtain ⟨r0, hr0, hs, hw⟩ := hI.dv p e x w h hd
      split
      · rename_i hp; subst hp
        obtain ⟨r, hr, -, b, c, -⟩ := hv x r0 hr0
        exact ⟨r, hr, c hs, Int.le_trans hw b⟩
      · exact ⟨r0, hr0, hs, hw⟩
    · simp only [↓reduceIte]; exact (ho _ h).2 x w hd
  · rw [apply_rs_eq]
    rcases rokBy_apply hm with hold | ⟨rfl, hnm⟩
    · obtain ⟨⟨r0, hr0, hb, hd⟩, hid, hbig, h1, h2, h3, h4⟩ := hI.rep p m hold
      have hrep : RepSt (if p = i then σ else S.rs p) m := by
        split
        · rename_i hp; subst hp
          obtain ⟨r, hr, a, b, -, d⟩ := hv m.x r0 hr0
          refine ⟨r, hr, Int.le_trans hb a, ?_⟩
          rcases hd with hd | ⟨hd1, hd2⟩
          · exact Or.inl (Int.le_trans hd b)
          · rcases d with ⟨d1, d2⟩ | d1
            · exact Or.inr ⟨d1.trans hd1, fun h => hd2 (d2 h)⟩
            · exact Or.inl (Int.le_trans hb d1)
        · exact ⟨r0, hr0, hb, hd⟩
      refine ⟨hrep, hid, hbig, h1.mono hse hee, fun e w hev hde hw => ?_,
        fun b c s d v hev => ?_, h4.mono hee⟩
      · rcases mem_apply_evs.mp hev with h | ⟨rfl, h⟩
        · exact h2 e w h hde hw
        · rcases (ho _ h).1.1 m.x w hde r0 hr0 with e1 | ⟨e1, e2⟩
          · omega
          · rcases hd with hd | ⟨hd1, hd2⟩
            · omega
            · exact ⟨hd2 e2, by omega⟩
      · rcases mem_apply_evs.mp hev with h | ⟨rfl, h⟩
        · exact h3 b c s d v h
        · have := (ho _ h).1.2 m.x rfl r0 hr0; omega
    · obtain ⟨hrep, hid, hbig, h1, h2, h3, h4⟩ := hnew m hnm
      refine ⟨by simp only [↓reduceIte]; exact hrep, hid, hbig, h1.mono hse hee,
        fun e w hev hde hw => ?_, fun b c s d v hev => ?_, h4.mono hee⟩
      · rcases mem_apply_evs.mp hev with h | ⟨-, h⟩
        · exact h2 e w h hde hw
        · have h' : e.decAt = none := (hsep ⟨m, hnm⟩ _ h).1; rw [h'] at hde; cases hde
      · rcases mem_apply_evs.mp hev with h | ⟨-, h⟩
        · exact h3 b c s d v h
        · have := (hsep ⟨m, hnm⟩ _ h).2; simp [Out.paAt] at this

theorem RokInv.apply0 {S : Sys C} (hI : RokInv S) (i : Nat) {p : RState C × List (Out C)}
    (hk : QKP (fun e => (i, e) ∈ S.evs) (S.rs i) p) : RokInv (S.apply i p.1 p.2) :=
  hI.apply i p.1 p.2 hk.1 hk.2.1 (fun o ho => ⟨(hk.2.2 o ho).1, (hk.2.2 o ho).2.1⟩)
    (fun m ⟨o, ho, hr⟩ => absurd hr (norep (hk.2.2 o ho).2.2 m))
    (fun ⟨m, o, ho, hr⟩ => absurd hr (norep (hk.2.2 o ho).2.2 m))

theorem RokInv.apply1 {S : Sys C} (hI : RokInv S) (i : Nat) {p : RState C × List (Out C)}
    (hk : QKQ (fun e => (i, e) ∈ S.evs) (S.rs i) p)
    (hnew : ∀ m, NewSt (S.rs i) p.1 m → RepSt p.1 m ∧ RepAll S i m) :
    RokInv (S.apply i p.1 p.2) :=
  hI.apply i p.1 p.2 (hk.1.1.eo p.2) hk.1.2
    (fun o ho => ⟨⟨fun x w hw => (by rw [(hk.2 o ho).1] at hw; cases hw),
      fun x hx => (by rw [(hk.2 o ho).2.1] at hx; cases hx)⟩,
      fun x w hw => (by rw [(hk.2 o ho).1] at hw; cases hw)⟩)
    (fun m ⟨o, ho, hr⟩ => hnew m ((hk.2 o ho).2.2 m hr))
    (fun _ o ho => ⟨(hk.2 o ho).1, (hk.2 o ho).2.1⟩)

theorem rokInv_step {S S' : Sys C} (hR : Reachable S) (hI : RokInv S) (hs : Step S S') :
    RokInv S' := by
  have hN := namesInv_reachable S hR
  have hB := ballotInv_reachable S hR
  have hBl := balInv_reachable S hR
  cases hs with
  | propose i alive props hi _ _ =>
    refine hI.apply0 i (hPropose_qk (hI.st i) alive props (hN.low i _) (fun n hn => ?_))
    rw [hN.id i] at hn ⊢
    cases hh : (S.rs i).inst ⟨i, n⟩ with
    | none => rfl
    | some r =>
      have := (hN.st i).1 _ r hh
      simp only [okName, ownerCrt] at this; omega
  | deliver fr to alive m rest _ hnet =>
    have hmem : (fr, to, m) ∈ S.sent := hB.net fr to m (by rw [hnet]; exact List.mem_cons_self ..)
    have hI0 : RokInv ({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C) :=
      ⟨hI.st, hI.dv, hI.rep⟩
    by_cases hp : ∃ pm, m = .prepare pm
    · obtain ⟨pm, rfl⟩ := hp
      exact hI0.apply1 to (hPrepare_qkq (hI.st to) pm (hBl.prep fr to pm hmem))
        (fun e h => newRep_of hR hI h)
    · exact hI0.apply0 to (hMsg_qk (hI.st to) (hBl.st to) alive m (fun pm h => hp ⟨pm, h⟩))
  | lose fr to m rest hnet => exact ⟨hI.st, hI.dv, hI.rep⟩
  | recover i alive x _ _ _ =>
    exact hI.apply1 i (hRecover_qkq (hI.st i) alive x) (fun e h => newRep_of hR hI h)
  | beLeader i _ =>
    have hrs : ∀ j, ((upd S.rs i { S.rs i with isLeader := true }) j).inst = (S.rs j).inst := by
      intro j; by_cases h : j = i
      · subst h; simp
      · simp [upd_other _ _ _ _ h]
    refine ⟨fun j x r h => ?_, fun p e x w h hd => ?_, fun p m hm => ?_⟩
    · exact hI.st j x r (by rw [← hrs j]; exact h)
    · obtain ⟨r, hr, h2⟩ := hI.dv p e x w h hd; exact ⟨r, by rw [hrs p]; exact hr, h2⟩
    · obtain ⟨⟨r, hr, h2⟩, h3⟩ := hI.rep p m hm; exact ⟨⟨r, by rw [hrs p]; exact hr, h2⟩, h3⟩

theorem rokInv_init (t : Bool) : RokInv (Sys.init (C := C) t) :=
  ⟨fun p x r h => by simp [Sys.init, RState.init] at h, fun p e x w h => by simp [Sys.init] at h,
   fun p m hm => by rcases hm with ⟨_, h⟩ | h <;> simp [Sys.init] at h⟩

/-- Every reachable system satisfies `RokInv`. -/
theorem rokInv_reachable : ∀ S : Sys C, Reachable S → RokInv S :=
  reachable_induction _ rokInv_init (fun _ _ hR hI hs => rokInv_step hR hI hs)

/-- **A-rok 1-4** (plan §11.2): a RecoverOK `m` (sent, or the recovering replica's own) of its
acceptor `p = m.acceptorId`:
1. reports an issued Accept (status ACCEPTED) or Commit (COMMITTED or above) of its value at
   `m.vballot`;
2. if `p` accepted or committed `m.x` at `w < m.ballot`, reports a decided status and
   `w ≤ m.vballot`;
3. if `p` pre-accepted `m.x` with `(c, s, d, v)`, reports a status PREACCEPTED or above, and
   below ACCEPTED exactly that pre-accept's payload, attributes and initial attributes;
4. at PREACCEPTED(_EQ), reports a pre-accept of `p`. -/
theorem rok_reachable (S : Sys C) (hR : Reachable S) (m : PrepareReply C) (hm : recReply S m) :
    (m.status = stACCEPTED → acceptIssued S m.x m.vballot ⟨m.command, m.seq, m.deps⟩) ∧
    (stCOMMITTED ≤ m.status → commitIssued S m.x m.vballot ⟨m.command, m.seq, m.deps⟩) ∧
    (∀ w v, (evAt S m.acceptorId (.accepted m.x w v) ∨ evAt S m.acceptorId (.committed m.x w v)) →
      w < m.ballot → stACCEPTED ≤ m.status ∧ w ≤ m.vballot) ∧
    (∀ b c s d v, evAt S m.acceptorId (.preAccepted m.x b c s d v) → stPREACCEPTED ≤ m.status ∧
      (m.status < stACCEPTED → m.command = c ∧ m.seq = v.seq ∧ m.deps = v.deps ∧
        m.initSeq = s ∧ m.initDeps = d)) ∧
    (isPreAccepted m.status = true →
      preAcc S m.acceptorId m.x m.command m.initSeq m.initDeps ⟨m.command, m.seq, m.deps⟩) := by
  have hp : ∃ p, RokBy S p m := by
    rcases hm with ⟨fr, to, h⟩ | ⟨p, h⟩
    · exact ⟨fr, Or.inl ⟨to, h⟩⟩
    · exact ⟨p, Or.inr h⟩
  obtain ⟨p, hp⟩ := hp
  obtain ⟨-, hid, -, h1, h2, h3, h4⟩ := (rokInv_reachable S hR).rep p m hp
  subst hid
  refine ⟨h1.1, h1.2, fun w v hev hw => ?_, h3, fun hpa => h4 hpa⟩
  rcases hev with h | h
  · exact h2 _ w h rfl hw
  · exact h2 _ w h rfl hw

/-- **A-rok 1**. -/
theorem rok1_reachable (S : Sys C) (hR : Reachable S) (m : PrepareReply C) (hm : recReply S m)
    (hs : stACCEPTED ≤ m.status) :
    acceptIssued S m.x m.vballot ⟨m.command, m.seq, m.deps⟩ ∨
      commitIssued S m.x m.vballot ⟨m.command, m.seq, m.deps⟩ := by
  obtain ⟨h1, h2, -⟩ := rok_reachable S hR m hm
  by_cases h : m.status = stACCEPTED
  · exact Or.inl (h1 h)
  · exact Or.inr (h2 (by unfold stACCEPTED at hs h; unfold stCOMMITTED; omega))

/-- **A-rok 2**. -/
theorem rok2_reachable (S : Sys C) (hR : Reachable S) (m : PrepareReply C) (hm : recReply S m)
    (w : Int) (v : Val C)
    (he : evAt S m.acceptorId (.accepted m.x w v) ∨ evAt S m.acceptorId (.committed m.x w v))
    (hw : w < m.ballot) : stACCEPTED ≤ m.status ∧ w ≤ m.vballot :=
  (rok_reachable S hR m hm).2.2.1 w v he hw

/-- **A-rok 3**. -/
theorem rok3_reachable (S : Sys C) (hR : Reachable S) (m : PrepareReply C) (hm : recReply S m)
    (c : List C) (s : Int) (d : List Int) (v : Val C) (he : preAcc S m.acceptorId m.x c s d v) :
    stPREACCEPTED ≤ m.status ∧
      (m.status < stACCEPTED → m.command = c ∧ m.seq = v.seq ∧ m.deps = v.deps ∧
        m.initSeq = s ∧ m.initDeps = d) := by
  obtain ⟨b, hb⟩ := he
  exact (rok_reachable S hR m hm).2.2.2.1 b c s d v hb

/-- **A-rok 4**. -/
theorem rok4_reachable (S : Sys C) (hR : Reachable S) (m : PrepareReply C) (hm : recReply S m)
    (hp : isPreAccepted m.status = true) :
    preAcc S m.acceptorId m.x m.command m.initSeq m.initDeps ⟨m.command, m.seq, m.deps⟩ :=
  (rok_reachable S hR m hm).2.2.2.2 hp

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

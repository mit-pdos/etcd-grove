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

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

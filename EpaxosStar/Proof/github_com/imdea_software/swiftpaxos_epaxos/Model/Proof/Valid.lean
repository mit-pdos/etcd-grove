/-
**VU** (notes/epaxos-optimized-quorum-plan.md §11.5, item 2): `validateHere` meets an undecided
instance. Its two call sites need, as invariants (`VInv`):

* **`rok5`** (A-rok 5 on replies): a RecoverOK (sent, or a `selfReply`) with `abal vballot > 0`
  reports a status ≥ ACCEPTED (Inv. 5 of its sender when it answered).
* **`vc`** (the coordinator): a `preparing` bookkeeping whose instance is promised at most its
  `lastTriedBallot` and decided has a decided head reply (its `selfReply`): the instance was
  decided when `hRecover` answered itself, or became so at exactly `lastTriedBallot` afterwards,
  which only the ballot's owner (the replica itself, never sending to itself) can cause.
* **`rk`** (a RecoverOK's sender): a replica that sent an undecided RecoverOK at `(x, b)` and now
  holds `x` decided at promise `b` owns `b`, or an Accept or Commit `(x, b)` was sent to it.
* **`vs`**: every Validate `(x, b)` from `l` to `p` follows a RecoverOK `(x, b)` from `p` to `l`.
* **`vm`** (a member of the quorum): a pending Validate `(x, b)` to `p` meets `p`'s instance
  undecided whenever `p` holds it at promise `b`.

The per-replica relation is `DK W τ σ`: every decided instance of `σ` is decided by the replica's
own coordination (`bal` its bookkeeping's `lastTriedBallot`, not `preparing`), or was decided in `τ`
at the same promise with a compatible bookkeeping (`LbC`), or is a handler's exception `W`
(`hAccept`/`hCommit`: the message's ballot; `hPrepare`: a raised promise; `hRecover`: its own
ballot, with its own reply at the head). Proved in the style of `Prep.lean`.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Reps

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

open scoped List

/-! ## The relation -/

/-- Bookkeeping slots: both empty, or the second has the first's ballot, its replies extended, and
is `preparing` only if the first was. -/
def LbC (o0 o : Option (LbRec C)) : Prop :=
  match o0, o with
  | none, none => True
  | some lb0, some lb => (lb.preparing = true → lb0.preparing = true) ∧
      lb.lastTriedBallot = lb0.lastTriedBallot ∧ lb0.prepareReplies <+: lb.prepareReplies
  | _, _ => False

/-- `x`'s record `r` (in some later state) is undecided, decided by the replica's own coordination,
decided in `τ` already at the same promise, or excused by `W`. -/
def DKrec (W : InstId → InstRec C → Prop) (τ : RState C) (x : InstId) (r : InstRec C) : Prop :=
  r.status < stACCEPTED ∨
  (∃ lb, r.lb = some lb ∧ lb.preparing = false ∧ r.bal = lb.lastTriedBallot) ∨
  (∃ r0, τ.inst x = some r0 ∧ r0.bal = r.bal ∧ stACCEPTED ≤ r0.status ∧ LbC r0.lb r.lb) ∨
  W x r

def DK (W : InstId → InstRec C → Prop) (τ σ : RState C) : Prop :=
  ∀ x r, σ.inst x = some r → DKrec W τ x r

/-- No exception. -/
def NoW : InstId → InstRec C → Prop := fun _ _ => False

/-- An exception that survives the relation. -/
def WClosed (W : InstId → InstRec C → Prop) : Prop :=
  ∀ x r1 r, W x r1 → r.bal = r1.bal → LbC r1.lb r.lb → W x r

/-- An output that is neither a RecoverOK nor a `selfReply`. -/
def NoRok (o : Out C) : Prop :=
  (∀ q e, o ≠ .send q (.prepareReply e)) ∧ ∀ e, o ≠ .ev (.selfReply e)

def DKP (W : InstId → InstRec C → Prop) (τ : RState C) (p : RState C × List (Out C)) : Prop :=
  DK W τ p.1 ∧ ∀ o ∈ p.2, NoRok o

theorem none_lt_acc : stNONE < stACCEPTED := by decide
theorem pa_lt_acc : stPREACCEPTED < stACCEPTED := by decide
theorem paeq_lt_acc : stPREACCEPTED_EQ < stACCEPTED := by decide

theorem noW_closed : WClosed (C := C) NoW := fun _ _ _ h => h.elim

theorem LbC.refl : ∀ o : Option (LbRec C), LbC o o
  | none => trivial
  | some _ => ⟨id, rfl, List.prefix_refl _⟩

theorem LbC.trans : ∀ {o0 o1 o2 : Option (LbRec C)}, LbC o0 o1 → LbC o1 o2 → LbC o0 o2
  | none, none, none, _, _ => trivial
  | some _, some _, some _, h1, h2 => ⟨fun h => h1.1 (h2.1 h), h2.2.1.trans h1.2.1, h1.2.2.trans h2.2.2⟩
  | none, some _, _, h1, _ => False.elim h1
  | some _, none, _, h1, _ => False.elim h1
  | none, none, some _, _, h2 => False.elim h2
  | some _, some _, none, _, h2 => False.elim h2

theorem LbC.back {o0 o : Option (LbRec C)} (h : LbC o0 o) {lb : LbRec C} (hl : o = some lb) :
    ∃ lb0, o0 = some lb0 ∧ (lb.preparing = true → lb0.preparing = true) ∧
      lb.lastTriedBallot = lb0.lastTriedBallot ∧ lb0.prepareReplies <+: lb.prepareReplies := by
  subst hl
  cases o0 with
  | none => exact False.elim h
  | some lb0 => exact ⟨lb0, rfl, h⟩

theorem head_of_prefix {α : Type} {l0 l : List α} (h : l0 <+: l) {a : α} (ha : l0.head? = some a) :
    l.head? = some a := by
  obtain ⟨t, rfl⟩ := h
  cases l0 with
  | nil => cases ha
  | cons b l0 => simpa using ha

theorem DKrec.step {W : InstId → InstRec C → Prop} (hW : WClosed W) {τ : RState C} {x : InstId}
    {r1 r : InstRec C} (h : DKrec W τ x r1) (hb : r.bal = r1.bal)
    (hs : stACCEPTED ≤ r.status → stACCEPTED ≤ r1.status) (hl : LbC r1.lb r.lb) : DKrec W τ x r := by
  by_cases hd : r.status < stACCEPTED
  · exact Or.inl hd
  have hd1 := hs (Nat.not_lt.mp hd)
  rcases h with h | ⟨lb1, hl1, hp1, hb1⟩ | ⟨r0, hr0, hb0, hs0, hl0⟩ | hw
  · exact absurd h (Nat.not_lt.mpr hd1)
  · rw [hl1] at hl
    cases hlr : r.lb with
    | none => rw [hlr] at hl; exact False.elim hl
    | some lb =>
      rw [hlr] at hl
      simp only [LbC] at hl
      refine Or.inr (Or.inl ⟨lb, hlr, ?_, by rw [hb, hb1, hl.2.1]⟩)
      cases hp : lb.preparing
      · rfl
      · rw [hl.1 hp] at hp1; cases hp1
  · exact Or.inr (Or.inr (Or.inl ⟨r0, hr0, hb0.trans hb.symm, hs0, hl0.trans hl⟩))
  · exact Or.inr (Or.inr (Or.inr (hW x r1 r hw hb hl)))

namespace DK

variable {W : InstId → InstRec C → Prop} {τ σ υ : RState C}

theorem refl (W : InstId → InstRec C → Prop) (σ : RState C) : DK W σ σ := by
  intro x r hr
  by_cases hs : r.status < stACCEPTED
  · exact Or.inl hs
  · exact Or.inr (Or.inr (Or.inl ⟨r, hr, rfl, Nat.not_lt.mp hs, LbC.refl _⟩))

theorem trans (hW : WClosed W) (h : DK W τ σ) (h' : DK NoW σ υ) : DK W τ υ := by
  intro x r hr
  rcases h' x r hr with h1 | h1 | ⟨r1, hr1, hb1, hs1, hl1⟩ | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact (h x r1 hr1).step hW hb1.symm (fun _ => hs1) hl1
  · exact h1.elim

theorem of_inst (h : DK W τ σ) {σ' : RState C} (he : σ'.inst = σ.inst) : DK W τ σ' := by
  intro x r hr; rw [he] at hr; exact h x r hr

theorem bumpRecv (h : DK W τ σ) (b : Int) : DK W τ (σ.bumpRecv b) := h.of_inst (by simp)
theorem bumpCrt (h : DK W τ σ) (q : Nat) (n : Int) : DK W τ (σ.bumpCrt q n) := h.of_inst (by simp)
theorem updateConflicts (h : DK W τ σ) (cmds : List C) (x : InstId) (seq : Int) :
    DK W τ (model.updateConflicts σ cmds x seq) := h.of_inst rfl
theorem waitingRecoveries (h : DK W τ σ) (l : List InstId) :
    DK W τ { σ with waitingRecoveries := l } := h.of_inst rfl
theorem crtSet (h : DK W τ σ) (f : Nat → Int) : DK W τ { σ with crtInstance := f } := h.of_inst rfl

theorem setInst (h : DK W τ σ) (x : InstId) (r : InstRec C) (hr : DKrec W τ x r) :
    DK W τ (σ.setInst x r) := by
  intro y r' hy
  simp only [setInst_inst, upd_apply] at hy
  split at hy
  · rename_i hyx; subst hyx; cases hy; exact hr
  · exact h y r' hy

theorem setInst_keep (hW : WClosed W) (h : DK W τ σ) {x : InstId} {r1 : InstRec C}
    (hx : σ.inst x = some r1) (r : InstRec C) (hb : r.bal = r1.bal) (hs : r.status = r1.status)
    (hl : LbC r1.lb r.lb) : DK W τ (σ.setInst x r) :=
  h.setInst x r ((h x r1 hx).step hW hb (fun h => hs ▸ h) hl)

theorem setInst_same (hW : WClosed W) (h : DK W τ σ) {x : InstId} {r1 : InstRec C}
    (hx : σ.inst x = some r1) (r : InstRec C) (hb : r.bal = r1.bal) (hs : r.status = r1.status)
    (hl : r.lb = r1.lb) : DK W τ (σ.setInst x r) :=
  h.setInst_keep hW hx r hb hs (by rw [hl]; exact LbC.refl _)

theorem setInst_lb (hW : WClosed W) (h : DK W τ σ) {x : InstId} {r1 : InstRec C} {lb0 : LbRec C}
    (hx : σ.inst x = some r1) (hl0 : r1.lb = some lb0) (r : InstRec C) (lb : LbRec C)
    (hl : r.lb = some lb) (hb : r.bal = r1.bal) (hs : r.status = r1.status)
    (hp : lb.preparing = true → lb0.preparing = true) (ht : lb.lastTriedBallot = lb0.lastTriedBallot)
    (hpr : lb0.prepareReplies <+: lb.prepareReplies) : DK W τ (σ.setInst x r) :=
  h.setInst_keep hW hx r hb hs (by rw [hl0, hl]; exact ⟨hp, ht, hpr⟩)

theorem setInst_own (h : DK W τ σ) (x : InstId) (r : InstRec C) (lb : LbRec C)
    (hl : r.lb = some lb) (hp : lb.preparing = false) (hb : r.bal = lb.lastTriedBallot) :
    DK W τ (σ.setInst x r) :=
  h.setInst x r (Or.inr (Or.inl ⟨lb, hl, hp, hb⟩))

theorem setInst_undec (h : DK W τ σ) (x : InstId) (r : InstRec C) (hs : r.status < stACCEPTED) :
    DK W τ (σ.setInst x r) := h.setInst x r (Or.inl hs)

theorem getOrDefault (h : DK W τ σ) (x : InstId) : DK W τ (model.getOrDefault σ x).1 := by
  unfold model.getOrDefault
  split
  · exact h
  · exact h.setInst_undec _ _ none_lt_acc

theorem modLb (hW : WClosed W) (h : DK W τ σ) (x : InstId) (f : LbRec C → LbRec C)
    (hf : ∀ r lb, σ.inst x = some r → r.lb = some lb → ((f lb).preparing = true →
      lb.preparing = true) ∧ (f lb).lastTriedBallot = lb.lastTriedBallot ∧
      lb.prepareReplies <+: (f lb).prepareReplies) : DK W τ (model.modLb σ x f) := by
  unfold model.modLb
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      obtain ⟨h1, h2, h3⟩ := hf r lb hr hlb
      exact h.setInst_lb hW hr hlb _ _ (by rfl) (by rfl) (by rfl) h1 h2 h3
    · exact h
  · exact h

theorem modLb_flags (hW : WClosed W) (h : DK W τ σ) (x : InstId) (f : LbRec C → LbRec C)
    (hf : ∀ lb, ((f lb).preparing = true → lb.preparing = true) ∧
      (f lb).lastTriedBallot = lb.lastTriedBallot ∧ (f lb).prepareReplies = lb.prepareReplies) :
    DK W τ (model.modLb σ x f) :=
  h.modLb hW x f (fun _ lb _ _ => ⟨(hf lb).1, (hf lb).2.1, by rw [(hf lb).2.2]; exact List.prefix_refl _⟩)

end DK

theorem noRok_ev {e : Ev C} (he : ∀ m, e ≠ .selfReply m) : NoRok (.ev e) :=
  ⟨fun _ _ h => (by cases h), fun m h => he m (Out.ev.inj h)⟩

theorem noRok_send {q : Nat} {m : Msg C} (hm : ∀ e, m ≠ .prepareReply e) : NoRok (.send q m) :=
  ⟨fun _ e h => hm e (Out.send.inj h).2, fun _ h => (by cases h)⟩

theorem noRok_rep (p : Proposal C) : NoRok (.repropose p) :=
  ⟨fun _ _ h => (by cases h), fun _ h => (by cases h)⟩

theorem noRok_sendAll {to : List Nat} {m : Msg C} (hm : ∀ e, m ≠ .prepareReply e) :
    ∀ o ∈ sendAll to m, NoRok o := by
  intro o ho
  obtain ⟨q, _, rfl⟩ := mem_sendAll.mp ho
  exact noRok_send hm

namespace DKP

variable {W : InstId → InstRec C → Prop} {τ σ : RState C}

theorem of (hW : WClosed W) (h : DK W τ σ) {p : RState C × List (Out C)} (hk : DKP NoW σ p) :
    DKP W τ p := ⟨h.trans hW hk.1, hk.2⟩

theorem seq (hW : WClosed W) {σ1 σ2 : RState C} {o1 o2 : List (Out C)} (h1 : DKP W τ (σ1, o1))
    (h2 : DKP NoW σ1 (σ2, o2)) : DKP W τ (σ2, o1 ++ o2) :=
  ⟨h1.1.trans hW h2.1, fun o ho => (List.mem_append.mp ho).elim (h1.2 o) (h2.2 o)⟩

theorem nil (h : DK W τ σ) : DKP W τ (σ, []) := ⟨h, fun _ h => by cases h⟩

theorem chain (hW : WClosed W) {σ1 : RState C} (hS : DK W τ σ1) {p : RState C × List (Out C)}
    (hp : DKP NoW σ1 p) {os : List (Out C)} (hos : ∀ o ∈ os, NoRok o ∨ o ∈ p.2) : DKP W τ (p.1, os) :=
  ⟨hS.trans hW hp.1, fun o ho => (hos o ho).elim id (hp.2 o)⟩

end DKP

/-! ## The building blocks -/

theorem committedHere_dk (τ : RState C) (x : InstId) : DKP NoW τ (committedHere τ x) := by
  unfold committedHere
  repeat' split
  all_goals first
    | exact DKP.nil (DK.refl NoW τ)
    | skip
  rename_i r hr _ _ lb hlb _ ps _
  refine ⟨(DK.refl NoW τ).setInst_lb noW_closed hr hlb _ _ (by rfl) (by rfl) (by rfl) (fun h => by exact h) (by rfl) (by exact List.prefix_refl _),
    fun o ho => ?_⟩
  simp only [List.mem_map] at ho
  obtain ⟨p, _, rfl⟩ := ho
  exact noRok_rep p

theorem recoveryAccept_dk (τ : RState C) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) (fv : Bool) :
    DKP NoW τ (recoveryAccept τ alive x cmds seq deps fv) := by
  unfold recoveryAccept
  split
  · split
    · dsimp only
      refine ⟨(((DK.refl NoW τ).setInst_own _ _ _ (by rfl) (by rfl) (by rfl)).bumpCrt _ _).updateConflicts _ _ _,
        fun o ho => ?_⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with (ho | ho) | ho
      · subst ho; exact noRok_ev (fun _ h => by cases h)
      · split at ho
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; subst ho
          exact noRok_ev (fun _ h => by cases h)
        · cases ho
      · exact noRok_sendAll (fun _ h => by cases h) o ho
    · exact DKP.nil (DK.refl NoW τ)
  · exact DKP.nil (DK.refl NoW τ)

/-- `recoveryCommit`'s tail, from the state `σ1` after its write. -/
theorem rc_tail_dk {τ σ1 : RState C} (hS : DK NoW τ σ1) (x : InstId)
    (alive : Nat → Bool) (e : Ev C) (he : ∀ m, e ≠ .selfReply m) (lb : LbRec C) :
    DKP NoW τ ((committedHere σ1 x).1,
      [.ev e] ++ (committedHere σ1 x).2 ++ bcastCommitOf (committedHere σ1 x).1 alive x lb) := by
  have hc := committedHere_dk σ1 x
  refine DKP.chain noW_closed hS hc (fun o ho => ?_)
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with (ho | ho) | ho
  · subst ho; exact Or.inl (noRok_ev he)
  · exact Or.inr ho
  · exact Or.inl (noRok_sendAll (fun _ h => by cases h) o ho)

theorem recoveryCommit_dk (τ : RState C) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) :
    DKP NoW τ (recoveryCommit τ alive x cmds seq deps) := by
  unfold recoveryCommit
  split
  · split
    · dsimp only
      exact rc_tail_dk ((((DK.refl NoW τ).setInst_own _ _ _ (by rfl) (by rfl) (by rfl)).bumpCrt _ _).updateConflicts
        _ _ _) x alive _ (fun _ h => by cases h) _
    · exact DKP.nil (DK.refl NoW τ)
  · exact DKP.nil (DK.refl NoW τ)

theorem endWait_dk (τ : RState C) (alive : Nat → Bool) (x : InstId)
    {p : RState C × List (Out C)} (he : endWait τ alive x = some p) : DKP NoW τ p := by
  unfold endWait at he
  dsimp only at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (injection he with he; subst he
       first | exact recoveryCommit_dk τ alive x _ _ _ | exact recoveryAccept_dk τ alive x _ _ _ _)

theorem recoveryLB_dk (τ : RState C) (x : InstId) (b : Int) : DK NoW τ (recoveryLB τ x b).1 := by
  rcases hh : recoveryLB τ x b with ⟨τ', _ | lb⟩
  · rcases recoveryLB_none hh with h | ⟨r, lb, hr, hlb, h⟩
    · rw [h]; exact DK.refl NoW τ
    · rw [h]; exact (DK.refl NoW τ).setInst_lb noW_closed hr hlb _ _ (by rfl) (by rfl) (by rfl)
        (fun h => (by cases h)) (by rfl) (by exact List.prefix_refl _)
  · rw [(recoveryLB_some hh).1]; exact DK.refl NoW τ

theorem recoveryLB_dk_of {τ τ' : RState C} {x : InstId} {b : Int} {o : Option (LbRec C)}
    (hh : recoveryLB τ x b = (τ', o)) : DK NoW τ τ' := by
  have := recoveryLB_dk τ x b; rw [hh] at this; exact this

theorem checkWaitingPass_dk (τ : RState C) (alive : Nat → Bool) :
    DKP NoW τ ((checkWaitingPass τ alive).1, (checkWaitingPass τ alive).2.1) := by
  unfold checkWaitingPass
  dsimp only
  have key := foldl_inv
    (fun acc : RState C × List (Out C) × List InstId × Bool => DKP NoW τ (acc.1, acc.2.1))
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
    τ.waitingRecoveries (τ, [], [], false) (DKP.nil (DK.refl NoW τ)) ?_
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
          exact ⟨hacc.1.trans noW_closed (recoveryLB_dk_of hr), hacc.2⟩
        · dsimp only
          have he2 := (recoveryLB_some hr).1
          subst he2
          rcases he : endWait σ2 alive iid with _ | ⟨σ3, o⟩
          · exact hacc
          · dsimp only
            have hk := DKP.seq noW_closed hacc (endWait_dk σ2 alive iid he)
            have hm := (DK.refl NoW σ3).modLb_flags noW_closed iid
              (fun lb => { lb with waiting := false }) (fun _ => ⟨id, rfl, rfl⟩)
            exact ⟨hk.1.trans noW_closed hm, hk.2⟩

theorem checkWaitingN_dk (alive : Nat → Bool) (k : Nat) (τ : RState C) :
    DKP NoW τ (checkWaitingN alive k τ) := by
  induction k generalizing τ with
  | zero => exact DKP.nil (DK.refl NoW τ)
  | succ k ih =>
    unfold checkWaitingN
    dsimp only
    split
    · exact DKP.seq noW_closed (checkWaitingPass_dk τ alive) (ih _)
    · have := checkWaitingPass_dk τ alive
      simpa using this

theorem checkWaiting_dk (τ : RState C) (alive : Nat → Bool) : DKP NoW τ (checkWaiting τ alive) :=
  checkWaitingN_dk alive _ τ

/-- `committedHere` then `checkWaiting` from `σ1`, with the earlier outputs `os`. -/
theorem commit_chain_dk {W : InstId → InstRec C → Prop} (hW : WClosed W) {τ σ1 : RState C}
    (hS : DK W τ σ1) (x : InstId) (alive : Nat → Bool) {os : List (Out C)}
    (hos : ∀ o ∈ os, NoRok o ∨ o ∈ (committedHere σ1 x).2 ∨
      o ∈ (checkWaiting (committedHere σ1 x).1 alive).2) :
    DKP W τ ((checkWaiting (committedHere σ1 x).1 alive).1, os) := by
  have hcw := DKP.seq noW_closed (committedHere_dk σ1 x) (checkWaiting_dk (committedHere σ1 x).1 alive)
  refine DKP.chain hW hS hcw (fun o ho => ?_)
  rcases hos o ho with h | h | h
  · exact Or.inl h
  · exact Or.inr (List.mem_append_left _ h)
  · exact Or.inr (List.mem_append_right _ h)

theorem validateHere_dk (τ : RState C) (x : InstId) (b : Int) (cmds : List C)
    (seq : Int) (deps : List Int) :
    DK NoW τ (validateHere τ x b cmds seq deps).1 ∧
      (∀ o ∈ (validateHere τ x b cmds seq deps).2.2, NoRok o) := by
  unfold validateHere
  dsimp only
  have h1 := (DK.refl NoW τ).getOrDefault x
  have h2 := Mono.getOrDefault_snd_eq τ x
  refine ⟨((h1.setInst_same noW_closed h2 _ (by rfl) (by rfl) (by rfl)).bumpCrt _ _).updateConflicts _ _ _, ?_⟩
  intro o ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  subst ho; exact noRok_ev (fun _ h => by cases h)

theorem waitingK_dk {τ σ : RState C} (h : DK NoW τ σ) (x : InstId) (k : Int) :
    DK NoW τ (wK σ x k) := by
  unfold wK
  split
  · rename_i r hr
    split
    · exact h.setInst_same noW_closed hr _ (by rfl) (by rfl) (by rfl)
    · exact h
  · exact h

/-! ## The handlers without an exception -/

theorem hValidate_dk (τ : RState C) (m : Accept C) : DKP NoW τ (hValidate τ m) := by
  unfold hValidate
  dsimp only
  have h0 := ((DK.refl NoW τ).bumpRecv m.ballot).getOrDefault m.x
  split
  · exact DKP.nil h0
  · have hv := validateHere_dk (getOrDefault (τ.bumpRecv m.ballot) m.x).1 m.x m.ballot m.command
      m.seq m.deps
    refine ⟨h0.trans noW_closed hv.1, fun o ho => ?_⟩
    rcases List.mem_append.mp ho with ho | ho
    · exact hv.2 o ho
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho; exact noRok_send (fun _ h => by cases h)

theorem hWaiting_dk (τ : RState C) (alive : Nat → Bool) (m : Waiting) :
    DKP NoW τ (hWaiting τ alive m) := by
  unfold hWaiting
  dsimp only
  split
  · exact DKP.nil (DK.refl NoW τ)
  · have h1 := (DK.refl NoW τ).getOrDefault m.x
    have h2 := Mono.getOrDefault_snd_eq τ m.x
    have h3 : DK NoW τ (if m.k > (getOrDefault τ m.x).2.waitingK then
        (getOrDefault τ m.x).1.setInst m.x { (getOrDefault τ m.x).2 with waitingK := m.k }
        else (getOrDefault τ m.x).1) := by
      split
      · exact h1.setInst_same noW_closed h2 _ (by rfl) (by rfl) (by rfl)
      · exact h1
    exact DKP.of noW_closed h3 (checkWaiting_dk _ alive)

theorem hAcceptReply_dk {τ : RState C} (hP : PSt τ) (hB : BalSt τ) (alive : Nat → Bool)
    (m : AcceptReply) : DKP NoW τ (hAcceptReply τ alive m) := by
  unfold hAcceptReply
  split
  · exact DKP.nil (DK.refl NoW τ)
  · rename_i r hr
    split
    · exact DKP.nil (DK.refl NoW τ)
    · rename_i lb hlb
      have h0 := (DK.refl NoW τ).bumpRecv m.ballot
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      dsimp only
      split
      · exact DKP.nil h0
      rename_i hc1
      split
      · exact DKP.nil h0
      rename_i hc2
      split
      · exact DKP.nil h0
      split
      · simp only [not_or, ne_eq, Decidable.not_not] at hc1
        have hnp := not_prep hP hr hlb (by rw [hc1.1]; decide)
        have hbl : r.bal = lb.lastTriedBallot := by
          have := ((hB m.x r hr).2.1 lb hlb).2.1; omega
        refine commit_chain_dk noW_closed (h0.setInst_own m.x _ _ (by rfl) (by exact hnp) (by exact hbl)) m.x alive
          (fun o ho => ?_)
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with ((ho | ho) | ho) | ho
        · subst ho; exact Or.inl (noRok_ev (fun _ h => by cases h))
        · exact Or.inr (Or.inl ho)
        · exact Or.inl (noRok_sendAll (fun _ h => by cases h) o ho)
        · exact Or.inr (Or.inr ho)
      · exact DKP.nil (h0.setInst_lb noW_closed hr' hlb _ _ (by rfl) (by rfl) (by rfl) (fun h => by exact h) (by rfl) (by exact List.prefix_refl _))

theorem hPreAcceptReply_dk {τ : RState C} (hP : PSt τ) (alive : Nat → Bool)
    (m : PreAcceptReply) : DKP NoW τ (hPreAcceptReply τ alive m) := by
  unfold hPreAcceptReply
  split
  · exact DKP.nil (DK.refl NoW τ)
  · rename_i r hr
    split
    · exact DKP.nil (DK.refl NoW τ)
    · rename_i lb hlb
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have h0 := (DK.refl NoW τ).bumpRecv m.ballot
      dsimp only
      split
      · exact DKP.nil h0
      split
      · exact DKP.nil h0
      split
      · exact DKP.nil h0
      rename_i hbal
      split
      · exact DKP.nil h0
      split
      · exact DKP.nil h0
      rename_i hst
      have hnp : lb.preparing = false := not_prep hP hr hlb (fun he => hst (by
        rw [he]; exact ⟨by decide, by decide⟩))
      have hbl : r.bal = lb.lastTriedBallot := by
        simp only [not_or, ne_eq, Decidable.not_not] at hbal; exact hbal.1
      split
      · refine commit_chain_dk noW_closed (h0.setInst_own m.x _ _ (by rfl) (by exact hnp) (by exact hbl)) m.x alive
          (fun o ho => ?_)
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with (((ho | ho) | ho) | ho) | ho
        · subst ho; exact Or.inl (noRok_ev (fun _ h => by cases h))
        · subst ho; exact Or.inl (noRok_ev (fun _ h => by cases h))
        · exact Or.inr (Or.inl ho)
        · exact Or.inr (Or.inr ho)
        · exact Or.inl (noRok_sendAll (fun _ h => by cases h) o ho)
      split
      · refine ⟨h0.setInst_own m.x _ _ (by rfl) (by exact hnp) (by exact hbl), fun o ho => ?_⟩
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with ho | ho
        · subst ho; exact noRok_ev (fun _ h => by cases h)
        · exact noRok_sendAll (fun _ h => by cases h) o ho
      · exact DKP.nil (h0.setInst_lb noW_closed hr' hlb _ _ (by rfl) (by rfl) (by rfl) (fun h => by exact h) (by rfl) (by exact List.prefix_refl _))

/-- `hValidateOK`'s wait (l. 67-68). -/
theorem wait_tail_dk {τ σ : RState C} (hS : DK NoW τ σ) (x : InstId) (k : Int)
    (alive : Nat → Bool) (e : Ev C) (he : ∀ m, e ≠ .selfReply m) :
    DKP NoW τ ((checkWaiting { wK σ x k with waitingRecoveries := (wK σ x k).waitingRecoveries ++ [x] }
        alive).1,
      [.ev e] ++ ((List.range nR).filter (· ≠ (wK σ x k).id)).map
        (fun q => Out.send q (.waiting ⟨x, k⟩)) ++
      (checkWaiting { wK σ x k with waitingRecoveries := (wK σ x k).waitingRecoveries ++ [x] }
        alive).2) := by
  rw [List.append_assoc]
  refine DKP.chain noW_closed ((waitingK_dk hS x k).waitingRecoveries _) (checkWaiting_dk _ alive)
    (fun o ho => ?_)
  rcases List.mem_append.mp ho with ho | ho
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; subst ho
    exact Or.inl (noRok_ev he)
  · rcases List.mem_append.mp ho with ho | ho
    · simp only [List.mem_map] at ho; obtain ⟨q, _, rfl⟩ := ho
      exact Or.inl (noRok_send (fun _ h => by cases h))
    · exact Or.inr ho

theorem hValidateOK_dk (τ : RState C) (alive : Nat → Bool) (m : ValidateOK) :
    DKP NoW τ (hValidateOK τ alive m) := by
  unfold hValidateOK
  dsimp only
  have h0 := (DK.refl NoW τ).bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact DKP.nil (h0.trans noW_closed (recoveryLB_dk_of hr))
  · obtain ⟨he, r, hrr, hlb, -, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hm := h0.modLb noW_closed m.x (fun _ => { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv })
      (fun r0 lb0 h1 h2 => by
        rw [hrr] at h1; cases h1; rw [hlb] at h2; cases h2; exact ⟨id, rfl, List.prefix_refl _⟩)
    split
    · exact DKP.nil h0
    split
    · exact DKP.nil h0
    split
    · exact DKP.nil hm
    have hm2 := hm.modLb_flags noW_closed m.x (fun lb => { lb with validating := false })
      (fun _ => ⟨id, rfl, rfl⟩)
    split
    · exact DKP.of noW_closed hm2 (recoveryAccept_dk _ alive m.x _ _ _ _)
    split
    · exact DKP.of noW_closed hm2 (recoveryAccept_dk _ alive m.x _ _ _ _)
    have hm3 := hm2.modLb_flags noW_closed m.x (fun lb => { lb with waiting := true })
      (fun _ => ⟨id, rfl, rfl⟩)
    exact wait_tail_dk hm3 m.x _ alive _ (fun _ h => by cases h)

theorem hPreAccept_dk (τ : RState C) (m : PreAccept C) : DKP NoW τ (hPreAccept τ m) := by
  unfold hPreAccept
  dsimp only
  have h0 := (((DK.refl NoW τ).bumpRecv m.ballot).bumpCrt m.x.q m.x.i).getOrDefault m.x
  split
  · exact DKP.nil h0
  · refine ⟨(h0.setInst_undec _ _ ?_).updateConflicts _ _ _, fun o ho => ?_⟩
    · dsimp only; split
      · exact paeq_lt_acc
      · exact pa_lt_acc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · exact noRok_ev (fun _ h => by cases h)
      · exact noRok_send (fun _ h => by cases h)

theorem hPropose_dk (τ : RState C) (alive : Nat → Bool) (props : List (Proposal C)) :
    DKP NoW τ (hPropose τ alive props) := by
  unfold hPropose
  split
  · exact DKP.nil (DK.refl NoW τ)
  · unfold startPhase1
    dsimp only
    refine ⟨DK.updateConflicts (DK.setInst_undec ((DK.refl NoW τ).crtSet _) _ _ pa_lt_acc) _ _ _,
      fun o ho => ?_⟩
    simp only [List.cons_append, List.nil_append, List.mem_cons] at ho
    rcases ho with rfl | ho
    · exact noRok_ev (fun _ h => by cases h)
    · exact noRok_sendAll (fun _ h => by cases h) o ho

/-- The Validate phase's core (l. 58). -/
theorem rfq_val_core_dk {τ σa : RState C} (hS : DK NoW τ σa) (alive : Nat → Bool) (x : InstId)
    (b : Int) (cmd : List C) (seq : Int) (deps : List Int) (sends : List (Out C))
    (hs : ∀ o ∈ sends, NoRok o) :
    DKP NoW τ
      ((hValidateOK (validateHere σa x b cmd seq deps).1 alive
        (validateHere σa x b cmd seq deps).2.1).1,
      (validateHere σa x b cmd seq deps).2.2 ++ sends ++
        (hValidateOK (validateHere σa x b cmd seq deps).1 alive
          (validateHere σa x b cmd seq deps).2.1).2) := by
  have hv := validateHere_dk σa x b cmd seq deps
  have hw := hValidateOK_dk (validateHere σa x b cmd seq deps).1 alive
    (validateHere σa x b cmd seq deps).2.1
  refine DKP.seq noW_closed (σ1 := (validateHere σa x b cmd seq deps).1)
    ⟨hS.trans noW_closed hv.1, fun o ho => ?_⟩ hw
  rcases List.mem_append.mp ho with ho | ho
  · exact hv.2 o ho
  · exact hs o ho

theorem recoverFromQuorum_dk (τ : RState C) (alive : Nat → Bool) (x : InstId) :
    DKP NoW τ (recoverFromQuorum τ alive x) := by
  unfold recoverFromQuorum
  rcases hl : (τ.inst x).bind (·.lb) with _ | lb0
  · exact DKP.nil (DK.refl NoW τ)
  obtain ⟨r, hr, hrl⟩ := bind_lb_some hl
  dsimp only
  split
  · exact recoveryCommit_dk τ alive x _ _ _
  split
  · exact recoveryAccept_dk τ alive x _ _ _ _
  split
  · exact recoveryAccept_dk τ alive x _ _ _ _
  split
  · exact recoveryAccept_dk τ alive x _ _ _ _
  split
  · exact recoveryAccept_dk τ alive x _ _ _ _
  refine rfq_val_core_dk ((DK.refl NoW τ).modLb noW_closed x _ (fun r1 lb1 h1 h2 => by
      rw [hr] at h1; cases h1; rw [hrl] at h2; cases h2; exact ⟨id, rfl, List.prefix_refl _⟩))
    alive x _ _ _ _ _ ?_
  intro o ho
  simp only [List.mem_map] at ho
  obtain ⟨e, _, rfl⟩ := ho
  exact noRok_send (fun _ h => by cases h)

theorem hPrepareReply_dk (τ : RState C) (alive : Nat → Bool) (m : PrepareReply C) :
    DKP NoW τ (hPrepareReply τ alive m) := by
  unfold hPrepareReply
  dsimp only
  have h0 := (DK.refl NoW τ).bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact DKP.nil (h0.trans noW_closed (recoveryLB_dk_of hr))
  · obtain ⟨he, r, hrr, hlb, -, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hm := h0.modLb noW_closed m.x (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] })
      (fun r0 lb0 h1 h2 => by
        rw [hrr] at h1; cases h1; rw [hlb] at h2; cases h2
        exact ⟨id, rfl, List.prefix_append _ _⟩)
    split
    · exact DKP.nil h0
    split
    · exact DKP.nil h0
    split
    · exact DKP.of noW_closed hm (checkWaiting_dk _ alive)
    split
    · exact DKP.nil hm
    have hm2 := hm.modLb_flags noW_closed m.x
      (fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length })
      (fun _ => ⟨fun h => (by cases h), rfl, rfl⟩)
    exact DKP.seq noW_closed (DKP.of noW_closed hm2 (recoverFromQuorum_dk _ alive m.x))
      (checkWaiting_dk _ alive)

/-! ## The handlers with an exception -/

theorem getOrDefault_cases (σ : RState C) (x : InstId) :
    σ.inst x = some (getOrDefault σ x).2 ∨
      (σ.inst x = none ∧ (getOrDefault σ x).2 = newInstanceDefault) := by
  unfold getOrDefault; split <;> simp_all

/-- `hAccept`/`hCommit`: the instance at the message's ballot, no `preparing` bookkeeping there. -/
def Wa (m : Accept C) : InstId → InstRec C → Prop := fun x r =>
  x = m.x ∧ r.bal = m.ballot ∧
    ∀ lb, r.lb = some lb → lb.preparing = true → lb.lastTriedBallot ≠ m.ballot

theorem wa_closed (m : Accept C) : WClosed (Wa (C := C) m) := by
  intro x r1 r ⟨hx, hb, hl⟩ hb' hlc
  refine ⟨hx, hb'.trans hb, fun lb hlb hp => ?_⟩
  obtain ⟨lb0, h0, hp0, ht, -⟩ := hlc.back hlb
  rw [ht]; exact hl lb0 h0 (hp0 hp)

theorem dkrec_wa {τ σ0 : RState C} (m : Accept C)
    (H : ∀ r lb, τ.inst m.x = some r → r.lb = some lb → lb.preparing = true →
      lb.lastTriedBallot ≠ m.ballot)
    (r : InstRec C) (hr : r.lb = (getOrDefault σ0 m.x).2.lb) (hb : r.bal = m.ballot)
    (hi : σ0.inst = τ.inst) : DKrec (Wa m) τ m.x r := by
  refine Or.inr (Or.inr (Or.inr ⟨rfl, hb, fun lb hl hp => ?_⟩))
  rw [hr] at hl
  rcases getOrDefault_cases σ0 m.x with h | ⟨_, h⟩
  · rw [hi] at h; exact H _ lb h hl hp
  · rw [h] at hl; simp [newInstanceDefault] at hl

theorem hAccept_dk (τ : RState C) (m : Accept C)
    (H : ∀ r lb, τ.inst m.x = some r → r.lb = some lb → lb.preparing = true →
      lb.lastTriedBallot ≠ m.ballot) : DKP (Wa m) τ (hAccept τ m) := by
  unfold hAccept
  dsimp only
  have h0 := (((DK.refl (Wa m) τ).bumpRecv m.ballot).bumpCrt m.x.q m.x.i).getOrDefault m.x
  split
  · exact DKP.nil h0
  · split
    · refine ⟨h0, fun o ho => ?_⟩
      simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho; exact noRok_send (fun _ h => by cases h)
    · refine ⟨(h0.setInst _ _ (dkrec_wa m H _ (by rfl) (by rfl) (by simp))).updateConflicts _ _ _,
        fun o ho => ?_⟩
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at ho
      rcases ho with rfl | rfl
      · exact noRok_ev (fun _ h => by cases h)
      · exact noRok_send (fun _ h => by cases h)

theorem hCommit_dk (τ : RState C) (alive : Nat → Bool) (m : Accept C)
    (H : ∀ r lb, τ.inst m.x = some r → r.lb = some lb → lb.preparing = true →
      lb.lastTriedBallot ≠ m.ballot) : DKP (Wa m) τ (hCommit τ alive m) := by
  unfold hCommit
  dsimp only
  have h0 := (((DK.refl (Wa m) τ).bumpCrt m.x.q m.x.i).bumpRecv m.ballot).getOrDefault m.x
  split
  · exact DKP.nil h0
  · split
    · exact DKP.nil h0
    · refine commit_chain_dk (wa_closed m)
        ((h0.setInst _ _ (dkrec_wa m H _ (by rfl) (by rfl) (by simp))).updateConflicts _ _ _)
        m.x alive (fun o ho => ?_)
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with (ho | ho) | ho
      · subst ho; exact Or.inl (noRok_ev (fun _ h => by cases h))
      · exact Or.inr (Or.inl ho)
      · exact Or.inr (Or.inr ho)

/-- A RecoverOK's fields are the sender's record of its instance in `σ`. -/
def RokSt (σ : RState C) (e : PrepareReply C) : Prop :=
  ∃ r, σ.inst e.x = some r ∧ r.status = e.status ∧ r.vbal = e.vballot ∧ r.bal = e.ballot

def RokOut (σ : RState C) (o : Out C) : Prop :=
  ∀ e, ((∃ q, o = .send q (.prepareReply e)) ∨ o = .ev (.selfReply e)) → RokSt σ e

theorem rokSt_setInst (σ : RState C) (x : InstId) (r : InstRec C) (e : PrepareReply C)
    (hx : e.x = x) (hs : r.status = e.status) (hv : r.vbal = e.vballot) (hb : r.bal = e.ballot) :
    RokSt (σ.setInst x r) e := ⟨r, by rw [hx]; simp, hs, hv, hb⟩

theorem NoRok.rokOut {o : Out C} (h : NoRok o) (σ : RState C) : RokOut σ o := by
  intro e he
  rcases he with ⟨q, rfl⟩ | rfl
  · exact absurd rfl (h.1 q e)
  · exact absurd rfl (h.2 e)

/-- `hPrepare`: a raised promise. -/
def Wp (τ : RState C) (m : Prepare) : InstId → InstRec C → Prop := fun x r =>
  x = m.x ∧ r.bal = m.ballot ∧ (∀ r0, τ.inst m.x = some r0 → r0.bal < m.ballot) ∧
    ∀ lb, r.lb = some lb → lb.lastTriedBallot < m.ballot

theorem wp_closed (τ : RState C) (m : Prepare) : WClosed (Wp τ m) := by
  intro x r1 r ⟨hx, hb, h0, hl⟩ hb' hlc
  refine ⟨hx, hb'.trans hb, h0, fun lb hlb => ?_⟩
  obtain ⟨lb0, h0', -, ht, -⟩ := hlc.back hlb
  rw [ht]; exact hl lb0 h0'

theorem hPrepare_dk {τ : RState C} (hB : BalSt τ) (m : Prepare) :
    DK (Wp τ m) τ (hPrepare τ m).1 ∧ ∀ o ∈ (hPrepare τ m).2, RokOut (hPrepare τ m).1 o := by
  unfold hPrepare
  dsimp only
  have h0 := ((DK.refl (Wp τ m) τ).bumpRecv m.ballot).getOrDefault m.x
  split
  · exact ⟨h0, fun _ h => by cases h⟩
  · rename_i hlt
    refine ⟨h0.setInst _ _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, fun r0 hr0 => ?_, fun lb hl => ?_⟩))),
      fun o ho => ?_⟩
    · rcases getOrDefault_cases (τ.bumpRecv m.ballot) m.x with h | ⟨h, _⟩
      · simp only [bumpRecv_inst] at h; rw [hr0] at h; cases h; omega
      · simp only [bumpRecv_inst] at h; rw [hr0] at h; cases h
    · rcases getOrDefault_cases (τ.bumpRecv m.ballot) m.x with h | ⟨_, h⟩
      · simp only [bumpRecv_inst] at h
        have := ((hB m.x _ h).2.1 lb hl).2.1; omega
      · simp only at hl; rw [h] at hl; simp [newInstanceDefault] at hl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho
      intro e he
      rcases he with ⟨q, he⟩ | he
      · simp only [Out.send.injEq, Msg.prepareReply.injEq] at he
        obtain ⟨-, rfl⟩ := he
        exact rokSt_setInst _ _ _ _ rfl rfl rfl rfl
      · cases he

/-- `hRecover`: its own ballot, its own reply at the head. -/
def Wr (τ : RState C) (x0 : InstId) : InstId → InstRec C → Prop := fun x r =>
  x = x0 ∧ ownB τ.id r.bal ∧ ∀ lb, r.lb = some lb → lb.preparing = true →
    ∃ e, lb.prepareReplies.head? = some e ∧ stACCEPTED ≤ e.status

theorem wr_closed (τ : RState C) (x0 : InstId) : WClosed (Wr τ x0) := by
  intro x r1 r ⟨hx, hb, hl⟩ hb' hlc
  refine ⟨hx, hb' ▸ hb, fun lb hlb hp => ?_⟩
  obtain ⟨lb0, h0, hp0, -, hpre⟩ := hlc.back hlb
  obtain ⟨e, he, hs⟩ := hl lb0 h0 (hp0 hp)
  exact ⟨e, head_of_prefix hpre he, hs⟩

theorem hRecover_dk (τ : RState C) (hid : τ.id < nR) (alive : Nat → Bool) (x : InstId) :
    DK (Wr τ x) τ (hRecover τ alive x).1 ∧
      ∀ o ∈ (hRecover τ alive x).2, RokOut (hRecover τ alive x).1 o := by
  unfold hRecover
  have key : ∀ (τ0 : RState C) (r0 : InstRec C) (stop : Bool), DK (Wr τ x) τ τ0 → τ0.id = τ.id →
      τ0.inst x = some r0 →
      let p := (if stop = true then (τ0, ([] : List (Out C))) else
        match nextBallot τ0 r0.bal 0 with
        | none => (τ0, [])
        | some b =>
          (τ0.setInst x { r0 with bal := b, lb := some { (lbDefault : LbRec C) with
              clientProposals := r0.lb.bind (·.clientProposals), lastTriedBallot := b,
              prepareReplies := [recoverOK τ0 { r0 with bal := b } x], preparing := true } },
            [Out.ev (.selfReply (recoverOK τ0 { r0 with bal := b } x))] ++
              bcastPrepare τ0 alive x b))
      DK (Wr τ x) τ p.1 ∧ ∀ o ∈ p.2, RokOut p.1 o := by
    intro τ0 r0 stop h0 hid0 hr0
    split
    · exact ⟨h0, fun _ h => by cases h⟩
    · split
      · exact ⟨h0, fun _ h => by cases h⟩
      · rename_i b hb
        refine ⟨h0.setInst _ _ ?_, fun o ho => ?_⟩
        · by_cases hs : r0.status < stACCEPTED
          · exact Or.inl hs
          · refine Or.inr (Or.inr (Or.inr ⟨rfl, ?_, fun lb hl _ => ?_⟩))
            · have := nextBallot_own (hid0 ▸ hid) hb; rw [hid0] at this; exact this
            · simp only [Option.some.injEq] at hl; subst hl
              exact ⟨_, rfl, Nat.not_lt.mp hs⟩
        · simp only [List.cons_append, List.nil_append, List.mem_cons] at ho
          rcases ho with rfl | ho
          · intro e he
            rcases he with ⟨q, he⟩ | he
            · cases he
            · simp only [Out.ev.injEq, Ev.selfReply.injEq] at he; subst he
              exact rokSt_setInst _ _ _ _ rfl rfl rfl rfl
          · unfold bcastPrepare at ho
            exact (noRok_sendAll (fun _ h => by cases h) o ho).rokOut _
  rcases hh : τ.inst x with _ | r0
  · exact key _ _ _ ((DK.refl (Wr τ x) τ).setInst_undec _ _ none_lt_acc) rfl (by simp)
  · exact key _ _ _ (DK.refl (Wr τ x) τ) rfl hh

/-! ## The Validates: only to the quorum's acceptors, all undecided -/

theorem foldl_max_ge (Q : List (PrepareReply C)) (b0 : Int) :
    b0 ≤ Q.foldl (fun b e => max b (abal e.vballot)) b0 ∧
      ∀ e ∈ Q, abal e.vballot ≤ Q.foldl (fun b e => max b (abal e.vballot)) b0 := by
  induction Q generalizing b0 with
  | nil => exact ⟨Int.le_refl _, fun _ h => by cases h⟩
  | cons a Q ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (max b0 (abal a.vballot))
    refine ⟨by omega, fun e he => ?_⟩
    rcases he with rfl | he
    · omega
    · exact h2 e he

theorem foldl_max_att (Q : List (PrepareReply C)) (b0 : Int) :
    Q.foldl (fun b e => max b (abal e.vballot)) b0 = b0 ∨
      ∃ e ∈ Q, abal e.vballot = Q.foldl (fun b e => max b (abal e.vballot)) b0 := by
  induction Q generalizing b0 with
  | nil => exact Or.inl rfl
  | cons a Q ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rcases ih (max b0 (abal a.vballot)) with h | ⟨e, he, h⟩
    · rw [h]
      by_cases hm : abal a.vballot ≤ b0
      · exact Or.inl (by omega)
      · exact Or.inr ⟨a, Or.inl rfl, by omega⟩
    · exact Or.inr ⟨e, Or.inr he, h⟩

theorem abal_nonneg (v : Int) : 0 ≤ abal v := by
  unfold abal; split <;> omega

/-- Lines 53-55 did not fire and every reply satisfies A-rok 5: every reply is undecided. -/
theorem q_undecided (Q : List (PrepareReply C))
    (h5 : ∀ e ∈ Q, abal e.vballot > 0 → stACCEPTED ≤ e.status)
    (hm : ∀ e ∈ Q, abal e.vballot = bmaxOf Q → ¬ (stCOMMITTED ≤ e.status) ∧ e.status ≠ stACCEPTED) :
    ∀ e ∈ Q, e.status < stACCEPTED := by
  have hlt : ∀ e ∈ Q, abal e.vballot = bmaxOf Q → e.status < stACCEPTED := by
    intro e he hb
    have := hm e he hb
    simp only [stCOMMITTED, stACCEPTED] at this ⊢; omega
  intro e he
  by_cases hb : abal e.vballot = bmaxOf Q
  · exact hlt e he hb
  · have hge := (foldl_max_ge Q 0).2 e he
    have h0 := abal_nonneg e.vballot
    unfold bmaxOf at hb
    rcases foldl_max_att Q 0 with h | ⟨e', he', h'⟩
    · omega
    · have h5' := h5 e' he' (by omega)
      have := hlt e' he' h'
      simp only [stACCEPTED] at h5' this; omega

theorem noVal_any {σ : RState C} {os : List (Out C)} (h : ∀ o ∈ os, AccOut σ o ∧ NoVal o)
    {P : Nat → Accept C → Prop} : ∀ o ∈ os, ∀ q a, o = .send q (.validate a) → P q a := by
  intro o ho q a he
  have := (h o ho).2 q _ he
  simp [Msg.valX] at this

theorem noVal_ne {σ : RState C} {os : List (Out C)} (h : ∀ o ∈ os, AccOut σ o ∧ NoVal o) :
    ∀ o ∈ os, ∀ q a, o ≠ .send q (.validate a) := fun o ho q a he => noVal_any h o ho q a he (P := fun _ _ => False)

theorem modLb_id (σ : RState C) (x : InstId) (f : LbRec C → LbRec C) : (modLb σ x f).id = σ.id := by
  unfold modLb; repeat' split
  all_goals rfl

theorem validateHere_id (σ : RState C) (x : InstId) (b : Int) (cmds : List C) (seq : Int)
    (deps : List Int) : (validateHere σ x b cmds seq deps).1.id = σ.id := by
  simp [validateHere, getOrDefault_id]

theorem rfq_validates (τ : RState C) (alive : Nat → Bool) (x : InstId) (lb0 : LbRec C)
    (hl : (τ.inst x).bind (·.lb) = some lb0)
    (h5 : ∀ e ∈ lb0.prepareReplies.take lb0.qSize, abal e.vballot > 0 → stACCEPTED ≤ e.status) :
    ∀ o ∈ (recoverFromQuorum τ alive x).2, ∀ q a, o = .send q (.validate a) →
      ∃ e ∈ lb0.prepareReplies.take lb0.qSize, e.acceptorId = q ∧ q ≠ τ.id ∧
        e.status < stACCEPTED ∧ a.x = x ∧ a.ballot = lb0.lastTriedBallot := by
  unfold recoverFromQuorum
  rw [hl]
  dsimp only
  split
  · exact noVal_any (recoveryCommit_pk τ alive x _ _ _).2
  rename_i hc
  split
  · exact noVal_any (recoveryAccept_pk τ alive x _ _ _ _).2
  rename_i ha
  split
  · exact noVal_any (recoveryAccept_pk τ alive x _ _ _ _).2
  split
  · exact noVal_any (recoveryAccept_pk τ alive x _ _ _ _).2
  split
  · exact noVal_any (recoveryAccept_pk τ alive x _ _ _ _).2
  have hund := q_undecided _ h5 (fun e he hb => by
    rw [List.find?_eq_none] at hc ha
    have h1 := hc e (List.mem_filter.mpr ⟨he, by simpa [bmaxOf] using hb⟩)
    have h2 := ha e (List.mem_filter.mpr ⟨he, by simpa [bmaxOf] using hb⟩)
    simp only [decide_eq_true_eq] at h1 h2
    exact ⟨h1, h2⟩)
  intro o ho q a he
  rcases List.mem_append.mp ho with ho | ho
  · rcases List.mem_append.mp ho with ho | ho
    · exact absurd he (noVal_ne (validateHere_pk _ x _ _ _ _).2 o ho q a)
    · simp only [List.mem_map, List.mem_filter] at ho
      obtain ⟨e, ⟨he1, he2⟩, rfl⟩ := ho
      simp only [Out.send.injEq, Msg.validate.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp only [validateHere_id, modLb_id, decide_eq_true_eq, ne_eq] at he2
      exact ⟨e, he1, rfl, he2, hund e he1, rfl, rfl⟩
  · exact absurd he (noVal_ne (hValidateOK_pk _ alive _).2 o ho q a)

theorem hPrepareReply_validates (τ : RState C) (alive : Nat → Bool) (m : PrepareReply C)
    (h5 : ∀ r lb, τ.inst m.x = some r → r.lb = some lb → ∀ e ∈ lb.prepareReplies ++ [m],
      abal e.vballot > 0 → stACCEPTED ≤ e.status) :
    ∀ o ∈ (hPrepareReply τ alive m).2, ∀ q a, o = .send q (.validate a) →
      ∃ r lb, τ.inst m.x = some r ∧ r.lb = some lb ∧ lb.preparing = true ∧
        lb.lastTriedBallot = m.ballot ∧ ∃ e ∈ lb.prepareReplies ++ [m], e.acceptorId = q ∧
          q ≠ τ.id ∧ e.status < stACCEPTED ∧ a.x = m.x ∧ a.ballot = m.ballot := by
  unfold hPrepareReply
  dsimp only
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · intro o ho; cases ho
  · obtain ⟨he, r, hrr, hlb, hltb, -, -, -⟩ := recoveryLB_some hr
    subst he
    simp only [bumpRecv_inst] at hrr
    dsimp only
    split
    · intro o ho; cases ho
    split
    · intro o ho; cases ho
    split
    · exact noVal_any (checkWaiting_pk (C := C) _ alive).2
    split
    · intro o ho; cases ho
    rename_i hprep
    have hpr : lb.preparing = true := by
      cases hp : lb.preparing
      · simp [hp] at hprep
      · rfl
    have hl2 : ((model.modLb (model.modLb (τ.bumpRecv m.ballot) m.x (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] })) m.x (fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length })).inst m.x).bind (·.lb) = some { lb with prepareReplies := lb.prepareReplies ++ [m], preparing := false, qSize := (lb.prepareReplies ++ [m]).length } := by
      simp [model.modLb, hrr, hlb]
    have hv := rfq_validates _ alive m.x _ hl2 (by
      simp only [List.take_length]; exact h5 r lb hrr hlb)
    intro o ho q a he
    rcases List.mem_append.mp ho with ho | ho
    · obtain ⟨e, he1, h1, h2, h3, h4, h5⟩ := hv o ho q a he
      simp only [List.take_length] at he1
      simp only [modLb_id, bumpRecv_id] at h2
      exact ⟨r, lb, hrr, hlb, hpr, hltb, e, he1, h1, h2, h3, h4, h5.trans hltb⟩
    · exact absurd he (noVal_ne (checkWaiting_pk _ alive).2 o ho q a)

/-! ## The system invariant -/

/-- VU's invariants (the header). -/
structure VInv (S : Sys C) : Prop where
  rok5 : ∀ e, recReply S e → abal e.vballot > 0 → stACCEPTED ≤ e.status
  vc : ∀ i x r lb, (S.rs i).inst x = some r → r.lb = some lb → lb.preparing = true →
    r.bal ≤ lb.lastTriedBallot → stACCEPTED ≤ r.status →
    ∃ e, lb.prepareReplies.head? = some e ∧ stACCEPTED ≤ e.status
  rk : ∀ p l e r, (p, l, Msg.prepareReply e) ∈ S.sent → e.status < stACCEPTED →
    (S.rs p).inst e.x = some r → r.bal = e.ballot → stACCEPTED ≤ r.status →
    ownB p e.ballot ∨ ∃ fr m, (fr, p, m) ∈ S.sent ∧ Msg.accX m = some (e.x, e.ballot)
  vs : ∀ l p a, (l, p, Msg.validate a) ∈ S.sent →
    ∃ e, (p, l, Msg.prepareReply e) ∈ S.sent ∧ e.x = a.x ∧ e.ballot = a.ballot
  vm : ∀ l p a r, Msg.validate a ∈ S.net l p → (S.rs p).inst a.x = some r → r.bal = a.ballot →
    r.status < stACCEPTED

theorem ownB_inj {i j : Nat} {b : Int} (hi : ownB i b) (hj : ownB j b) : i = j := by
  unfold ownB at hi hj; rw [hi] at hj; exact_mod_cast hj

section
variable {S : Sys C} {i : Nat} {σ : RState C} {os : List (Out C)}

theorem mem_apply_sent {fr to : Nat} {m : Msg C} :
    (fr, to, m) ∈ (S.apply i σ os).sent ↔ (fr, to, m) ∈ S.sent ∨ (fr = i ∧ Out.send to m ∈ os) := by
  simp only [Sys.apply_sent, List.mem_append, List.mem_filterMap]
  constructor
  · rintro (h | ⟨o, ho, h⟩)
    · exact Or.inl h
    · cases o <;> simp [Out.sendOf] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact Or.inr ⟨rfl, ho⟩
  · rintro (h | ⟨rfl, ho⟩)
    · exact Or.inl h
    · exact Or.inr ⟨_, ho, rfl⟩

theorem mem_apply_evs {p : Nat} {e : Ev C} :
    (p, e) ∈ (S.apply i σ os).evs ↔ (p, e) ∈ S.evs ∨ (p = i ∧ Out.ev e ∈ os) := by
  simp only [Sys.apply_evs, List.mem_append, List.mem_filterMap]
  constructor
  · rintro (h | ⟨o, ho, h⟩)
    · exact Or.inl h
    · cases o <;> simp [Out.evOf] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr ⟨rfl, ho⟩
  · rintro (h | ⟨rfl, ho⟩)
    · exact Or.inl h
    · exact Or.inr ⟨_, ho, rfl⟩

theorem mem_apply_net {fr to : Nat} {m : Msg C} :
    m ∈ (S.apply i σ os).net fr to → m ∈ S.net fr to ∨ (fr = i ∧ Out.send to m ∈ os) := by
  simp only [Sys.apply_net, List.mem_append]
  rintro (h | h)
  · exact Or.inl h
  · split at h
    · exact Or.inr ⟨by assumption, mem_filterMap_sendTo h⟩
    · cases h

theorem apply_rs_eq (j : Nat) : (S.apply i σ os).rs j = if j = i then σ else S.rs j := by
  simp [upd_apply]

end

theorem VInv.apply {S : Sys C} (hI : VInv S) (i : Nat) {W : InstId → InstRec C → Prop}
    (σ : RState C) (os : List (Out C)) (hDK : DK W (S.rs i) σ)
    (hown : ∀ x r lb, σ.inst x = some r → r.lb = some lb → ownB i lb.lastTriedBallot)
    (hself : ∀ l a, Msg.validate a ∈ S.net l i → l ≠ i ∧ ownB l a.ballot)
    (habal : AbalSt σ) (hrok : ∀ o ∈ os, RokOut σ o)
    (hval : ∀ o ∈ os, ∀ q a, o = .send q (.validate a) → q ≠ i ∧
       (∃ e, (q, i, Msg.prepareReply e) ∈ S.sent ∧ e.x = a.x ∧ e.ballot = a.ballot) ∧
       ∀ r, (S.rs q).inst a.x = some r → r.bal = a.ballot → r.status < stACCEPTED)
    (hWvc : ∀ x r lb, σ.inst x = some r → W x r → r.lb = some lb → lb.preparing = true →
       r.bal ≤ lb.lastTriedBallot →
       ∃ e, lb.prepareReplies.head? = some e ∧ stACCEPTED ≤ e.status)
    (hWrk : ∀ x r l e, W x r → (i, l, Msg.prepareReply e) ∈ S.sent → e.x = x → r.bal = e.ballot →
       ownB i e.ballot ∨ ∃ fr m, (fr, i, m) ∈ (S.apply i σ os).sent ∧ Msg.accX m = some (x, e.ballot))
    (hWvm : ∀ x r l a, W x r → Msg.validate a ∈ S.net l i → a.x = x → r.bal = a.ballot → False) :
    VInv (S.apply i σ os) := by
  refine ⟨fun e he hpos => ?_, fun j x r lb hr hl hp hb hs => ?_,
    fun p l e r hsent hst hr hb hs => ?_, fun l p a hsent => ?_,
    fun l p a r hn hr hb => Nat.lt_of_not_le (fun hs => ?_)⟩
  · rcases he with ⟨fr, to, h⟩ | ⟨p, h⟩
    · rcases mem_apply_sent.mp h with h | ⟨rfl, ho⟩
      · exact hI.rok5 e (Or.inl ⟨fr, to, h⟩) hpos
      · obtain ⟨r, hr, hs, hv, -⟩ := hrok _ ho e (Or.inl ⟨to, rfl⟩)
        rw [← hs]; exact habal _ r hr (hv ▸ hpos)
    · rcases mem_apply_evs.mp h with h | ⟨rfl, ho⟩
      · exact hI.rok5 e (Or.inr ⟨p, h⟩) hpos
      · obtain ⟨r, hr, hs, hv, -⟩ := hrok _ ho e (Or.inr rfl)
        rw [← hs]; exact habal _ r hr (hv ▸ hpos)
  · rw [apply_rs_eq] at hr
    split at hr
    · rcases hDK x r hr with h | ⟨lb', hl', hp', -⟩ | ⟨r0, hr0, hb0, hs0, hl0⟩ | hw
      · exact absurd hs (Nat.not_le.mpr h)
      · rw [hl] at hl'; cases hl'; rw [hp] at hp'; cases hp'
      · obtain ⟨lb0, h0, hp0, ht, hpre⟩ := hl0.back hl
        obtain ⟨e, he, hse⟩ := hI.vc i x r0 lb0 hr0 h0 (hp0 hp) (by rw [hb0, ← ht]; exact hb) hs0
        exact ⟨e, head_of_prefix hpre he, hse⟩
      · exact hWvc x r lb hr hw hl hp hb
    · exact hI.vc j x r lb hr hl hp hb hs
  · rcases mem_apply_sent.mp hsent with hsent0 | ⟨rfl, ho⟩
    · rw [apply_rs_eq] at hr
      split at hr
      · rename_i hpi; subst hpi
        rcases hDK _ r hr with h | ⟨lb, hl, -, hbl⟩ | ⟨r0, hr0, hb0, hs0, -⟩ | hw
        · exact absurd hs (Nat.not_le.mpr h)
        · exact Or.inl (by rw [← hb, hbl]; exact hown _ r lb hr hl)
        · rcases hI.rk _ l e r0 hsent0 hst hr0 (hb0.trans hb) hs0 with h | ⟨fr, m, h1, h2⟩
          · exact Or.inl h
          · exact Or.inr ⟨fr, m, mem_apply_sent.mpr (Or.inl h1), h2⟩
        · exact hWrk _ r l e hw hsent0 rfl hb
      · rcases hI.rk p l e r hsent0 hst hr hb hs with h | ⟨fr, m, h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨fr, m, mem_apply_sent.mpr (Or.inl h1), h2⟩
    · obtain ⟨r', hr', hs', -, -⟩ := hrok _ ho e (Or.inl ⟨l, rfl⟩)
      simp only [apply_rs_eq, ↓reduceIte, hr', Option.some.injEq] at hr
      subst hr
      exact absurd hs (Nat.not_le.mpr (hs' ▸ hst))
  · rcases mem_apply_sent.mp hsent with h | ⟨rfl, ho⟩
    · obtain ⟨e, h1, h2, h3⟩ := hI.vs l p a h
      exact ⟨e, mem_apply_sent.mpr (Or.inl h1), h2, h3⟩
    · obtain ⟨-, ⟨e, h1, h2, h3⟩, -⟩ := hval _ ho p a rfl
      exact ⟨e, mem_apply_sent.mpr (Or.inl h1), h2, h3⟩
  · rcases mem_apply_net hn with hn0 | ⟨rfl, ho⟩
    · rw [apply_rs_eq] at hr
      split at hr
      · rename_i hpi; subst hpi
        rcases hDK _ r hr with h | ⟨lb, hl, -, hbl⟩ | ⟨r0, hr0, hb0, hs0, -⟩ | hw
        · exact absurd hs (Nat.not_le.mpr h)
        · obtain ⟨hne, hown'⟩ := hself l a hn0
          exact hne (ownB_inj hown' (by rw [← hb, hbl]; exact hown _ r lb hr hl))
        · exact absurd hs0 (Nat.not_le.mpr (hI.vm l _ a r0 hn0 hr0 (hb0.trans hb)))
        · exact hWvm _ r l a hw hn0 rfl hb
      · exact absurd hs (Nat.not_le.mpr (hI.vm l p a r hn0 hr hb))
    · obtain ⟨hpi, -, hund⟩ := hval _ ho p a rfl
      simp only [apply_rs_eq, hpi, ↓reduceIte] at hr
      exact absurd hs (Nat.not_le.mpr (hund r hr hb))

theorem VInv.of_inst {S S' : Sys C} (hI : VInv S) (hrs : ∀ j, (S'.rs j).inst = (S.rs j).inst)
    (hsent : S'.sent = S.sent) (hevs : S'.evs = S.evs)
    (hnet : ∀ fr to m, m ∈ S'.net fr to → m ∈ S.net fr to) : VInv S' := by
  refine ⟨fun e he hpos => ?_, fun j x r lb hr hl hp hb hs => ?_,
    fun p l e r hs1 hst hr hb hs => ?_, fun l p a hs1 => ?_, fun l p a r hn hr hb => ?_⟩
  · unfold recReply sentMsg evAt at he; rw [hsent, hevs] at he; exact hI.rok5 e he hpos
  · rw [hrs] at hr; exact hI.vc j x r lb hr hl hp hb hs
  · rw [hsent] at hs1 ⊢; rw [hrs] at hr; exact hI.rk p l e r hs1 hst hr hb hs
  · rw [hsent] at hs1 ⊢; exact hI.vs l p a hs1
  · rw [hrs] at hr; exact hI.vm l p a r (hnet _ _ _ hn) hr hb

theorem VInv.apply0 {S : Sys C} (hI : VInv S) (i : Nat) (σ : RState C) (os : List (Out C))
    (hk : DKP NoW (S.rs i) (σ, os)) (hnv : ∀ o ∈ os, NoVal o)
    (hown : ∀ x r lb, σ.inst x = some r → r.lb = some lb → ownB i lb.lastTriedBallot)
    (hself : ∀ l a, Msg.validate a ∈ S.net l i → l ≠ i ∧ ownB l a.ballot)
    (habal : AbalSt σ) : VInv (S.apply i σ os) :=
  hI.apply i σ os hk.1 hown hself habal (fun o ho => (hk.2 o ho).rokOut σ)
    (fun o ho q a he => absurd ((hnv o ho) q _ he) (by simp [Msg.valX]))
    (fun _ _ _ _ h => h.elim) (fun _ _ _ _ h => h.elim) (fun _ _ _ _ h => h.elim)

theorem accX_obal {m : Msg C} {y : InstId} {b : Int} (h : Msg.accX m = some (y, b)) :
    Msg.obal m = some b := by
  cases m <;> simp_all [Msg.accX, Msg.obal]

theorem net_drop_sub {S : Sys C} {fr to : Nat} {m : Msg C} {rest : List (Msg C)}
    (hnet : S.net fr to = m :: rest) (a c : Nat) :
    ({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C).net a c <+ S.net a c := by
  by_cases ha : a = fr
  · subst ha
    by_cases hc : c = to
    · subst hc; simp only [upd_same]; rw [hnet]; exact List.sublist_cons_self _ _
    · simp [upd_other _ _ _ _ hc]
  · simp [upd_other _ _ _ _ ha]

theorem self_of {S : Sys C} (hB : BallotInv S) (hSf : SelfInv S) (hO : OwnInv S) {i l : Nat}
    {a : Accept C} (h : Msg.validate a ∈ S.net l i) : l ≠ i ∧ ownB l a.ballot :=
  ⟨(hSf.msg l i _ (hB.net l i _ h)).1, hO.msg l i _ a.ballot (hB.net l i _ h) rfl⟩

theorem post_own {S0 : Sys C} {i : Nat} {σ : RState C} {os : List (Out C)}
    (hN' : NamesInv (S0.apply i σ os)) (hO' : OwnInv (S0.apply i σ os)) :
    ∀ x r lb, σ.inst x = some r → r.lb = some lb → ownB i lb.lastTriedBallot := by
  intro x r lb hr hl
  have h1 := (hO'.st i x r lb (by simp [hr]) hl).1
  have h2 := hN'.id i
  simp only [Sys.apply_rs, upd_same] at h1 h2
  rw [h2] at h1; exact h1

theorem post_abal {S0 : Sys C} {i : Nat} {σ : RState C} {os : List (Out C)}
    (hSt' : StatusInv (S0.apply i σ os)) : AbalSt σ := by
  have := hSt'.abal i; simpa using this

theorem post_bal {S0 : Sys C} {i : Nat} {σ : RState C} {os : List (Out C)}
    (hBl' : BalInv (S0.apply i σ os)) : BalSt σ := by
  have := hBl'.st i; simpa using this

theorem vInv_deliver {S : Sys C} (hN : NamesInv S) (hB : BallotInv S) (hSf : SelfInv S)
    (hO : OwnInv S) (hBl : BalInv S) (hP : PrepInv S) (hR : RepInv S) (hI : VInv S)
    (fr to : Nat) (alive : Nat → Bool) (m : Msg C) (rest : List (Msg C))
    (hnet : S.net fr to = m :: rest)
    (hown : ∀ x r lb, (hMsg (S.rs to) alive m).1.inst x = some r → r.lb = some lb →
      ownB to lb.lastTriedBallot)
    (habal : AbalSt (hMsg (S.rs to) alive m).1) (hbal' : BalSt (hMsg (S.rs to) alive m).1) :
    VInv (({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C).apply to
      (hMsg (S.rs to) alive m).1 (hMsg (S.rs to) alive m).2) := by
  have hsub := net_drop_sub hnet
  have hI0 : VInv ({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C) :=
    hI.of_inst (fun _ => rfl) rfl rfl (fun a c _ h => (hsub a c).subset h)
  have hself : ∀ l a, Msg.validate a ∈
      ({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C).net l to →
      l ≠ to ∧ ownB l a.ballot := fun l a h => self_of hB hSf hO ((hsub l to).subset h)
  have hmem : (fr, to, m) ∈ S.sent := hB.net fr to m (by rw [hnet]; exact List.mem_cons_self ..)
  have hidto := hN.id to
  -- no preparing bookkeeping of the instance at the ballot of an Accept or Commit from `fr`
  have hH : ∀ (am : Accept C), Msg.obal m = some am.ballot → ∀ r lb, (S.rs to).inst am.x = some r →
      r.lb = some lb → lb.preparing = true → lb.lastTriedBallot ≠ am.ballot := by
    intro am hob r lb hr hl _ heq
    have h1 := (hO.st to am.x r lb hr hl).1
    rw [hidto, heq] at h1
    exact (hSf.msg fr to _ hmem).1 (ownB_inj (hO.msg fr to _ am.ballot hmem hob) h1)
  -- an Accept or Commit from `fr` at the head: no Validate at its ballot behind it
  have hVm : ∀ (am : Accept C), Msg.accX m = some (am.x, am.ballot) → ∀ x (r : InstRec C) l a,
      x = am.x → r.bal = am.ballot → Msg.validate a ∈
        ({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C).net l to →
      a.x = x → r.bal = a.ballot → False := by
    intro am hacc x r l a hx hb hn hax hba
    have hsn := hB.net l to _ ((hsub l to).subset hn)
    have h1 := hO.msg l to _ a.ballot hsn rfl
    have h2 := hO.msg fr to _ am.ballot hmem (accX_obal hacc)
    have hl : l = fr := ownB_inj h1 (by rw [← hba, hb]; exact h2)
    subst hl
    have hrest : Msg.validate a ∈ rest := by simpa using hn
    refine hP.net l to ⟨m, .validate a, am.x, am.ballot, hacc, ?_, ?_⟩
    · simp only [Msg.valX, Option.some.injEq, Prod.mk.injEq]; exact ⟨hax.trans hx, hba.symm.trans hb⟩
    · rw [hnet]; exact List.Sublist.cons_cons _ (List.singleton_sublist.mpr hrest)
  cases m with
  | prepare pm =>
    have hk := hPrepare_dk (hBl.st to) pm
    have hnv := (hPrepare_pk (S.rs to) pm).2
    refine hI0.apply to _ _ hk.1 hown hself habal hk.2
      (fun o ho q a he => absurd ((hnv o ho).2 q _ he) (by simp [Msg.valX]))
      (fun x r lb _ ⟨_, hb, _, hlt⟩ hl _ hle => absurd (hlt lb hl) (by omega))
      (fun x r l e ⟨hx, hb, h0, _⟩ hs hex hbe => ?_) (fun x r l a ⟨hx, hb, h0, _⟩ hn hax hba => ?_)
    · obtain ⟨r0, hr0, hle⟩ := hBl.msg to l _ e.x e.ballot hs rfl
      rw [hex, hx] at hr0; have := h0 r0 hr0; omega
    · obtain ⟨e, he1, he2, he3⟩ := hI.vs l to a (hB.net l to _ ((hsub l to).subset hn))
      obtain ⟨r0, hr0, hle⟩ := hBl.msg to l _ e.x e.ballot he1 rfl
      rw [he2, hax, hx] at hr0; have := h0 r0 hr0; omega
  | accept am =>
    have hk := hAccept_dk (S.rs to) am (hH am rfl)
    have hnv := (hAccept_pk (S.rs to) am).2
    refine hI0.apply to _ _ hk.1 hown hself habal (fun o ho => (hk.2 o ho).rokOut _)
      (fun o ho q a he => absurd ((hnv o ho).2 q _ he) (by simp [Msg.valX]))
      (fun x r lb hr ⟨_, hb, hne⟩ hl hp hle => absurd (hne lb hl hp) (by
        have := ((hbal' x r hr).2.1 lb hl).2.1; omega))
      (fun x r l e ⟨hx, hb, _⟩ _ hex hbe => Or.inr ⟨fr, .accept am,
        mem_apply_sent.mpr (Or.inl hmem), by rw [hx, ← hbe, hb]; rfl⟩)
      (fun x r l a ⟨hx, hb, _⟩ hn hax hba => hVm am rfl x r l a hx hb hn hax hba)
  | commit am =>
    have hk := hCommit_dk (S.rs to) alive am (hH am rfl)
    have hnv := (hCommit_pk (S.rs to) alive am).2
    refine hI0.apply to _ _ hk.1 hown hself habal (fun o ho => (hk.2 o ho).rokOut _)
      (fun o ho q a he => absurd ((hnv o ho).2 q _ he) (by simp [Msg.valX]))
      (fun x r lb hr ⟨_, hb, hne⟩ hl hp hle => absurd (hne lb hl hp) (by
        have := ((hbal' x r hr).2.1 lb hl).2.1; omega))
      (fun x r l e ⟨hx, hb, _⟩ _ hex hbe => Or.inr ⟨fr, .commit am,
        mem_apply_sent.mpr (Or.inl hmem), by rw [hx, ← hbe, hb]; rfl⟩)
      (fun x r l a ⟨hx, hb, _⟩ hn hax hba => hVm am rfl x r l a hx hb hn hax hba)
  | prepareReply pm =>
    have hk := hPrepareReply_dk (S.rs to) alive pm
    have h5 : ∀ r lb, (S.rs to).inst pm.x = some r → r.lb = some lb →
        ∀ e ∈ lb.prepareReplies ++ [pm], abal e.vballot > 0 → stACCEPTED ≤ e.status := by
      intro r lb hr hl e he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨-, -, hprov⟩ := (hR.st to pm.x r lb hr hl).1 e he
        rcases hprov with ⟨-, hev⟩ | hs
        · exact hI.rok5 e (Or.inr ⟨to, hev⟩)
        · exact hI.rok5 e (Or.inl ⟨_, _, hs⟩)
      · simp only [List.mem_singleton] at he; subst he
        exact hI.rok5 _ (Or.inl ⟨fr, to, hmem⟩)
    refine hI0.apply to _ _ hk.1 hown hself habal (fun o ho => (hk.2 o ho).rokOut _)
      (fun o ho q a he => ?_) (fun _ _ _ _ h => h.elim) (fun _ _ _ _ h => h.elim)
      (fun _ _ _ _ h => h.elim)
    obtain ⟨r, lb, hr, hl, hp, hltb, e, he, hq, hqne, hst, hax, hab⟩ :=
      hPrepareReply_validates (S.rs to) alive pm h5 o ho q a he
    rw [hidto] at hqne
    have hprov : (q, to, Msg.prepareReply e) ∈ S.sent ∧ e.x = a.x ∧ e.ballot = a.ballot := by
      rcases List.mem_append.mp he with he | he
      · obtain ⟨h1, h2, hprov⟩ := (hR.st to pm.x r lb hr hl).1 e he
        rcases hprov with ⟨hacc, -⟩ | hs
        · exact absurd (hq ▸ hacc) hqne
        · exact ⟨hq ▸ hs, h1.trans hax.symm, by rw [h2, hltb, hab]⟩
      · simp only [List.mem_singleton] at he; subst he
        have hfr : e.acceptorId = fr := (hSf.msg fr to _ hmem).2 _ rfl
        exact ⟨by rw [← hq, hfr]; exact hmem, hax.symm, hab.symm⟩
    refine ⟨hqne, ⟨e, hprov⟩, fun r' hr' hb' => Nat.lt_of_not_le (fun hs' => ?_)⟩
    have hownto : ownB to a.ballot := by
      have := (hO.st to pm.x r lb hr hl).1; rw [hidto, hltb, ← hab] at this; exact this
    rcases hI.rk q to e r' hprov.1 hst (by rw [hprov.2.1]; exact hr') (by rw [hb', hprov.2.2])
      hs' with hown' | ⟨fr', m', h1, h2⟩
    · exact hqne (ownB_inj (hprov.2.2 ▸ hown') hownto)
    · have hfr' : fr' = to := ownB_inj (hO.msg fr' q m' e.ballot h1 (accX_obal h2))
        (hprov.2.2 ▸ hownto)
      subst hfr'
      refine hP.msg fr' q m' e.x e.ballot h1 h2 lb.status ⟨r, lb, ?_, hl, hp, ?_, rfl⟩
      · rw [hprov.2.1, hax]; exact hr
      · rw [hltb, ← hab, hprov.2.2]
  | preAccept pm =>
    exact hI0.apply0 to _ _ (hPreAccept_dk (S.rs to) pm)
      (fun o ho => ((hPreAccept_pk (S.rs to) pm).2 o ho).2) hown hself habal
  | preAcceptReply pm =>
    exact hI0.apply0 to _ _ (hPreAcceptReply_dk (hP.st to) alive pm)
      (fun o ho => ((hPreAcceptReply_pk (hP.st to) alive pm).2 o ho).2) hown hself habal
  | acceptReply am =>
    exact hI0.apply0 to _ _ (hAcceptReply_dk (hP.st to) (hBl.st to) alive am)
      (fun o ho => ((hAcceptReply_pk (hP.st to) alive am).2 o ho).2) hown hself habal
  | validate am =>
    exact hI0.apply0 to _ _ (hValidate_dk (S.rs to) am)
      (fun o ho => ((hValidate_pk (S.rs to) am).2 o ho).2) hown hself habal
  | validateOK vm =>
    exact hI0.apply0 to _ _ (hValidateOK_dk (S.rs to) alive vm)
      (fun o ho => ((hValidateOK_pk (S.rs to) alive vm).2 o ho).2) hown hself habal
  | waiting w =>
    exact hI0.apply0 to _ _ (hWaiting_dk (S.rs to) alive w)
      (fun o ho => ((hWaiting_pk (S.rs to) alive w).2 o ho).2) hown hself habal

theorem vInv_step {S S' : Sys C} (hN : NamesInv S) (hB : BallotInv S) (hSf : SelfInv S)
    (hO : OwnInv S) (hBl : BalInv S) (hP : PrepInv S) (hR : RepInv S)
    (hN' : NamesInv S') (hO' : OwnInv S') (hSt' : StatusInv S') (hBl' : BalInv S')
    (hI : VInv S) (hs : Step S S') : VInv S' := by
  cases hs with
  | propose i alive props hi _ _ =>
    exact hI.apply0 i _ _ (hPropose_dk (S.rs i) alive props)
      (fun o ho => ((hPropose_pk (S.rs i) alive props).2 o ho).2) (post_own hN' hO')
      (fun l a h => self_of hB hSf hO h) (post_abal hSt')
  | deliver fr to alive m rest _ hnet =>
    exact vInv_deliver hN hB hSf hO hBl hP hR hI fr to alive m rest hnet (post_own hN' hO')
      (post_abal hSt') (post_bal hBl')
  | lose fr to m rest hnet =>
    exact hI.of_inst (fun _ => rfl) rfl rfl (fun a c _ h => (net_drop_sub hnet a c).subset h)
  | recover i alive x hi _ _ =>
    have hid : (S.rs i).id < nR := by rw [hN.id i]; exact hi
    have hk := hRecover_dk (S.rs i) hid alive x
    have hnv := (hRecover_fresh (S.rs i) alive x).2
    refine hI.apply i _ _ hk.1 (post_own hN' hO') (fun l a h => self_of hB hSf hO h)
      (post_abal hSt') hk.2 (fun o ho q a he => absurd ((hnv o ho).2 q _ he) (by simp [Msg.valX]))
      (fun _ _ lb _ ⟨_, _, hh⟩ hl hp _ => hh lb hl hp)
      (fun _ r _ e ⟨_, ho, _⟩ _ _ hbe => Or.inl (by rw [hN.id i, hbe] at ho; exact ho))
      (fun _ r l a ⟨_, ho, _⟩ hn _ hba => ?_)
    obtain ⟨hne, h1⟩ := self_of hB hSf hO hn
    rw [hN.id i, hba] at ho
    exact hne (ownB_inj h1 ho)
  | beLeader i _ =>
    refine hI.of_inst (fun j => ?_) rfl rfl (fun _ _ _ h => h)
    by_cases h : j = i
    · subst h; simp
    · simp [upd_other _ _ _ _ h]

theorem vInv_init (t : Bool) : VInv (Sys.init (C := C) t) := by
  refine ⟨fun e he _ => ?_, fun i x r lb h => by simp [Sys.init, RState.init] at h,
    fun p l e r h => by simp [Sys.init] at h, fun l p a h => by simp [Sys.init] at h,
    fun l p a r h => by simp [Sys.init] at h⟩
  rcases he with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [Sys.init, evAt] at h

theorem Reachable.step {S S' : Sys C} (hR : Reachable S) (hs : Step S S') : Reachable S' := by
  obtain ⟨t, h⟩ := hR; exact ⟨t, Reach.step _ _ _ h hs⟩

/-- Every reachable system satisfies `VInv`. -/
theorem vInv_reachable : ∀ S : Sys C, Reachable S → VInv S :=
  reachable_induction _ vInv_init (fun S S' hR hI hs =>
    vInv_step (namesInv_reachable S hR) (ballotInv_reachable S hR) (selfInv_reachable S hR)
      (ownInv_reachable S hR) (balInv_reachable S hR) (prepInv_reachable S hR)
      (repInv_reachable S hR) (namesInv_reachable S' (hR.step hs))
      (ownInv_reachable S' (hR.step hs)) (statusInv_reachable S' (hR.step hs))
      (balInv_reachable S' (hR.step hs)) hI hs)

/-- **A-rok 5** (plan §11.2): a RecoverOK, sent or the recovering replica's own, with
`abal vballot > 0` reports a status ACCEPTED or above. -/
theorem rok5_reachable (S : Sys C) (hR : Reachable S) :
    ∀ e, recReply S e → abal e.vballot > 0 → stACCEPTED ≤ e.status :=
  (vInv_reachable S hR).rok5

/-- **VU, a member of the quorum** (`hValidate`): a pending Validate `(x, b)` meets its
receiver's instance undecided when the receiver is promised exactly `b`. -/
theorem vu_member (S : Sys C) (hR : Reachable S) :
    ∀ l p a r, Msg.validate a ∈ S.net l p → (S.rs p).inst a.x = some r → r.bal = a.ballot →
      r.status < stACCEPTED :=
  (vInv_reachable S hR).vm

/-- **VU, the coordinator** (`recoverFromQuorum`'s own `validateHere`): a `preparing` bookkeeping
promised at most its ballot, whose replies are all undecided, has its instance undecided. -/
theorem vu_coord (S : Sys C) (hR : Reachable S) :
    ∀ i x r lb, (S.rs i).inst x = some r → r.lb = some lb → lb.preparing = true →
      r.bal ≤ lb.lastTriedBallot → (∀ e ∈ lb.prepareReplies, e.status < stACCEPTED) →
      r.status < stACCEPTED := by
  intro i x r lb hr hl hp hb hall
  refine Nat.lt_of_not_le (fun hs => ?_)
  obtain ⟨e, he, hse⟩ := (vInv_reachable S hR).vc i x r lb hr hl hp hb hs
  have := hall e (List.mem_of_mem_head? he)
  omega

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

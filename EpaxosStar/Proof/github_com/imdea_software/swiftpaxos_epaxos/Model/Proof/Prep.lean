/-
The Validate phase and the streams (notes/epaxos-optimized-quorum-plan.md §11.5, item 2's VU
prerequisites):

* **`PrepInv.msg`** ("once `l` sent an Accept or Commit `(x, b)`, its bookkeeping of `x` is past
  l. 58 at `b`"): no replica holds a bookkeeping of `x` still `preparing` at a ballot `b` at which
  it has sent an Accept or a Commit for `x`. A bookkeeping becomes `preparing` only in `hRecover`, at
  a ballot above the instance's promise (so above every ballot the replica sent anything at,
  A-bal), and every Accept/Commit is sent with the bookkeeping of its instance not `preparing`.
* **`PrepInv.net`** (the stream order): in a stream `net l p`, no Validate `(x, b)` is queued behind
  an Accept or Commit `(x, b)`. Validates are sent only by `recoverFromQuorum`, from
  `hPrepareReply` with the bookkeeping `preparing` at `b` before the step, so no Accept/Commit
  `(x, b)` was sent before it (the first item), and in the step's outputs the Validates come before
  every Accept/Commit.

Proved in the style of `Own.lean` (`PK`, outputs judged at the final state).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Self

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

open scoped List

/-- `σ` holds a bookkeeping of `x` that is `preparing` at ballot `b`, with status `s`. -/
def PrepAt (σ : RState C) (x : InstId) (b : Int) (s : Nat) : Prop :=
  ∃ r lb, σ.inst x = some r ∧ r.lb = some lb ∧ lb.preparing = true ∧ lb.lastTriedBallot = b ∧
    lb.status = s

/-- No bookkeeping of `x` is `preparing`. -/
def NoPrep (σ : RState C) (x : InstId) : Prop := ∀ b s, ¬ PrepAt σ x b s

/-- A `preparing` bookkeeping has status NONE. -/
def PSt (σ : RState C) : Prop := ∀ x b s, PrepAt σ x b s → s = stNONE

/-- Every `preparing` bookkeeping of `σ` was one of `τ`'s. -/
def PrepKeep (τ σ : RState C) : Prop := ∀ x b s, PrepAt σ x b s → PrepAt τ x b s

/-- The instance and ballot of an Accept or Commit. -/
def Msg.accX : Msg C → Option (InstId × Int)
  | .accept a => some (a.x, a.ballot)
  | .commit a => some (a.x, a.ballot)
  | _ => none

/-- The instance and ballot of a Validate. -/
def Msg.valX : Msg C → Option (InstId × Int)
  | .validate a => some (a.x, a.ballot)
  | _ => none

/-- An output's Accept or Commit leaves its instance's bookkeeping not `preparing` in `σ`. -/
def AccOut (σ : RState C) (o : Out C) : Prop :=
  ∀ q m y b, o = .send q m → Msg.accX m = some (y, b) → NoPrep σ y

/-- An output is not a Validate. -/
def NoVal (o : Out C) : Prop := ∀ q m, o = .send q m → Msg.valX m = none

/-- A handler result with no Validate. -/
def PK (τ : RState C) (p : RState C × List (Out C)) : Prop :=
  PrepKeep τ p.1 ∧ ∀ o ∈ p.2, AccOut p.1 o ∧ NoVal o

/-! ## Primitives -/

theorem PrepAt.of_inst {σ σ' : RState C} (he : σ'.inst = σ.inst) {x : InstId} {b : Int} {s : Nat}
    (h : PrepAt σ' x b s) : PrepAt σ x b s := by
  obtain ⟨r, lb, hr, h1⟩ := h; rw [he] at hr; exact ⟨r, lb, hr, h1⟩

namespace PrepKeep

variable {τ σ υ : RState C}

theorem refl (σ : RState C) : PrepKeep σ σ := fun _ _ _ h => h

theorem trans (h : PrepKeep τ σ) (h' : PrepKeep σ υ) : PrepKeep τ υ :=
  fun x b s hp => h x b s (h' x b s hp)

theorem of_inst (h : PrepKeep τ σ) {σ' : RState C} (he : σ'.inst = σ.inst) : PrepKeep τ σ' :=
  fun x b s hp => h x b s (hp.of_inst he)

theorem bumpRecv (h : PrepKeep τ σ) (b : Int) : PrepKeep τ (σ.bumpRecv b) := h.of_inst (by simp)
theorem bumpCrt (h : PrepKeep τ σ) (q : Nat) (n : Int) : PrepKeep τ (σ.bumpCrt q n) :=
  h.of_inst (by simp)
theorem updateConflicts (h : PrepKeep τ σ) (cmds : List C) (x : InstId) (seq : Int) :
    PrepKeep τ (model.updateConflicts σ cmds x seq) := h.of_inst rfl
theorem waitingRecoveries (h : PrepKeep τ σ) (l : List InstId) :
    PrepKeep τ { σ with waitingRecoveries := l } := h.of_inst rfl
theorem crtSet (h : PrepKeep τ σ) (f : Nat → Int) : PrepKeep τ { σ with crtInstance := f } :=
  h.of_inst rfl

theorem setInst (h : PrepKeep τ σ) (x : InstId) (r' : InstRec C)
    (hr : ∀ lb', r'.lb = some lb' → lb'.preparing = true →
      PrepAt σ x lb'.lastTriedBallot lb'.status) : PrepKeep τ (σ.setInst x r') := by
  intro y b s ⟨r, lb, hy, hl, hp, hb, hs⟩
  by_cases hyx : y = x
  · subst hyx
    simp only [setInst_inst, upd_same, Option.some.injEq] at hy
    subst hy
    have := hr lb hl hp; rw [hb, hs] at this; exact h y b s this
  · simp only [setInst_inst, upd_other _ _ _ _ hyx] at hy
    exact h y b s ⟨r, lb, hy, hl, hp, hb, hs⟩

theorem setInst_np (h : PrepKeep τ σ) (x : InstId) (r' : InstRec C)
    (hr : ∀ lb', r'.lb = some lb' → lb'.preparing = false) : PrepKeep τ (σ.setInst x r') :=
  h.setInst x r' (fun lb' hl hp => by rw [hr lb' hl] at hp; cases hp)

theorem setInst_lb (h : PrepKeep τ σ) {x : InstId} {r0 : InstRec C} {lb0 : LbRec C}
    (hx : σ.inst x = some r0) (hl0 : r0.lb = some lb0) (r' : InstRec C) (lb' : LbRec C)
    (hl : r'.lb = some lb') (hp : lb'.preparing = true → lb0.preparing = true)
    (hb : lb'.lastTriedBallot = lb0.lastTriedBallot) (hs : lb'.status = lb0.status) :
    PrepKeep τ (σ.setInst x r') :=
  h.setInst x r' (fun lb2 h2 hp2 => by
    rw [hl] at h2; cases h2; rw [hb, hs]; exact ⟨r0, lb0, hx, hl0, hp hp2, rfl, rfl⟩)

theorem setInst_keep (h : PrepKeep τ σ) {x : InstId} {r0 : InstRec C}
    (hx : σ.inst x = some r0) (r' : InstRec C) (hl : r'.lb = r0.lb) : PrepKeep τ (σ.setInst x r') :=
  h.setInst x r' (fun lb2 h2 hp2 => ⟨r0, lb2, hx, hl ▸ h2, hp2, rfl, rfl⟩)

theorem getOrDefault (h : PrepKeep τ σ) (x : InstId) : PrepKeep τ (model.getOrDefault σ x).1 := by
  unfold model.getOrDefault
  split
  · exact h
  · exact h.setInst_np _ _ (fun lb h' => by simp [newInstanceDefault] at h')

theorem modLb (h : PrepKeep τ σ) (x : InstId) (f : LbRec C → LbRec C)
    (hf : ∀ r lb, σ.inst x = some r → r.lb = some lb → ((f lb).preparing = true →
      lb.preparing = true) ∧ (f lb).lastTriedBallot = lb.lastTriedBallot ∧
      (f lb).status = lb.status) : PrepKeep τ (model.modLb σ x f) := by
  unfold model.modLb
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      obtain ⟨h1, h2, h3⟩ := hf r lb hr hlb
      exact h.setInst_lb hr hlb _ _ rfl h1 h2 h3
    · exact h
  · exact h

/-- `modLb` with a function that clears or keeps the flags, keeping the ballot and status. -/
theorem modLb_flags (h : PrepKeep τ σ) (x : InstId) (f : LbRec C → LbRec C)
    (hf : ∀ lb, ((f lb).preparing = true → lb.preparing = true) ∧
      (f lb).lastTriedBallot = lb.lastTriedBallot ∧ (f lb).status = lb.status) :
    PrepKeep τ (model.modLb σ x f) := h.modLb x f (fun _ lb _ _ => hf lb)

end PrepKeep

theorem NoPrep.back {σ σ' : RState C} (hk : PrepKeep σ σ') {x : InstId} (h : NoPrep σ x) :
    NoPrep σ' x := fun b s hp => h b s (hk x b s hp)

theorem noPrep_setInst (σ : RState C) (x : InstId) (r' : InstRec C)
    (hl : ∀ lb, r'.lb = some lb → lb.preparing = false) : NoPrep (σ.setInst x r') x := by
  intro b s ⟨r, lb, hr, hlb, hp, _⟩
  simp only [setInst_inst, upd_same, Option.some.injEq] at hr
  subst hr; rw [hl lb hlb] at hp; cases hp

theorem noPrep_rec (σ : RState C) (x : InstId) (r' : InstRec C) (q : Nat) (n : Int) (cmds : List C)
    (y : InstId) (seq : Int) (hl : ∀ lb, r'.lb = some lb → lb.preparing = false) :
    NoPrep (updateConflicts ((σ.setInst x r').bumpCrt q n) cmds y seq) x :=
  fun b s hp => noPrep_setInst σ x r' hl b s (hp.of_inst (by simp))

theorem AccOut.back {σ σ' : RState C} (hk : PrepKeep σ σ') {o : Out C} (h : AccOut σ o) :
    AccOut σ' o := fun q m y b ho hm => (h q m y b ho hm).back hk

theorem accOut_ev {σ : RState C} (e : Ev C) : AccOut σ (.ev e) := fun _ _ _ _ h => by cases h
theorem noVal_ev (e : Ev C) : NoVal (C := C) (.ev e) := fun _ _ h => by cases h
theorem accOut_rep {σ : RState C} (p : Proposal C) : AccOut σ (.repropose p) :=
  fun _ _ _ _ h => by cases h
theorem noVal_rep (p : Proposal C) : NoVal (C := C) (.repropose p) := fun _ _ h => by cases h

/-- A send of neither an Accept, a Commit nor a Validate. -/
theorem out_plain {σ : RState C} {q : Nat} {m : Msg C} (ha : Msg.accX m = none)
    (hv : Msg.valX m = none) : AccOut σ (.send q m) ∧ NoVal (.send q m) :=
  ⟨fun _ _ _ _ ho hm => (by cases ho; rw [ha] at hm; cases hm), fun _ _ ho => (by cases ho; exact hv)⟩

/-- A broadcast of an Accept or Commit of `x`. -/
theorem out_bcast {σ : RState C} {x : InstId} (hn : NoPrep σ x) {to : List Nat} {m : Msg C}
    (ha : ∀ y b, Msg.accX m = some (y, b) → y = x) (hv : Msg.valX m = none) :
    ∀ o ∈ sendAll to m, AccOut σ o ∧ NoVal o := by
  intro o ho
  obtain ⟨q, _, rfl⟩ := mem_sendAll.mp ho
  exact ⟨fun _ _ y b he hm => by cases he; rw [ha y b hm]; exact hn,
    fun _ _ he => by cases he; exact hv⟩

theorem out_bcastAcceptOf {σ τ : RState C} {x : InstId} (hn : NoPrep σ x) (alive : Nat → Bool)
    (lb : LbRec C) : ∀ o ∈ bcastAcceptOf τ alive x lb, AccOut σ o ∧ NoVal o := by
  unfold bcastAcceptOf
  exact out_bcast hn (fun y b h => by simp only [Msg.accX, Option.some.injEq, Prod.mk.injEq] at h
                                      exact h.1.symm) rfl

theorem out_bcastCommitOf {σ τ : RState C} {x : InstId} (hn : NoPrep σ x) (alive : Nat → Bool)
    (lb : LbRec C) : ∀ o ∈ bcastCommitOf τ alive x lb, AccOut σ o ∧ NoVal o := by
  unfold bcastCommitOf
  exact out_bcast hn (fun y b h => by simp only [Msg.accX, Option.some.injEq, Prod.mk.injEq] at h
                                      exact h.1.symm) rfl

namespace PK

variable {τ σ : RState C}

theorem of (h : PrepKeep τ σ) {p : RState C × List (Out C)} (hk : PK σ p) : PK τ p :=
  ⟨h.trans hk.1, hk.2⟩

theorem seq {σ1 σ2 : RState C} {o1 o2 : List (Out C)} (h1 : PK τ (σ1, o1)) (h2 : PK σ1 (σ2, o2)) :
    PK τ (σ2, o1 ++ o2) :=
  ⟨h1.1.trans h2.1, fun o ho => (List.mem_append.mp ho).elim
    (fun h => ⟨(h1.2 o h).1.back h2.1, (h1.2 o h).2⟩) (h2.2 o)⟩

theorem nil (h : PrepKeep τ σ) : PK τ (σ, []) := ⟨h, fun _ h => by cases h⟩

theorem chain {σ1 : RState C} (hS : PrepKeep τ σ1) {p : RState C × List (Out C)} (hp : PK σ1 p)
    {os : List (Out C)} (hos : ∀ o ∈ os, (AccOut p.1 o ∧ NoVal o) ∨ o ∈ p.2) : PK τ (p.1, os) :=
  ⟨hS.trans hp.1, fun o ho => (hos o ho).elim id (hp.2 o)⟩

end PK

/-! ## The building blocks -/

theorem committedHere_pk (τ : RState C) (x : InstId) : PK τ (committedHere τ x) := by
  unfold committedHere
  repeat' split
  all_goals first
    | exact PK.nil (PrepKeep.refl τ)
    | skip
  rename_i r hr _ _ lb hlb _ ps _
  refine ⟨(PrepKeep.refl τ).setInst_lb hr hlb _ _ rfl id rfl rfl, fun o ho => ?_⟩
  simp only [List.mem_map] at ho
  obtain ⟨p, _, rfl⟩ := ho
  exact ⟨accOut_rep p, noVal_rep p⟩

theorem recoveryAccept_pk (τ : RState C) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) (fv : Bool) :
    PK τ (recoveryAccept τ alive x cmds seq deps fv) := by
  unfold recoveryAccept
  split
  · split
    · dsimp only
      refine ⟨(((PrepKeep.refl τ).setInst_np _ _ (fun lb h => by
          simp only [Option.some.injEq] at h; subst h; rfl)).bumpCrt _ _).updateConflicts _ _ _,
        fun o ho => ?_⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with (ho | ho) | ho
      · subst ho; exact ⟨accOut_ev _, noVal_ev _⟩
      · split at ho
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; subst ho
          exact ⟨accOut_ev _, noVal_ev _⟩
        · cases ho
      · exact out_bcastAcceptOf (noPrep_rec _ _ _ _ _ _ _ _ (fun lb h => by
          simp only [Option.some.injEq] at h; subst h; rfl)) alive _ o ho
    · exact PK.nil (PrepKeep.refl τ)
  · exact PK.nil (PrepKeep.refl τ)

/-- `recoveryCommit`'s tail, from the state `σ1` after its write. -/
theorem rc_tail_pk {τ σ1 : RState C} (hS : PrepKeep τ σ1) (x : InstId) (hn : NoPrep σ1 x)
    (alive : Nat → Bool) (e : Ev C) (lb : LbRec C) :
    PK τ ((committedHere σ1 x).1,
      [.ev e] ++ (committedHere σ1 x).2 ++ bcastCommitOf (committedHere σ1 x).1 alive x lb) := by
  have hc := committedHere_pk σ1 x
  refine PK.chain hS hc (fun o ho => ?_)
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with (ho | ho) | ho
  · subst ho; exact Or.inl ⟨accOut_ev _, noVal_ev _⟩
  · exact Or.inr ho
  · exact Or.inl (out_bcastCommitOf (hn.back hc.1) alive _ o ho)

theorem recoveryCommit_pk (τ : RState C) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) :
    PK τ (recoveryCommit τ alive x cmds seq deps) := by
  unfold recoveryCommit
  split
  · split
    · dsimp only
      refine rc_tail_pk ((((PrepKeep.refl τ).setInst_np _ _ (fun lb h => by
          simp only [Option.some.injEq] at h; subst h; rfl)).bumpCrt _ _).updateConflicts _ _ _)
        x (noPrep_rec _ _ _ _ _ _ _ _ (fun lb h => by
          simp only [Option.some.injEq] at h; subst h; rfl)) alive _ _
    · exact PK.nil (PrepKeep.refl τ)
  · exact PK.nil (PrepKeep.refl τ)

theorem endWait_pk (τ : RState C) (alive : Nat → Bool) (x : InstId)
    {p : RState C × List (Out C)} (he : endWait τ alive x = some p) : PK τ p := by
  unfold endWait at he
  dsimp only at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (injection he with he; subst he
       first | exact recoveryCommit_pk τ alive x _ _ _ | exact recoveryAccept_pk τ alive x _ _ _ _)

theorem recoveryLB_pk (τ : RState C) (x : InstId) (b : Int) : PrepKeep τ (recoveryLB τ x b).1 := by
  rcases hh : recoveryLB τ x b with ⟨τ', _ | lb⟩
  · rcases recoveryLB_none hh with h | ⟨r, lb, hr, hlb, h⟩
    · rw [h]; exact PrepKeep.refl τ
    · rw [h]; exact (PrepKeep.refl τ).setInst_np _ _ (fun lb' h => by
        simp only [Option.some.injEq] at h; subst h; rfl)
  · rw [(recoveryLB_some hh).1]; exact PrepKeep.refl τ

theorem recoveryLB_pk_of {τ τ' : RState C} {x : InstId} {b : Int} {o : Option (LbRec C)}
    (hh : recoveryLB τ x b = (τ', o)) : PrepKeep τ τ' := by
  have := recoveryLB_pk τ x b; rw [hh] at this; exact this

theorem checkWaitingPass_pk (τ : RState C) (alive : Nat → Bool) :
    PK τ ((checkWaitingPass τ alive).1, (checkWaitingPass τ alive).2.1) := by
  unfold checkWaitingPass
  dsimp only
  have key := foldl_inv
    (fun acc : RState C × List (Out C) × List InstId × Bool => PK τ (acc.1, acc.2.1))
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
    τ.waitingRecoveries (τ, [], [], false) (PK.nil (PrepKeep.refl τ)) ?_
  · exact ⟨key.1.waitingRecoveries _, fun o ho => ⟨(key.2 o ho).1.back
      ((PrepKeep.refl _).waitingRecoveries _), (key.2 o ho).2⟩⟩
  · intro acc iid _ hacc
    rcases acc with ⟨σ1, outs, still, pr⟩
    dsimp only at hacc ⊢
    split
    · exact hacc
    · split
      · exact hacc
      · rcases hr : recoveryLB σ1 iid _ with ⟨σ2, _ | lb⟩
        · dsimp only
          exact ⟨hacc.1.trans (recoveryLB_pk_of hr), fun o ho =>
            ⟨(hacc.2 o ho).1.back (recoveryLB_pk_of hr), (hacc.2 o ho).2⟩⟩
        · dsimp only
          have he2 := (recoveryLB_some hr).1
          subst he2
          rcases he : endWait σ2 alive iid with _ | ⟨σ3, o⟩
          · exact hacc
          · dsimp only
            have hk := PK.seq hacc (endWait_pk σ2 alive iid he)
            have hm := (PrepKeep.refl σ3).modLb_flags iid (fun lb => { lb with waiting := false })
              (fun _ => ⟨id, rfl, rfl⟩)
            exact ⟨hk.1.trans hm, fun o ho => ⟨(hk.2 o ho).1.back hm, (hk.2 o ho).2⟩⟩

theorem checkWaitingN_pk (alive : Nat → Bool) (k : Nat) (τ : RState C) :
    PK τ (checkWaitingN alive k τ) := by
  induction k generalizing τ with
  | zero => exact PK.nil (PrepKeep.refl τ)
  | succ k ih =>
    unfold checkWaitingN
    dsimp only
    split
    · exact PK.seq (checkWaitingPass_pk τ alive) (ih _)
    · have := checkWaitingPass_pk τ alive
      simpa using this

theorem checkWaiting_pk (τ : RState C) (alive : Nat → Bool) : PK τ (checkWaiting τ alive) :=
  checkWaitingN_pk alive _ τ

/-- `committedHere` then `checkWaiting` from `σ1`, with the earlier outputs `os`. -/
theorem commit_chain_pk {τ σ1 : RState C} (hS : PrepKeep τ σ1) (x : InstId) (alive : Nat → Bool)
    {os : List (Out C)}
    (hos : ∀ o ∈ os, (AccOut σ1 o ∧ NoVal o) ∨ o ∈ (committedHere σ1 x).2 ∨
      o ∈ (checkWaiting (committedHere σ1 x).1 alive).2) :
    PK τ ((checkWaiting (committedHere σ1 x).1 alive).1, os) := by
  have hc := committedHere_pk σ1 x
  have hw := checkWaiting_pk (committedHere σ1 x).1 alive
  have hcw := PK.seq hc hw
  refine PK.chain hS hcw (fun o ho => ?_)
  rcases hos o ho with h | h | h
  · exact Or.inl ⟨h.1.back hcw.1, h.2⟩
  · exact Or.inr (List.mem_append_left _ h)
  · exact Or.inr (List.mem_append_right _ h)

theorem validateHere_pk (τ : RState C) (x : InstId) (b : Int) (cmds : List C)
    (seq : Int) (deps : List Int) :
    PrepKeep τ (validateHere τ x b cmds seq deps).1 ∧
      (∀ o ∈ (validateHere τ x b cmds seq deps).2.2, AccOut (validateHere τ x b cmds seq deps).1 o ∧
        NoVal o) := by
  unfold validateHere
  dsimp only
  have h1 := (PrepKeep.refl τ).getOrDefault x
  have h2 := Mono.getOrDefault_snd_eq τ x
  refine ⟨((h1.setInst_keep h2 _ (by rfl)).bumpCrt _ _).updateConflicts _ _ _, ?_⟩
  intro o ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  subst ho; exact ⟨accOut_ev _, noVal_ev _⟩

theorem waitingK_pk {τ σ : RState C} (h : PrepKeep τ σ) (x : InstId) (k : Int) :
    PrepKeep τ (wK σ x k) := by
  unfold wK
  split
  · rename_i r hr
    split
    · exact h.setInst_keep hr _ rfl
    · exact h
  · exact h

/-! ## The handlers (all but `hRecover` and `hPrepareReply`) -/

theorem hPrepare_pk (τ : RState C) (m : Prepare) : PK τ (hPrepare τ m) := by
  unfold hPrepare
  dsimp only
  have h0 := ((PrepKeep.refl τ).bumpRecv m.ballot).getOrDefault m.x
  have h2 := Mono.getOrDefault_snd_eq (τ.bumpRecv m.ballot) m.x
  split
  · exact PK.nil h0
  · refine ⟨h0.setInst_keep h2 _ (by rfl), fun o ho => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    subst ho; exact out_plain rfl rfl

theorem hValidate_pk (τ : RState C) (m : Accept C) : PK τ (hValidate τ m) := by
  unfold hValidate
  dsimp only
  have h0 := ((PrepKeep.refl τ).bumpRecv m.ballot).getOrDefault m.x
  split
  · exact PK.nil h0
  · have hv := validateHere_pk (getOrDefault (τ.bumpRecv m.ballot) m.x).1 m.x m.ballot m.command
      m.seq m.deps
    refine ⟨h0.trans hv.1, fun o ho => ?_⟩
    rcases List.mem_append.mp ho with ho | ho
    · exact hv.2 o ho
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho; exact out_plain rfl rfl

theorem hWaiting_pk (τ : RState C) (alive : Nat → Bool) (m : Waiting) :
    PK τ (hWaiting τ alive m) := by
  unfold hWaiting
  dsimp only
  split
  · exact PK.nil (PrepKeep.refl τ)
  · have h1 := (PrepKeep.refl τ).getOrDefault m.x
    have h2 := Mono.getOrDefault_snd_eq τ m.x
    have h3 : PrepKeep τ (if m.k > (getOrDefault τ m.x).2.waitingK then
        (getOrDefault τ m.x).1.setInst m.x { (getOrDefault τ m.x).2 with waitingK := m.k }
        else (getOrDefault τ m.x).1) := by
      split
      · exact h1.setInst_keep h2 _ rfl
      · exact h1
    exact PK.of h3 (checkWaiting_pk _ alive)

theorem hCommit_pk (τ : RState C) (alive : Nat → Bool) (m : Accept C) :
    PK τ (hCommit τ alive m) := by
  unfold hCommit
  dsimp only
  have h0 := (((PrepKeep.refl τ).bumpCrt m.x.q m.x.i).bumpRecv m.ballot).getOrDefault m.x
  have h2 := Mono.getOrDefault_snd_eq ((τ.bumpCrt m.x.q m.x.i).bumpRecv m.ballot) m.x
  split
  · exact PK.nil h0
  · split
    · exact PK.nil h0
    · refine commit_chain_pk ((h0.setInst_keep h2 _ (by rfl)).updateConflicts _ _ _) m.x alive
        (fun o ho => ?_)
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with (ho | ho) | ho
      · subst ho; exact Or.inl ⟨accOut_ev _, noVal_ev _⟩
      · exact Or.inr (Or.inl ho)
      · exact Or.inr (Or.inr ho)

theorem hAccept_pk (τ : RState C) (m : Accept C) : PK τ (hAccept τ m) := by
  unfold hAccept
  dsimp only
  have h0 := (((PrepKeep.refl τ).bumpRecv m.ballot).bumpCrt m.x.q m.x.i).getOrDefault m.x
  have h2 := Mono.getOrDefault_snd_eq ((τ.bumpRecv m.ballot).bumpCrt m.x.q m.x.i) m.x
  split
  · exact PK.nil h0
  · split
    · refine ⟨h0, fun o ho => ?_⟩
      simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho; exact out_plain rfl rfl
    · refine ⟨(h0.setInst_keep h2 _ (by rfl)).updateConflicts _ _ _, fun o ho => ?_⟩
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at ho
      rcases ho with rfl | rfl
      · exact ⟨accOut_ev _, noVal_ev _⟩
      · exact out_plain rfl rfl

/-- A bookkeeping whose status is not NONE is not `preparing` (from `PSt`). -/
theorem not_prep {τ : RState C} (hP : PSt τ) {x : InstId} {r : InstRec C} {lb : LbRec C}
    (hr : τ.inst x = some r) (hl : r.lb = some lb) (hs : lb.status ≠ stNONE) :
    lb.preparing = false := by
  cases hp : lb.preparing
  · rfl
  · exact absurd (hP x _ _ ⟨r, lb, hr, hl, hp, rfl, rfl⟩) hs

theorem hAcceptReply_pk {τ : RState C} (hP : PSt τ) (alive : Nat → Bool) (m : AcceptReply) :
    PK τ (hAcceptReply τ alive m) := by
  unfold hAcceptReply
  split
  · exact PK.nil (PrepKeep.refl τ)
  · rename_i r hr
    split
    · exact PK.nil (PrepKeep.refl τ)
    · rename_i lb hlb
      have h0 := (PrepKeep.refl τ).bumpRecv m.ballot
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      dsimp only
      split
      · exact PK.nil h0
      rename_i hc1
      split
      · exact PK.nil h0
      split
      · exact PK.nil h0
      split
      · simp only [not_or, ne_eq, Decidable.not_not] at hc1
        have hnp := not_prep hP hr hlb (by rw [hc1.1]; decide)
        refine commit_chain_pk (h0.setInst_np m.x _ (fun lb' h' => by
            simp only [Option.some.injEq] at h'; subst h'; exact hnp)) m.x alive (fun o ho => ?_)
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with ((ho | ho) | ho) | ho
        · subst ho; exact Or.inl ⟨accOut_ev _, noVal_ev _⟩
        · exact Or.inr (Or.inl ho)
        · exact Or.inl (out_bcastCommitOf (noPrep_setInst _ m.x _ (fun lb' h' => by
            simp only [Option.some.injEq] at h'; subst h'; exact hnp)) alive _ o ho)
        · exact Or.inr (Or.inr ho)
      · exact ⟨h0.setInst_lb hr' hlb _ _ rfl id rfl rfl, fun _ h => by cases h⟩

theorem hPreAcceptReply_pk {τ : RState C} (hP : PSt τ) (alive : Nat → Bool)
    (m : PreAcceptReply) : PK τ (hPreAcceptReply τ alive m) := by
  unfold hPreAcceptReply
  split
  · exact PK.nil (PrepKeep.refl τ)
  · rename_i r hr
    split
    · exact PK.nil (PrepKeep.refl τ)
    · rename_i lb hlb
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have h0 := (PrepKeep.refl τ).bumpRecv m.ballot
      dsimp only
      split
      · exact PK.nil h0
      split
      · exact PK.nil h0
      split
      · exact PK.nil h0
      split
      · exact PK.nil h0
      split
      · exact PK.nil h0
      rename_i hst
      have hnp : lb.preparing = false := not_prep hP hr hlb (fun he => hst (by
        rw [he]; exact ⟨by decide, by decide⟩))
      split
      · refine commit_chain_pk (h0.setInst_np m.x _ (fun lb' h' => by
            simp only [Option.some.injEq] at h'; subst h'; exact hnp)) m.x alive (fun o ho => ?_)
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with (((ho | ho) | ho) | ho) | ho
        · subst ho; exact Or.inl ⟨accOut_ev _, noVal_ev _⟩
        · subst ho; exact Or.inl ⟨accOut_ev _, noVal_ev _⟩
        · exact Or.inr (Or.inl ho)
        · exact Or.inr (Or.inr ho)
        · exact Or.inl (out_bcastCommitOf (noPrep_setInst _ m.x _ (fun lb' h' => by
            simp only [Option.some.injEq] at h'; subst h'; exact hnp)) alive _ o ho)
      split
      · refine ⟨h0.setInst_np m.x _ (fun lb' h' => by
            simp only [Option.some.injEq] at h'; subst h'; exact hnp), fun o ho => ?_⟩
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with ho | ho
        · subst ho; exact ⟨accOut_ev _, noVal_ev _⟩
        · exact out_bcastAcceptOf (noPrep_setInst _ m.x _ (fun lb' h' => by
            simp only [Option.some.injEq] at h'; subst h'; exact hnp)) alive _ o ho
      · exact ⟨h0.setInst_lb hr' hlb _ _ rfl id rfl rfl, fun _ h => by cases h⟩

/-- `hValidateOK`'s wait (l. 67-68). -/
theorem wait_tail_pk {τ σ : RState C} (hS : PrepKeep τ σ) (x : InstId) (k : Int)
    (alive : Nat → Bool) (e : Ev C) :
    PK τ ((checkWaiting { wK σ x k with waitingRecoveries := (wK σ x k).waitingRecoveries ++ [x] }
        alive).1,
      [.ev e] ++ ((List.range nR).filter (· ≠ (wK σ x k).id)).map
        (fun q => Out.send q (.waiting ⟨x, k⟩)) ++
      (checkWaiting { wK σ x k with waitingRecoveries := (wK σ x k).waitingRecoveries ++ [x] }
        alive).2) := by
  rw [List.append_assoc]
  refine PK.chain ((waitingK_pk hS x k).waitingRecoveries _) (checkWaiting_pk _ alive)
    (fun o ho => ?_)
  rcases List.mem_append.mp ho with ho | ho
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; subst ho
    exact Or.inl ⟨accOut_ev _, noVal_ev _⟩
  · rcases List.mem_append.mp ho with ho | ho
    · simp only [List.mem_map] at ho; obtain ⟨q, _, rfl⟩ := ho
      exact Or.inl (out_plain rfl rfl)
    · exact Or.inr ho

theorem hValidateOK_pk (τ : RState C) (alive : Nat → Bool) (m : ValidateOK) :
    PK τ (hValidateOK τ alive m) := by
  unfold hValidateOK
  dsimp only
  have h0 := (PrepKeep.refl τ).bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact PK.nil (h0.trans (recoveryLB_pk_of hr))
  · obtain ⟨he, r, hrr, hlb, -, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hm := h0.modLb m.x (fun _ => { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv })
      (fun r0 lb0 h1 h2 => by rw [hrr] at h1; cases h1; rw [hlb] at h2; cases h2; exact ⟨id, rfl, rfl⟩)
    split
    · exact PK.nil h0
    split
    · exact PK.nil h0
    split
    · exact PK.nil hm
    have hm2 := hm.modLb_flags m.x (fun lb => { lb with validating := false }) (fun _ => ⟨id, rfl, rfl⟩)
    split
    · exact PK.of hm2 (recoveryAccept_pk _ alive m.x _ _ _ _)
    split
    · exact PK.of hm2 (recoveryAccept_pk _ alive m.x _ _ _ _)
    have hm3 := hm2.modLb_flags m.x (fun lb => { lb with waiting := true }) (fun _ => ⟨id, rfl, rfl⟩)
    exact wait_tail_pk hm3 m.x _ alive _

theorem hPreAccept_pk (τ : RState C) (m : PreAccept C) : PK τ (hPreAccept τ m) := by
  unfold hPreAccept
  dsimp only
  have h0 := (((PrepKeep.refl τ).bumpRecv m.ballot).bumpCrt m.x.q m.x.i).getOrDefault m.x
  have h2 := Mono.getOrDefault_snd_eq ((τ.bumpRecv m.ballot).bumpCrt m.x.q m.x.i) m.x
  split
  · exact PK.nil h0
  · refine ⟨(h0.setInst_keep h2 _ (by rfl)).updateConflicts _ _ _, fun o ho => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact ⟨accOut_ev _, noVal_ev _⟩
    · exact out_plain rfl rfl

theorem hPropose_pk (τ : RState C) (alive : Nat → Bool) (props : List (Proposal C)) :
    PK τ (hPropose τ alive props) := by
  unfold hPropose
  split
  · exact PK.nil (PrepKeep.refl τ)
  · unfold startPhase1
    dsimp only
    refine ⟨PrepKeep.updateConflicts (PrepKeep.setInst_np ((PrepKeep.refl τ).crtSet _) _ _
        (fun lb' h' => by simp only [Option.some.injEq] at h'; subst h'; rfl)) _ _ _,
      fun o ho => ?_⟩
    simp only [List.cons_append, List.nil_append, List.mem_cons] at ho
    rcases ho with rfl | ho
    · exact ⟨accOut_ev _, noVal_ev _⟩
    · obtain ⟨q, _, rfl⟩ := mem_sendAll.mp ho
      exact out_plain rfl rfl

/-! ## `hRecover`: the one fresh `preparing` bookkeeping -/

/-- Every `preparing` bookkeeping of `σ` is one of `τ`'s, or new with status NONE at a ballot above
the instance's promise in `τ`. -/
def Fresh (τ σ : RState C) : Prop :=
  ∀ y b s, PrepAt σ y b s → PrepAt τ y b s ∨ (s = stNONE ∧ ∀ r0, τ.inst y = some r0 → r0.bal < b)

theorem PrepKeep.fresh {τ σ : RState C} (h : PrepKeep τ σ) : Fresh τ σ :=
  fun y b s hp => Or.inl (h y b s hp)

theorem hRecover_fresh (τ : RState C) (alive : Nat → Bool) (x : InstId) :
    Fresh τ (hRecover τ alive x).1 ∧
      ∀ o ∈ (hRecover τ alive x).2, AccOut (hRecover τ alive x).1 o ∧ NoVal o := by
  unfold hRecover
  have key : ∀ (τ0 : RState C) (r0 : InstRec C) (stop : Bool), PrepKeep τ τ0 →
      τ0.inst x = some r0 → (∀ r, τ.inst x = some r → r = r0) →
      let p := (if stop = true then (τ0, ([] : List (Out C))) else
        match nextBallot τ0 r0.bal 0 with
        | none => (τ0, [])
        | some b =>
          (τ0.setInst x { r0 with bal := b, lb := some { (lbDefault : LbRec C) with
              clientProposals := r0.lb.bind (·.clientProposals), lastTriedBallot := b,
              prepareReplies := [recoverOK τ0 { r0 with bal := b } x], preparing := true } },
            [Out.ev (.selfReply (recoverOK τ0 { r0 with bal := b } x))] ++
              bcastPrepare τ0 alive x b))
      Fresh τ p.1 ∧ ∀ o ∈ p.2, AccOut p.1 o ∧ NoVal o := by
    intro τ0 r0 stop h0 hr0 hrr
    split
    · exact ⟨h0.fresh, fun _ h => by cases h⟩
    · split
      · exact ⟨h0.fresh, fun _ h => by cases h⟩
      · rename_i b hb
        refine ⟨fun y b' s hp => ?_, fun o ho => ?_⟩
        · obtain ⟨r, lb, hy, hl, hpp, hbb, hs⟩ := hp
          by_cases hyx : y = x
          · subst hyx
            simp only [setInst_inst, upd_same, Option.some.injEq] at hy
            subst hy
            simp only [Option.some.injEq] at hl
            subst hl
            refine Or.inr ⟨hs.symm.trans rfl, fun r1 h1 => ?_⟩
            rw [hrr r1 h1]; rw [← hbb]; exact nextBallot_gt hb
          · simp only [setInst_inst, upd_other _ _ _ _ hyx] at hy
            exact Or.inl (h0 y b' s ⟨r, lb, hy, hl, hpp, hbb, hs⟩)
        · simp only [List.cons_append, List.nil_append, List.mem_cons] at ho
          rcases ho with rfl | ho
          · exact ⟨accOut_ev _, noVal_ev _⟩
          · unfold bcastPrepare at ho
            obtain ⟨q, _, rfl⟩ := mem_sendAll.mp ho
            exact out_plain rfl rfl
  rcases hh : τ.inst x with _ | r0
  · exact key _ _ _ ((PrepKeep.refl τ).setInst_np _ _ (fun lb h' => by simp [newInstanceDefault] at h'))
      (by simp) (fun r h => by rw [hh] at h; cases h)
  · exact key _ _ _ (PrepKeep.refl τ) hh (fun r h => by rw [hh] at h; cases h; rfl)

/-! ## `recoverFromQuorum` and `hPrepareReply`: the Validates first -/

/-- A handler result whose outputs are `A ++ B`: `A` holds no Accept or Commit and its Validates
satisfy `V`, `B` holds no Validate. -/
def RQ (τ : RState C) (V : InstId → Int → Prop) (p : RState C × List (Out C)) : Prop :=
  PrepKeep τ p.1 ∧ (∀ o ∈ p.2, AccOut p.1 o) ∧ ∃ A B, p.2 = A ++ B ∧
    (∀ o ∈ A, ∀ q m, o = .send q m → Msg.accX m = none) ∧
    (∀ o ∈ A, ∀ q m y b, o = .send q m → Msg.valX m = some (y, b) → V y b) ∧
    (∀ o ∈ B, NoVal o)

namespace RQ

variable {τ σ : RState C} {V : InstId → Int → Prop}

theorem of_pk {p : RState C × List (Out C)} (h : PK τ p) : RQ τ V p :=
  ⟨h.1, fun o ho => (h.2 o ho).1, [], p.2, rfl, fun _ h => (by cases h), fun _ h => (by cases h),
    fun o ho => (h.2 o ho).2⟩

theorem of (h : PrepKeep τ σ) {p : RState C × List (Out C)} (hk : RQ σ V p) : RQ τ V p :=
  ⟨h.trans hk.1, hk.2.1, hk.2.2⟩

theorem seq_pk {σ1 σ2 : RState C} {o1 o2 : List (Out C)} (h1 : RQ τ V (σ1, o1))
    (h2 : PK σ1 (σ2, o2)) : RQ τ V (σ2, o1 ++ o2) := by
  obtain ⟨hk, hacc, A, B, he, hA1, hA2, hB⟩ := h1
  refine ⟨hk.trans h2.1, fun o ho => (List.mem_append.mp ho).elim
    (fun h => (hacc o h).back h2.1) (fun h => (h2.2 o h).1), A, B ++ o2, ?_, hA1, hA2, ?_⟩
  · simp only at he; rw [he, List.append_assoc]
  · intro o ho; rcases List.mem_append.mp ho with h | h
    · exact hB o h
    · exact (h2.2 o h).2

theorem mono {V' : InstId → Int → Prop} (hV : ∀ y b, V y b → V' y b)
    {p : RState C × List (Out C)} (h : RQ τ V p) : RQ τ V' p := by
  obtain ⟨hk, hacc, A, B, he, hA1, hA2, hB⟩ := h
  exact ⟨hk, hacc, A, B, he, hA1, fun o ho q m y b h1 h2 => hV y b (hA2 o ho q m y b h1 h2), hB⟩

end RQ

/-- The Validate phase's core (l. 58): the coordinator's own validation, the Validates to the
quorum, then its own ValidateOK. -/
theorem rfq_val_core_rq {τ σa : RState C} (hS : PrepKeep τ σa) (alive : Nat → Bool) (x : InstId)
    (b : Int) (cmd : List C) (seq : Int) (deps : List Int) (sends : List (Out C))
    (hs : ∀ o ∈ sends, ∃ q a, o = .send q (.validate a) ∧ a.x = x ∧ a.ballot = b) :
    RQ τ (fun y b' => y = x ∧ b' = b)
      ((hValidateOK (validateHere σa x b cmd seq deps).1 alive
        (validateHere σa x b cmd seq deps).2.1).1,
      (validateHere σa x b cmd seq deps).2.2 ++ sends ++
        (hValidateOK (validateHere σa x b cmd seq deps).1 alive
          (validateHere σa x b cmd seq deps).2.1).2) := by
  have hv := validateHere_pk σa x b cmd seq deps
  have hw := hValidateOK_pk (validateHere σa x b cmd seq deps).1 alive
    (validateHere σa x b cmd seq deps).2.1
  refine RQ.seq_pk (σ1 := (validateHere σa x b cmd seq deps).1) ⟨hS.trans hv.1, fun o ho => ?_,
    _ ++ _, [], (List.append_nil _).symm, fun o ho q m he => ?_, fun o ho q m y b' he hm => ?_,
    fun _ h => by cases h⟩ hw
  · rcases List.mem_append.mp ho with ho | ho
    · exact (hv.2 o ho).1
    · obtain ⟨q, a, rfl, -, -⟩ := hs o ho
      exact fun _ _ _ _ he hm => by cases he; cases hm
  · rcases List.mem_append.mp ho with ho | ho
    · simp only [validateHere, List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho; cases he
    · obtain ⟨q', a, rfl, -, -⟩ := hs o ho; cases he; rfl
  · rcases List.mem_append.mp ho with ho | ho
    · simp only [validateHere, List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho; cases he
    · obtain ⟨q', a, rfl, hx, hb⟩ := hs o ho; cases he
      simp only [Msg.valX, Option.some.injEq, Prod.mk.injEq] at hm
      exact ⟨hm.1 ▸ hx, hm.2 ▸ hb⟩

theorem recoverFromQuorum_rq (τ : RState C) (alive : Nat → Bool) (x : InstId) (lb0 : LbRec C)
    (hl : (τ.inst x).bind (·.lb) = some lb0) :
    RQ τ (fun y b => y = x ∧ b = lb0.lastTriedBallot) (recoverFromQuorum τ alive x) := by
  unfold recoverFromQuorum
  rw [hl]
  obtain ⟨r, hr, hrl⟩ := bind_lb_some hl
  dsimp only
  split
  · exact RQ.of_pk (recoveryCommit_pk τ alive x _ _ _)
  split
  · exact RQ.of_pk (recoveryAccept_pk τ alive x _ _ _ _)
  split
  · exact RQ.of_pk (recoveryAccept_pk τ alive x _ _ _ _)
  split
  · exact RQ.of_pk (recoveryAccept_pk τ alive x _ _ _ _)
  split
  · exact RQ.of_pk (recoveryAccept_pk τ alive x _ _ _ _)
  refine rfq_val_core_rq ((PrepKeep.refl τ).modLb x _ (fun r1 lb1 h1 h2 => by
      rw [hr] at h1; cases h1; rw [hrl] at h2; cases h2; exact ⟨id, rfl, rfl⟩)) alive x _ _ _ _ _ ?_
  intro o ho
  simp only [List.mem_map] at ho
  obtain ⟨e, _, rfl⟩ := ho
  exact ⟨_, _, rfl, rfl, rfl⟩

theorem hPrepareReply_rq (τ : RState C) (alive : Nat → Bool) (m : PrepareReply C) :
    RQ τ (fun y b => ∃ s, PrepAt τ y b s) (hPrepareReply τ alive m) := by
  unfold hPrepareReply
  dsimp only
  have h0 := (PrepKeep.refl τ).bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact RQ.of_pk (PK.nil (h0.trans (recoveryLB_pk_of hr)))
  · obtain ⟨he, r, hrr, hlb, -, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hm := h0.modLb m.x (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] })
      (fun r0 lb0 h1 h2 => by rw [hrr] at h1; cases h1; rw [hlb] at h2; cases h2; exact ⟨id, rfl, rfl⟩)
    split
    · exact RQ.of_pk (PK.nil h0)
    split
    · exact RQ.of_pk (PK.nil h0)
    split
    · exact RQ.of_pk (PK.of hm (checkWaiting_pk _ alive))
    split
    · exact RQ.of_pk (PK.nil hm)
    rename_i hprep
    have hm2 := hm.modLb_flags m.x (fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length })
      (fun _ => ⟨fun h => (by cases h), rfl, rfl⟩)
    have hpr : lb.preparing = true := by
      cases hp : lb.preparing
      · simp [hp] at hprep
      · rfl
    have hl2 : ((model.modLb (model.modLb (τ.bumpRecv m.ballot) m.x (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] })) m.x (fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length })).inst m.x).bind (·.lb) = some { lb with prepareReplies := lb.prepareReplies ++ [m], preparing := false, qSize := (lb.prepareReplies ++ [m]).length } := by
      simp [model.modLb, hrr, hlb]
    refine RQ.seq_pk (RQ.of hm2 (RQ.mono ?_ (recoverFromQuorum_rq _ alive m.x _ hl2)))
      (checkWaiting_pk _ alive)
    rintro y b ⟨rfl, rfl⟩
    exact ⟨lb.status, r, lb, by simpa using hrr, hlb, hpr, rfl, rfl⟩

theorem hMsg_rq {τ : RState C} (hP : PSt τ) (alive : Nat → Bool) (m : Msg C) :
    RQ τ (fun y b => ∃ s, PrepAt τ y b s) (hMsg τ alive m) := by
  cases m with
  | prepare m => exact RQ.of_pk (hPrepare_pk τ m)
  | prepareReply m => exact hPrepareReply_rq τ alive m
  | preAccept m => exact RQ.of_pk (hPreAccept_pk τ m)
  | preAcceptReply m => exact RQ.of_pk (hPreAcceptReply_pk hP alive m)
  | accept m => exact RQ.of_pk (hAccept_pk τ m)
  | acceptReply m => exact RQ.of_pk (hAcceptReply_pk hP alive m)
  | commit m => exact RQ.of_pk (hCommit_pk τ alive m)
  | validate m => exact RQ.of_pk (hValidate_pk τ m)
  | validateOK m => exact RQ.of_pk (hValidateOK_pk τ alive m)
  | waiting m => exact RQ.of_pk (hWaiting_pk τ alive m)

/-! ## The system invariant -/

/-- A stream holding a Validate `(x, b)` behind an Accept or Commit `(x, b)`. -/
def BadStream (l : List (Msg C)) : Prop :=
  ∃ ma mv y b, Msg.accX ma = some (y, b) ∧ Msg.valX mv = some (y, b) ∧ [ma, mv] <+ l

/-- The Validate phase and the streams: `preparing` bookkeepings have status NONE; no replica
holds a bookkeeping of `x` `preparing` at a ballot `b` at which it sent an Accept or Commit for
`x`; no stream holds a Validate `(x, b)` behind an Accept or Commit `(x, b)`. -/
structure PrepInv (S : Sys C) : Prop where
  st : ∀ i, PSt (S.rs i)
  msg : ∀ i to m y b, (i, to, m) ∈ S.sent → Msg.accX m = some (y, b) → ∀ s, ¬ PrepAt (S.rs i) y b s
  net : ∀ fr to, ¬ BadStream (S.net fr to)

theorem pair_sub_append {α : Type} {a b : α} {l1 l2 : List α} (h : [a, b] <+ l1 ++ l2) :
    [a, b] <+ l1 ∨ (a ∈ l1 ∧ b ∈ l2) ∨ [a, b] <+ l2 := by
  obtain ⟨k1, k2, he, h1, h2⟩ := List.sublist_append_iff.mp h
  match k1, he with
  | [], he => simp only [List.nil_append] at he; subst he; exact Or.inr (Or.inr h2)
  | [x], he =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact Or.inr (Or.inl ⟨h1.subset (List.mem_singleton_self _),
      h2.subset (List.mem_singleton_self _)⟩)
  | [x, y], he =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact Or.inl h1
  | _ :: _ :: _ :: _, he => simp at he

theorem mem_filterMap_sendTo {os : List (Out C)} {to : Nat} {m : Msg C}
    (h : m ∈ os.filterMap (Out.sendTo to)) : Out.send to m ∈ os := by
  obtain ⟨o, ho, he⟩ := List.mem_filterMap.mp h
  cases o with
  | send t m' =>
    simp only [Out.sendTo] at he
    split at he
    · rename_i ht; cases he; subst ht; exact ho
    · cases he
  | repropose _ => simp [Out.sendTo] at he
  | ev _ => simp [Out.sendTo] at he

theorem accX_bal {m : Msg C} {y : InstId} {b : Int} (h : Msg.accX m = some (y, b)) :
    Msg.bal m = some (y, b) := by
  cases m <;> simp_all [Msg.accX, Msg.bal]

theorem PrepInv.apply {S : Sys C} (hI : PrepInv S) (i : Nat)
    (hheld : ∀ to m y b, (i, to, m) ∈ S.sent → Msg.accX m = some (y, b) → heldAt (S.rs i) y b)
    (hnet : ∀ to m, m ∈ S.net i to → (i, to, m) ∈ S.sent)
    (σ : RState C) (os : List (Out C)) (hF : Fresh (S.rs i) σ) (hacc : ∀ o ∈ os, AccOut σ o)
    (A B : List (Out C)) (he : os = A ++ B)
    (hA1 : ∀ o ∈ A, ∀ q m, o = .send q m → Msg.accX m = none)
    (hA2 : ∀ o ∈ A, ∀ q m y b, o = .send q m → Msg.valX m = some (y, b) →
      ∃ s, PrepAt (S.rs i) y b s)
    (hB : ∀ o ∈ B, NoVal o) : PrepInv (S.apply i σ os) := by
  refine ⟨fun j => ?_, fun j to m y b h hm s hp => ?_, fun fr to hbad => ?_⟩
  · simp only [Sys.apply_rs, upd_apply]; split
    · intro y b s hp
      rcases hF y b s hp with h | ⟨hs, _⟩
      · exact hI.st i y b s h
      · exact hs
    · exact hI.st j
  · simp only [Sys.apply_rs, upd_apply] at hp
    simp only [Sys.apply_sent, List.mem_append, List.mem_filterMap] at h
    rcases h with h | ⟨o, ho, h⟩
    · split at hp
      · rename_i hji; subst hji
        rcases hF y b s hp with h' | ⟨_, hlt⟩
        · exact hI.msg j to m y b h hm s h'
        · obtain ⟨r0, hr0, hb0⟩ := hheld to m y b h hm
          have := hlt r0 hr0; omega
      · exact hI.msg j to m y b h hm s hp
    · cases o <;> simp [Out.sendOf] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [ite_true] at hp
      exact hacc _ ho _ _ _ _ rfl hm b s hp
  · obtain ⟨ma, mv, y, b, ha, hv, hsub⟩ := hbad
    simp only [Sys.apply_net] at hsub
    split at hsub
    · rename_i hfi; subst hfi
      rcases pair_sub_append hsub with h | ⟨h1, h2⟩ | h
      · exact hI.net fr to ⟨ma, mv, y, b, ha, hv, h⟩
      · have h2' := mem_filterMap_sendTo h2
        rw [he] at h2'
        rcases List.mem_append.mp h2' with h2' | h2'
        · obtain ⟨s, hp⟩ := hA2 _ h2' _ _ y b rfl hv
          exact hI.msg fr to ma y b (hnet to ma h1) ha s hp
        · rw [hB _ h2' _ _ rfl] at hv; cases hv
      · rw [he, List.filterMap_append] at h
        rcases pair_sub_append h with h | ⟨h1, _⟩ | h
        · have := mem_filterMap_sendTo (h.subset (List.mem_cons_self ..))
          rw [hA1 _ this _ _ rfl] at ha; cases ha
        · have := mem_filterMap_sendTo h1
          rw [hA1 _ this _ _ rfl] at ha; cases ha
        · have := mem_filterMap_sendTo (h.subset (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
          rw [hB _ this _ _ rfl] at hv; cases hv
    · simp only [List.append_nil] at hsub
      exact hI.net fr to ⟨ma, mv, y, b, ha, hv, hsub⟩

theorem PrepInv.of_net {S S' : Sys C} (hI : PrepInv S)
    (hrs : ∀ j, (S'.rs j).inst = (S.rs j).inst) (hsent : S'.sent = S.sent)
    (hnet : ∀ fr to, S'.net fr to <+ S.net fr to) : PrepInv S' := by
  refine ⟨fun j y b s hp => hI.st j y b s (hp.of_inst (hrs j)), fun j to m y b h hm s hp => ?_,
    fun fr to ⟨ma, mv, y, b, ha, hv, hsub⟩ => hI.net fr to ⟨ma, mv, y, b, ha, hv,
      hsub.trans (hnet fr to)⟩⟩
  rw [hsent] at h
  exact hI.msg j to m y b h hm s (hp.of_inst (hrs j))

theorem prepInv_step {S S' : Sys C} (hB : BalInv S) (hN : BallotInv S) (hI : PrepInv S)
    (hs : Step S S') : PrepInv S' := by
  have hheld : ∀ i to m y b, (i, to, m) ∈ S.sent → Msg.accX m = some (y, b) →
      heldAt (S.rs i) y b := fun i to m y b h hm => hB.msg i to m y b h (accX_bal hm)
  cases hs with
  | propose i alive props hi _ _ =>
    have hk := hPropose_pk (S.rs i) alive props
    exact hI.apply i (hheld i) (fun to m h => hN.net i to m h) _ _ hk.1.fresh
      (fun o ho => (hk.2 o ho).1) [] _ rfl (fun _ h => by cases h) (fun _ h => by cases h)
      (fun o ho => (hk.2 o ho).2)
  | deliver fr to alive m rest _ hnet =>
    have hI' : PrepInv { S with net := upd S.net fr (upd (S.net fr) to rest) } := by
      refine hI.of_net (fun _ => rfl) rfl (fun a c => ?_)
      by_cases ha : a = fr
      · subst ha
        by_cases hc : c = to
        · subst hc; simp only [upd_same]; rw [hnet]; exact List.sublist_cons_self _ _
        · simp [upd_other _ _ _ _ hc]
      · simp [upd_other _ _ _ _ ha]
    obtain ⟨hk, hacc, A, B, he, hA1, hA2, hBv⟩ := hMsg_rq (hI.st to) alive m
    exact hI'.apply to (hheld to) (fun c m' h => by
        refine hN.net to c m' ?_
        by_cases ha : to = fr
        · subst ha
          by_cases hc : c = to
          · subst hc; simp only [upd_same] at h; rw [hnet]; exact List.mem_cons_of_mem _ h
          · simpa [upd_other _ _ _ _ hc] using h
        · simpa [upd_other _ _ _ _ ha] using h)
      _ _ hk.fresh hacc A B he hA1 hA2 hBv
  | lose fr to m rest hnet =>
    refine hI.of_net (fun _ => rfl) rfl (fun a c => ?_)
    by_cases ha : a = fr
    · subst ha
      by_cases hc : c = to
      · subst hc; simp only [upd_same]; rw [hnet]; exact List.sublist_cons_self _ _
      · simp [upd_other _ _ _ _ hc]
    · simp [upd_other _ _ _ _ ha]
  | recover i alive x hi _ _ =>
    have hk := hRecover_fresh (S.rs i) alive x
    exact hI.apply i (hheld i) (fun to m h => hN.net i to m h) _ _ hk.1
      (fun o ho => (hk.2 o ho).1) [] _ rfl (fun _ h => by cases h) (fun _ h => by cases h)
      (fun o ho => (hk.2 o ho).2)
  | beLeader i _ =>
    refine hI.of_net (fun j => ?_) rfl (fun _ _ => List.Sublist.refl _)
    by_cases h : j = i
    · subst h; simp
    · simp [upd_other _ _ _ _ h]

theorem prepInv_init (t : Bool) : PrepInv (Sys.init (C := C) t) := by
  refine ⟨fun i y b s ⟨r, _, h, _⟩ => by simp [Sys.init, RState.init] at h,
    fun i to m y b h => by simp [Sys.init] at h, fun fr to ⟨_, _, _, _, _, _, h⟩ => ?_⟩
  simp only [Sys.init] at h
  exact absurd (List.eq_nil_of_sublist_nil h) (by simp)

/-- Every reachable system satisfies `PrepInv`. -/
theorem prepInv_reachable : ∀ S : Sys C, Reachable S → PrepInv S :=
  reachable_induction _ prepInv_init (fun S _ hR hI hs =>
    prepInv_step (balInv_reachable S hR) (ballotInv_reachable S hR) hI hs)

/-- **The stream order** (plan §11.5 item 2): no stream holds a Validate `(x, b)` behind an
Accept or Commit `(x, b)`; and no replica holds a bookkeeping of `x` still `preparing` (before
l. 58) at a ballot `b` at which it has sent an Accept or a Commit for `x`. -/
theorem validate_before_accept (S : Sys C) (hR : Reachable S) :
    (∀ fr to ma mv y b, Msg.accX ma = some (y, b) → Msg.valX mv = some (y, b) →
      ¬ [ma, mv] <+ S.net fr to) ∧
    (∀ i to m y b r lb, (i, to, m) ∈ S.sent → Msg.accX m = some (y, b) →
      (S.rs i).inst y = some r → r.lb = some lb → lb.lastTriedBallot = b → lb.preparing = false) := by
  have hI := prepInv_reachable S hR
  refine ⟨fun fr to ma mv y b ha hv h => hI.net fr to ⟨ma, mv, y, b, ha, hv, h⟩,
    fun i to m y b r lb h hm hr hl hb => ?_⟩
  cases hp : lb.preparing
  · rfl
  · exact absurd ⟨r, lb, hr, hl, hp, hb, rfl⟩ (hI.msg i to m y b h hm lb.status)

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

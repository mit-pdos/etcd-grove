/-
Ballots are owned (notes/epaxos-optimized-quorum-plan.md §11.2, **A-own**): every bookkeeping's
`lastTriedBallot`, and its `ballot` once it accepted or committed, is a ballot of its replica
(`b mod n = id`), and so is every Prepare, PreAccept, Accept, Commit and Validate a replica sends.
A recovery ballot comes from `nextBallot` (`k·n + id`), an initial one is the coordinator's `id`.

Proved in the style of `Bal.lean` (`OK`, `OKP`; the outputs depend only on the sender's `id`).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Bal

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

/-- `b` is a ballot of replica `i`. -/
def ownB (i : Nat) (b : Int) : Prop := b % (nR : Int) = (i : Int)

/-- The ballot a message's sender must own: a coordinator's messages. -/
def Msg.obal : Msg C → Option Int
  | .prepare m => some m.ballot
  | .preAccept m => some m.ballot
  | .accept m => some m.ballot
  | .commit m => some m.ballot
  | .validate m => some m.ballot
  | _ => none

/-- Every bookkeeping of `σ` is at ballots of `σ`'s. -/
def OwnSt (σ : RState C) : Prop :=
  ∀ x r lb, σ.inst x = some r → r.lb = some lb → ownB σ.id lb.lastTriedBallot ∧
    (stACCEPTED ≤ lb.status → ownB σ.id lb.ballot)

/-- An output's coordinator message is at a ballot of `i`'s. -/
def OwnOut (i : Nat) (o : Out C) : Prop := ∀ q m b, o = .send q m → m.obal = some b → ownB i b

def OK (τ σ : RState C) : Prop := OwnSt σ ∧ σ.id = τ.id

def OKP (τ : RState C) (p : RState C × List (Out C)) : Prop := OK τ p.1 ∧ ∀ o ∈ p.2, OwnOut τ.id o

theorem ownB_id {i : Nat} (h : i < nR) : ownB i (i : Int) := by
  unfold ownB; exact Int.emod_eq_of_lt (by omega) (by omega)

theorem ownB_mul {i : Nat} (h : i < nR) (X : Int) : ownB i (X * nR + i) := by
  unfold ownB; rw [Int.add_comm, Int.add_mul_emod_self_right]; exact (ownB_id h)

theorem nextBallot_own {σ : RState C} {bal lt b : Int} (hid : σ.id < nR)
    (h : nextBallot σ bal lt = some b) : ownB σ.id b := by
  unfold nextBallot at h
  have key : ∀ n : Int, ownB σ.id n → (if n > maxBallot then none else some n) = some b →
      ownB σ.id b := by
    intro n hn h
    split at h
    · cases h
    · simp only [Option.some.injEq] at h; subst h; exact hn
  refine key _ ?_ h
  split
  · unfold ownB; rw [Int.add_mul_emod_self_right]; exact ownB_mul hid _
  · exact ownB_mul hid _

theorem OwnOut.of_obal {i : Nat} {o : Out C} (h : ∀ q m, o = .send q m → m.obal = none) :
    OwnOut i o := fun q m b ho hb => by rw [h q m ho] at hb; cases hb

theorem ownOut_ev {i : Nat} (e : Ev C) : OwnOut i (.ev e) := fun _ _ _ h => by cases h
theorem ownOut_rep {i : Nat} (p : Proposal C) : OwnOut i (.repropose p) := fun _ _ _ h => by cases h

theorem ownOut_send {i q : Nat} {m : Msg C} (h : ∀ b, m.obal = some b → ownB i b) :
    OwnOut i (.send q m) := fun q' m' b ho hb => by cases ho; exact h b hb

theorem ownOut_sendAll {i : Nat} {to : List Nat} {m : Msg C} (h : ∀ b, m.obal = some b → ownB i b) :
    ∀ o ∈ sendAll to m, OwnOut i o := by
  intro o ho; obtain ⟨q, _, rfl⟩ := mem_sendAll.mp ho; exact ownOut_send h

theorem ownOut_at {i q : Nat} {m : Msg C} {b : Int} (hm : m.obal = some b) (h : ownB i b) :
    OwnOut i (.send q m) := ownOut_send (fun b' hb' => by rw [hm] at hb'; cases hb'; exact h)

theorem ownOut_none {i q : Nat} {m : Msg C} (hm : m.obal = none) : OwnOut i (.send q m) :=
  ownOut_send (fun b' hb' => by rw [hm] at hb'; cases hb')

namespace OK

variable {τ σ υ : RState C}

theorem refl (h : OwnSt σ) : OK σ σ := ⟨h, rfl⟩

theorem trans (h : OK τ σ) (h' : OK σ υ) : OK τ υ := ⟨h'.1, h'.2.trans h.2⟩

theorem of_eq (h : OK τ σ) {σ' : RState C} (hi : σ'.inst = σ.inst) (hid : σ'.id = σ.id) : OK τ σ' := by
  refine ⟨fun x r lb hr hl => ?_, hid.trans h.2⟩
  rw [hi] at hr; rw [hid]; exact h.1 x r lb hr hl

theorem bumpRecv (h : OK τ σ) (b : Int) : OK τ (σ.bumpRecv b) := h.of_eq (by simp) (by simp)
theorem bumpCrt (h : OK τ σ) (q : Nat) (n : Int) : OK τ (σ.bumpCrt q n) := h.of_eq (by simp) (by simp)
theorem updateConflicts (h : OK τ σ) (cmds : List C) (x : InstId) (seq : Int) :
    OK τ (model.updateConflicts σ cmds x seq) := h.of_eq rfl rfl
theorem waitingRecoveries (h : OK τ σ) (l : List InstId) :
    OK τ { σ with waitingRecoveries := l } := h.of_eq rfl rfl
theorem crtSet (h : OK τ σ) (f : Nat → Int) : OK τ { σ with crtInstance := f } := h.of_eq rfl rfl

theorem setInst (h : OK τ σ) (x : InstId) (r : InstRec C)
    (hr : ∀ lb, r.lb = some lb → ownB σ.id lb.lastTriedBallot ∧
      (stACCEPTED ≤ lb.status → ownB σ.id lb.ballot)) : OK τ (σ.setInst x r) := by
  refine ⟨fun x' r' lb hx hl => ?_, h.2⟩
  simp only [setInst_inst, upd_apply, setInst_id] at hx ⊢
  split at hx
  · cases hx; exact hr lb hl
  · exact h.1 x' r' lb hx hl

theorem setInst_keep (h : OK τ σ) {x : InstId} {r0 : InstRec C} (hx : σ.inst x = some r0)
    (r : InstRec C) (hl : r.lb = r0.lb) : OK τ (σ.setInst x r) :=
  h.setInst x r (fun lb h' => h.1 x r0 lb hx (hl ▸ h'))

theorem setInst_lb (h : OK τ σ) {x : InstId} {r0 : InstRec C} {lb0 : LbRec C}
    (hx : σ.inst x = some r0) (hl0 : r0.lb = some lb0) (r : InstRec C) (lb : LbRec C)
    (hl : r.lb = some lb) (h1 : lb.ballot = lb0.ballot) (h2 : lb.lastTriedBallot = lb0.lastTriedBallot)
    (h3 : lb.status = lb0.status) : OK τ (σ.setInst x r) :=
  h.setInst x r (fun lb' h' => by
    rw [hl] at h'; cases h'; rw [h1, h2, h3]; exact h.1 x r0 lb0 hx hl0)

theorem getOrDefault (h : OK τ σ) (x : InstId) : OK τ (model.getOrDefault σ x).1 := by
  unfold model.getOrDefault
  split
  · exact h
  · exact h.setInst _ _ (fun lb h' => by simp [newInstanceDefault] at h')

theorem modLb (h : OK τ σ) (x : InstId) (f : LbRec C → LbRec C) (hf : BK.LbFix σ x f) :
    OK τ (model.modLb σ x f) := by
  unfold model.modLb
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      obtain ⟨h1, h2, h3⟩ := hf r lb hr hlb
      exact h.setInst_lb hr hlb _ _ rfl h1 h2 h3
    · exact h
  · exact h

end OK

namespace OKP

variable {τ σ : RState C}

theorem of (h : OK τ σ) {p : RState C × List (Out C)} (hk : OKP σ p) : OKP τ p :=
  ⟨h.trans hk.1, fun o ho => h.2 ▸ hk.2 o ho⟩

theorem seq {σ1 σ2 : RState C} {o1 o2 : List (Out C)} (h1 : OKP τ (σ1, o1))
    (h2 : OKP σ1 (σ2, o2)) : OKP τ (σ2, o1 ++ o2) :=
  ⟨h1.1.trans h2.1, fun o ho => (List.mem_append.mp ho).elim (h1.2 o)
    (fun h => h1.1.2 ▸ h2.2 o h)⟩

theorem nil (h : OK τ σ) : OKP τ (σ, []) := ⟨h, fun _ h => by cases h⟩

theorem pre {l os : List (Out C)} (he : ∀ o ∈ l, OwnOut τ.id o) (h : OKP τ (σ, os)) :
    OKP τ (σ, l ++ os) :=
  ⟨h.1, fun o ho => (List.mem_append.mp ho).elim (he o) (h.2 o)⟩

theorem chain {σ1 : RState C} (hS : OK τ σ1) {p : RState C × List (Out C)} (hp : OKP σ1 p)
    {os : List (Out C)} (hos : ∀ o ∈ os, OwnOut τ.id o ∨ o ∈ p.2) : OKP τ (p.1, os) :=
  ⟨hS.trans hp.1, fun o ho => (hos o ho).elim id (fun h => hS.2 ▸ hp.2 o h)⟩

end OKP

/-! ## The building blocks -/

theorem committedHere_ok {τ : RState C} (h : OwnSt τ) (x : InstId) :
    OKP τ (committedHere τ x) := by
  unfold committedHere
  repeat' split
  all_goals first
    | exact OKP.nil (OK.refl h)
    | skip
  rename_i r hr _ _ lb hlb _ ps _
  refine ⟨(OK.refl h).setInst_lb hr hlb _ _ rfl rfl rfl rfl, fun o ho => ?_⟩
  simp only [List.mem_map] at ho
  obtain ⟨p, _, rfl⟩ := ho
  exact ownOut_rep p

/-- A decided write at the bookkeeping's last tried ballot. -/
theorem ok_dec {τ σ : RState C} (h : OK τ σ) {x : InstId} {r0 : InstRec C} {lb0 : LbRec C}
    (hx : σ.inst x = some r0) (hl0 : r0.lb = some lb0) (r : InstRec C) (lb : LbRec C)
    (hl : r.lb = some lb) (h1 : lb.ballot = lb0.lastTriedBallot)
    (h2 : lb.lastTriedBallot = lb0.lastTriedBallot) : OK τ (σ.setInst x r) :=
  h.setInst x r (fun lb' h' => by
    rw [hl] at h'; cases h'; rw [h1, h2]
    have := (h.1 x r0 lb0 hx hl0).1; exact ⟨this, fun _ => this⟩)

theorem recoveryAccept_ok {τ : RState C} (h : OwnSt τ) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) (fv : Bool) :
    OKP τ (recoveryAccept τ alive x cmds seq deps fv) := by
  unfold recoveryAccept
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      have hown := (h x r lb hr hlb).1
      refine ⟨((ok_dec (OK.refl h) hr hlb _ _ (by rfl) (by rfl) (by rfl)).bumpCrt _ _).updateConflicts _ _ _,
        fun o ho => ?_⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with (ho | ho) | ho
      · subst ho; exact ownOut_ev _
      · split at ho
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; subst ho; exact ownOut_ev _
        · cases ho
      · unfold bcastAcceptOf at ho
        exact ownOut_sendAll (fun b hb => by simp only [Msg.obal, Option.some.injEq] at hb; subst hb; exact hown) o ho
    · exact OKP.nil (OK.refl h)
  · exact OKP.nil (OK.refl h)

theorem chain1_ok {τ σ1 : RState C} (hS : OK τ σ1) (x : InstId) {os : List (Out C)}
    (hos : ∀ o ∈ os, OwnOut τ.id o ∨ o ∈ (committedHere σ1 x).2) :
    OKP τ ((committedHere σ1 x).1, os) :=
  OKP.chain hS (committedHere_ok hS.1 x) hos

theorem recoveryCommit_ok {τ : RState C} (h : OwnSt τ) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) :
    OKP τ (recoveryCommit τ alive x cmds seq deps) := by
  unfold recoveryCommit
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      dsimp only
      have hown := (h x r lb hr hlb).1
      refine chain1_ok (((ok_dec (OK.refl h) hr hlb _ _ (by rfl) (by rfl) (by rfl)).bumpCrt _ _).updateConflicts _ _ _)
        x (fun o ho => ?_)
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with (ho | ho) | ho
      · subst ho; exact Or.inl (ownOut_ev _)
      · exact Or.inr ho
      · unfold bcastCommitOf at ho
        exact Or.inl (ownOut_sendAll (fun b hb => by
          simp only [Msg.obal, Option.some.injEq] at hb; subst hb; exact hown) o ho)
    · exact OKP.nil (OK.refl h)
  · exact OKP.nil (OK.refl h)

theorem endWait_ok {τ : RState C} (h : OwnSt τ) (alive : Nat → Bool) (x : InstId)
    {p : RState C × List (Out C)} (he : endWait τ alive x = some p) : OKP τ p := by
  unfold endWait at he
  dsimp only at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (injection he with he; subst he
       first | exact recoveryCommit_ok h alive x .. | exact recoveryAccept_ok h alive x ..)

theorem recoveryLB_ok {τ : RState C} (h : OwnSt τ) (x : InstId) (b : Int) :
    OK τ (recoveryLB τ x b).1 := by
  rcases hh : recoveryLB τ x b with ⟨τ', _ | lb⟩
  · rcases recoveryLB_none hh with rfl | ⟨r, lb, hr, hlb, rfl⟩
    · exact OK.refl h
    · exact (OK.refl h).setInst_lb hr hlb _ _ rfl rfl rfl rfl
  · rw [(recoveryLB_some hh).1]; exact OK.refl h

theorem recoveryLB_ok_of {τ τ' : RState C} (h : OwnSt τ) {x : InstId} {b : Int}
    {o : Option (LbRec C)} (hh : recoveryLB τ x b = (τ', o)) : OK τ τ' := by
  have := recoveryLB_ok h x b; rw [hh] at this; exact this

theorem checkWaitingPass_ok {τ : RState C} (h : OwnSt τ) (alive : Nat → Bool) :
    OKP τ ((checkWaitingPass τ alive).1, (checkWaitingPass τ alive).2.1) := by
  unfold checkWaitingPass
  dsimp only
  have key := foldl_inv
    (fun acc : RState C × List (Out C) × List InstId × Bool => OKP τ (acc.1, acc.2.1))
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
    τ.waitingRecoveries (τ, [], [], false) (OKP.nil (OK.refl h)) ?_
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
          exact ⟨hacc.1.trans (recoveryLB_ok_of hacc.1.1 hr), hacc.2⟩
        · dsimp only
          have he2 := (recoveryLB_some hr).1
          subst he2
          rcases he : endWait σ2 alive iid with _ | ⟨σ3, o⟩
          · exact hacc
          · dsimp only
            have hk := OKP.seq hacc (endWait_ok hacc.1.1 alive iid he)
            have hm := (OK.refl hk.1.1).modLb iid (fun lb => { lb with waiting := false })
              (LbFix.flags (fun _ => ⟨rfl, rfl, rfl⟩))
            exact ⟨hk.1.trans hm, hk.2⟩

theorem checkWaitingN_ok (alive : Nat → Bool) (k : Nat) {τ : RState C} (h : OwnSt τ) :
    OKP τ (checkWaitingN alive k τ) := by
  induction k generalizing τ with
  | zero => exact OKP.nil (OK.refl h)
  | succ k ih =>
    unfold checkWaitingN
    dsimp only
    split
    · exact OKP.seq (checkWaitingPass_ok h alive) (ih (checkWaitingPass_ok h alive).1.1)
    · have := checkWaitingPass_ok h alive
      simpa using this

theorem checkWaiting_ok {τ : RState C} (h : OwnSt τ) (alive : Nat → Bool) :
    OKP τ (checkWaiting τ alive) :=
  checkWaitingN_ok alive _ h

theorem commit_chain_ok {τ σ1 : RState C} (hS : OK τ σ1) (x : InstId) (alive : Nat → Bool)
    {os : List (Out C)}
    (hos : ∀ o ∈ os, OwnOut τ.id o ∨ o ∈ (committedHere σ1 x).2 ∨
      o ∈ (checkWaiting (committedHere σ1 x).1 alive).2) :
    OKP τ ((checkWaiting (committedHere σ1 x).1 alive).1, os) := by
  have hc := committedHere_ok hS.1 x
  have hw := checkWaiting_ok hc.1.1 alive
  refine OKP.chain hS (OKP.seq hc hw) (fun o ho => ?_)
  rcases hos o ho with h | h | h
  · exact Or.inl h
  · exact Or.inr (List.mem_append_left _ h)
  · exact Or.inr (List.mem_append_right _ h)

theorem validateHere_ok {τ : RState C} (h : OwnSt τ) (x : InstId) (b : Int) (cmds : List C)
    (seq : Int) (deps : List Int) :
    OK τ (validateHere τ x b cmds seq deps).1 ∧
      (∀ o ∈ (validateHere τ x b cmds seq deps).2.2, OwnOut τ.id o) := by
  unfold validateHere
  dsimp only
  have h1 := (OK.refl h).getOrDefault x
  have h2 := Mono.getOrDefault_snd_eq τ x
  refine ⟨((h1.setInst_keep h2 _ (by rfl)).bumpCrt _ _).updateConflicts _ _ _, ?_⟩
  intro o ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  subst ho; exact ownOut_ev _

theorem waitingK_ok {τ σ : RState C} (h : OK τ σ) (x : InstId) (k : Int) :
    OK τ (match σ.inst x with
      | some r => if k > r.waitingK then σ.setInst x { r with waitingK := k } else σ
      | none => σ) := by
  split
  · rename_i r hr
    split
    · exact h.setInst_keep hr _ rfl
    · exact h
  · exact h

/-! ## The handlers -/

/-- A handler that sends no coordinator message and keeps every bookkeeping's ballots. -/
theorem outs_none {i : Nat} {os : List (Out C)}
    (h : ∀ o ∈ os, (∃ e, o = .ev e) ∨ ∃ q m, o = .send q m ∧ m.obal = none) :
    ∀ o ∈ os, OwnOut i o := by
  intro o ho
  rcases h o ho with ⟨e, rfl⟩ | ⟨q, m, rfl, hm⟩
  · exact ownOut_ev e
  · exact ownOut_none hm

theorem hPrepare_ok {τ : RState C} (h : OwnSt τ) (m : Prepare) : OKP τ (hPrepare τ m) := by
  unfold hPrepare
  dsimp only
  have h0 := ((OK.refl h).bumpRecv m.ballot).getOrDefault m.x
  have h2 := Mono.getOrDefault_snd_eq (τ.bumpRecv m.ballot) m.x
  split
  · exact OKP.nil h0
  · refine ⟨h0.setInst_keep h2 _ (by rfl), fun o ho => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    subst ho; exact ownOut_none rfl

theorem hValidate_ok {τ : RState C} (h : OwnSt τ) (m : Accept C) : OKP τ (hValidate τ m) := by
  unfold hValidate
  dsimp only
  have h0 := ((OK.refl h).bumpRecv m.ballot).getOrDefault m.x
  split
  · exact OKP.nil h0
  · have hv := validateHere_ok h0.1 m.x m.ballot m.command m.seq m.deps
    refine ⟨h0.trans hv.1, fun o ho => ?_⟩
    rcases List.mem_append.mp ho with ho | ho
    · exact h0.2 ▸ hv.2 o ho
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho; exact ownOut_none rfl

theorem hWaiting_ok {τ : RState C} (h : OwnSt τ) (alive : Nat → Bool) (m : Waiting) :
    OKP τ (hWaiting τ alive m) := by
  unfold hWaiting
  dsimp only
  split
  · exact OKP.nil (OK.refl h)
  · have h1 := (OK.refl h).getOrDefault m.x
    have h2 := Mono.getOrDefault_snd_eq τ m.x
    have h3 : OK τ (if m.k > (getOrDefault τ m.x).2.waitingK then
        (getOrDefault τ m.x).1.setInst m.x { (getOrDefault τ m.x).2 with waitingK := m.k }
        else (getOrDefault τ m.x).1) := by
      split
      · exact h1.setInst_keep h2 _ rfl
      · exact h1
    exact OKP.of h3 (checkWaiting_ok h3.1 alive)

theorem hCommit_ok {τ : RState C} (h : OwnSt τ) (alive : Nat → Bool) (m : Accept C) :
    OKP τ (hCommit τ alive m) := by
  unfold hCommit
  dsimp only
  have h0 := (((OK.refl h).bumpCrt m.x.q m.x.i).bumpRecv m.ballot).getOrDefault m.x
  have h2 := Mono.getOrDefault_snd_eq ((τ.bumpCrt m.x.q m.x.i).bumpRecv m.ballot) m.x
  split
  · exact OKP.nil h0
  · split
    · exact OKP.nil h0
    · refine commit_chain_ok ((h0.setInst_keep h2 _ (by rfl)).updateConflicts _ _ _) m.x alive
        (fun o ho => ?_)
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with (ho | ho) | ho
      · subst ho; exact Or.inl (ownOut_ev _)
      · exact Or.inr (Or.inl ho)
      · exact Or.inr (Or.inr ho)

theorem hAccept_ok {τ : RState C} (h : OwnSt τ) (m : Accept C) : OKP τ (hAccept τ m) := by
  unfold hAccept
  dsimp only
  have h0 := (((OK.refl h).bumpRecv m.ballot).bumpCrt m.x.q m.x.i).getOrDefault m.x
  have h2 := Mono.getOrDefault_snd_eq ((τ.bumpRecv m.ballot).bumpCrt m.x.q m.x.i) m.x
  split
  · exact OKP.nil h0
  · split
    · refine ⟨h0, fun o ho => ?_⟩
      simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho; exact ownOut_none rfl
    · refine ⟨(h0.setInst_keep h2 _ (by rfl)).updateConflicts _ _ _, fun o ho => ?_⟩
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at ho
      rcases ho with rfl | rfl
      · exact ownOut_ev _
      · exact ownOut_none rfl

theorem hAcceptReply_ok {τ : RState C} (h : OwnSt τ) (alive : Nat → Bool) (m : AcceptReply) :
    OKP τ (hAcceptReply τ alive m) := by
  unfold hAcceptReply
  split
  · exact OKP.nil (OK.refl h)
  · rename_i r hr
    split
    · exact OKP.nil (OK.refl h)
    · rename_i lb hlb
      have h0 := (OK.refl h).bumpRecv m.ballot
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      dsimp only
      split
      · exact OKP.nil h0
      rename_i hc1
      split
      · exact OKP.nil h0
      split
      · exact OKP.nil h0
      split
      · simp only [not_or, ne_eq, Decidable.not_not] at hc1
        have hown := (h m.x r lb hr hlb).2 (by rw [hc1.1]; exact Nat.le_refl _)
        have hlt := (h m.x r lb hr hlb).1
        refine commit_chain_ok (h0.setInst m.x _ (fun lb' h' => by
            simp only [Option.some.injEq] at h'; subst h'; rw [bumpRecv_id]
            exact ⟨hlt, fun _ => hown⟩)) m.x alive (fun o ho => ?_)
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with ((ho | ho) | ho) | ho
        · subst ho; exact Or.inl (ownOut_ev _)
        · exact Or.inr (Or.inl ho)
        · unfold bcastCommitOf at ho
          exact Or.inl (ownOut_sendAll (fun b hb => by
            simp only [Msg.obal, Option.some.injEq] at hb; subst hb; exact hown) o ho)
        · exact Or.inr (Or.inr ho)
      · exact ⟨h0.setInst_lb hr' hlb _ _ rfl rfl rfl rfl, fun _ h => by cases h⟩

theorem hPreAcceptReply_ok {τ : RState C} (h : OwnSt τ) (alive : Nat → Bool)
    (m : PreAcceptReply) : OKP τ (hPreAcceptReply τ alive m) := by
  unfold hPreAcceptReply
  split
  · exact OKP.nil (OK.refl h)
  · rename_i r hr
    split
    · exact OKP.nil (OK.refl h)
    · rename_i lb hlb
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have h0 := (OK.refl h).bumpRecv m.ballot
      have hlt := (h m.x r lb hr hlb).1
      dsimp only
      split
      · exact OKP.nil h0
      split
      · exact OKP.nil h0
      split
      · exact OKP.nil h0
      split
      · exact OKP.nil h0
      split
      · exact OKP.nil h0
      split
      · refine commit_chain_ok (h0.setInst m.x _ (fun lb' h' => by
            simp only [Option.some.injEq] at h'; subst h'; rw [bumpRecv_id]
            exact ⟨hlt, fun _ => hlt⟩)) m.x alive (fun o ho => ?_)
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with (((ho | ho) | ho) | ho) | ho
        · subst ho; exact Or.inl (ownOut_ev _)
        · subst ho; exact Or.inl (ownOut_ev _)
        · exact Or.inr (Or.inl ho)
        · exact Or.inr (Or.inr ho)
        · unfold bcastCommitOf at ho
          exact Or.inl (ownOut_sendAll (fun b hb => by
            simp only [Msg.obal, Option.some.injEq] at hb; subst hb; exact hlt) o ho)
      split
      · refine ⟨h0.setInst m.x _ (fun lb' h' => by
            simp only [Option.some.injEq] at h'; subst h'; rw [bumpRecv_id]
            exact ⟨hlt, fun _ => hlt⟩), fun o ho => ?_⟩
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with ho | ho
        · subst ho; exact ownOut_ev _
        · unfold bcastAcceptOf at ho
          exact ownOut_sendAll (fun b hb => by
            simp only [Msg.obal, Option.some.injEq] at hb; subst hb; exact hlt) o ho
      · exact ⟨h0.setInst_lb hr' hlb _ _ rfl rfl rfl rfl, fun _ h => by cases h⟩

theorem hValidateOK_ok {τ : RState C} (h : OwnSt τ) (alive : Nat → Bool) (m : ValidateOK) :
    OKP τ (hValidateOK τ alive m) := by
  unfold hValidateOK
  dsimp only
  have h0 := (OK.refl h).bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact OKP.nil (h0.trans (recoveryLB_ok_of h0.1 hr))
  · obtain ⟨he, r, hrr, hlb, -, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hm := h0.modLb m.x _ (LbFix.const hrr hlb (lb' := { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv }) rfl rfl rfl)
    split
    · exact OKP.nil h0
    split
    · exact OKP.nil h0
    split
    · exact OKP.nil hm
    have hm2 := hm.modLb m.x (fun lb => { lb with validating := false })
      (LbFix.flags (fun _ => ⟨rfl, rfl, rfl⟩))
    split
    · exact OKP.of hm2 (recoveryAccept_ok hm2.1 alive m.x _ _ _ _)
    split
    · exact OKP.of hm2 (recoveryAccept_ok hm2.1 alive m.x _ _ _ _)
    have hm3 := hm2.modLb m.x (fun lb => { lb with waiting := true })
      (LbFix.flags (fun _ => ⟨rfl, rfl, rfl⟩))
    rw [List.append_assoc]
    refine OKP.pre ?_ (OKP.pre ?_
      (OKP.of ((waitingK_ok hm3 m.x _).waitingRecoveries _) (checkWaiting_ok ?_ alive)))
    rotate_left 2
    · exact ((waitingK_ok hm3 m.x _).waitingRecoveries _).1
    · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; subst ho
      exact ownOut_ev _
    · intro o ho; simp only [List.mem_map] at ho; obtain ⟨q, _, rfl⟩ := ho
      exact ownOut_none rfl

theorem rfq_val_core_ok {τ σa : RState C} (hS : OK τ σa) (alive : Nat → Bool) (x : InstId) (b : Int)
    (cmd : List C) (seq : Int) (deps : List Int) (hb : ownB τ.id b) (sends : List (Out C))
    (hs : ∀ o ∈ sends, ∃ q a, o = .send q (.validate a) ∧ a.ballot = b) :
    OKP τ ((hValidateOK (validateHere σa x b cmd seq deps).1 alive
        (validateHere σa x b cmd seq deps).2.1).1,
      (validateHere σa x b cmd seq deps).2.2 ++ sends ++
        (hValidateOK (validateHere σa x b cmd seq deps).1 alive
          (validateHere σa x b cmd seq deps).2.1).2) := by
  have hv := validateHere_ok hS.1 x b cmd seq deps
  have hw := hValidateOK_ok hv.1.1 alive (validateHere σa x b cmd seq deps).2.1
  refine OKP.chain (hS.trans hv.1) hw (fun o ho => ?_)
  simp only [List.mem_append] at ho
  rcases ho with (ho | ho) | ho
  · exact Or.inl (hS.2 ▸ hv.2 o ho)
  · obtain ⟨q, a, rfl, hb'⟩ := hs o ho
    exact Or.inl (ownOut_at (b := b) (by simp only [Msg.obal, hb']) hb)
  · exact Or.inr ho

theorem recoverFromQuorum_ok {τ : RState C} (h : OwnSt τ) (alive : Nat → Bool) (x : InstId) :
    OKP τ (recoverFromQuorum τ alive x) := by
  unfold recoverFromQuorum
  split
  · exact OKP.nil (OK.refl h)
  · rename_i lb hlb
    obtain ⟨r, hr, hrl⟩ := bind_lb_some hlb
    dsimp only
    split
    · exact recoveryCommit_ok h alive x ..
    split
    · exact recoveryAccept_ok h alive x ..
    split
    · exact recoveryAccept_ok h alive x ..
    split
    · exact recoveryAccept_ok h alive x ..
    split
    · exact recoveryAccept_ok h alive x ..
    refine rfq_val_core_ok ((OK.refl h).modLb x _ ?hf) alive x _ _ _ _ ?hb _ ?hs
    case hf => exact LbFix.const hr hrl (by rfl) (by rfl) (by rfl)
    case hb => exact (h x r lb hr hrl).1
    case hs =>
      intro o ho; simp only [List.mem_map] at ho; obtain ⟨e, _, rfl⟩ := ho
      exact ⟨_, _, rfl, rfl⟩

theorem hPrepareReply_ok {τ : RState C} (h : OwnSt τ) (alive : Nat → Bool)
    (m : PrepareReply C) : OKP τ (hPrepareReply τ alive m) := by
  unfold hPrepareReply
  dsimp only
  have h0 := (OK.refl h).bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact OKP.nil (h0.trans (recoveryLB_ok_of h0.1 hr))
  · obtain ⟨he, r, hrr, hlb, -, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hm := h0.modLb m.x _ (LbFix.const hrr hlb (lb' := { lb with prepareReplies := lb.prepareReplies ++ [m] }) rfl rfl rfl)
    split
    · exact OKP.nil h0
    split
    · exact OKP.nil h0
    split
    · exact OKP.of hm (checkWaiting_ok hm.1 alive)
    split
    · exact OKP.nil hm
    have hm2 := hm.modLb m.x (fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length })
      (LbFix.flags (fun _ => ⟨rfl, rfl, rfl⟩))
    have hq := OKP.of hm2 (recoverFromQuorum_ok hm2.1 alive m.x)
    exact OKP.seq hq (checkWaiting_ok hq.1.1 alive)

theorem hRecover_ok {τ : RState C} (h : OwnSt τ) (alive : Nat → Bool) (x : InstId)
    (hid : τ.id < nR) : OKP τ (hRecover τ alive x) := by
  unfold hRecover
  have key : ∀ (τ0 : RState C) (r0 : InstRec C) (stop : Bool), OK τ τ0 → τ0.inst x = some r0 →
      OKP τ (if stop = true then (τ0, ([] : List (Out C))) else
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
    · exact OKP.nil h0
    · split
      · exact OKP.nil h0
      · rename_i b hb
        have hown : ownB τ0.id b := nextBallot_own (by rw [h0.2]; exact hid) hb
        refine ⟨h0.setInst x _ (fun lb' h' => by
            simp only [Option.some.injEq] at h'; subst h'
            refine ⟨hown, fun hs => ?_⟩
            simp [lbDefault, stACCEPTED, stNONE] at hs), fun o ho => ?_⟩
        simp only [List.cons_append, List.nil_append, List.mem_cons] at ho
        rcases ho with rfl | ho
        · exact ownOut_ev _
        · unfold bcastPrepare at ho
          rw [← h0.2]
          exact ownOut_sendAll (fun b' hb' => by
            simp only [Msg.obal, Option.some.injEq] at hb'; subst hb'; exact hown) o ho
  rcases hh : τ.inst x with _ | r0
  · exact key _ _ _ ((OK.refl h).setInst _ _ (fun lb h' => by simp [newInstanceDefault] at h'))
      (by simp)
  · exact key _ _ _ (OK.refl h) hh

theorem hPreAccept_ok {τ : RState C} (h : OwnSt τ) (m : PreAccept C) : OKP τ (hPreAccept τ m) := by
  unfold hPreAccept
  dsimp only
  have h0 := (((OK.refl h).bumpRecv m.ballot).bumpCrt m.x.q m.x.i).getOrDefault m.x
  have h2 := Mono.getOrDefault_snd_eq ((τ.bumpRecv m.ballot).bumpCrt m.x.q m.x.i) m.x
  split
  · exact OKP.nil h0
  · refine ⟨(h0.setInst_keep h2 _ (by rfl)).updateConflicts _ _ _, fun o ho => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact ownOut_ev _
    · exact ownOut_none rfl

theorem hPropose_ok {τ : RState C} (h : OwnSt τ) (alive : Nat → Bool) (props : List (Proposal C))
    (hid : τ.id < nR) : OKP τ (hPropose τ alive props) := by
  unfold hPropose
  split
  · exact OKP.nil (OK.refl h)
  · unfold startPhase1
    dsimp only
    refine ⟨OK.updateConflicts (OK.setInst ((OK.refl h).crtSet _) _ _ (fun lb' h' => by
        simp only [Option.some.injEq] at h'; subst h'
        refine ⟨ownB_id hid, fun hs => ?_⟩
        simp [stACCEPTED, stPREACCEPTED] at hs)) _ _ _, fun o ho => ?_⟩
    simp only [List.cons_append, List.nil_append, List.mem_cons] at ho
    rcases ho with rfl | ho
    · exact ownOut_ev _
    · exact ownOut_sendAll (fun b hb => by
        simp only [Msg.obal, Option.some.injEq] at hb; subst hb; exact ownB_id hid) o ho

theorem hMsg_ok {τ : RState C} (h : OwnSt τ) (alive : Nat → Bool) (m : Msg C) :
    OKP τ (hMsg τ alive m) := by
  cases m with
  | prepare m => exact hPrepare_ok h m
  | prepareReply m => exact hPrepareReply_ok h alive m
  | preAccept m => exact hPreAccept_ok h m
  | preAcceptReply m => exact hPreAcceptReply_ok h alive m
  | accept m => exact hAccept_ok h m
  | acceptReply m => exact hAcceptReply_ok h alive m
  | commit m => exact hCommit_ok h alive m
  | validate m => exact hValidate_ok h m
  | validateOK m => exact hValidateOK_ok h alive m
  | waiting m => exact hWaiting_ok h alive m

/-! ## The system invariant -/

/-- **A-own**: every bookkeeping is at ballots of its replica's, and every Prepare, PreAccept,
Accept, Commit and Validate is at a ballot of its sender's. -/
structure OwnInv (S : Sys C) : Prop where
  st : ∀ i, OwnSt (S.rs i)
  msg : ∀ fr to m b, (fr, to, m) ∈ S.sent → Msg.obal m = some b → ownB fr b

theorem OwnInv.apply {S : Sys C} (hI : OwnInv S) (i : Nat) (hid : (S.rs i).id = i)
    {p : RState C × List (Out C)} (hk : OKP (S.rs i) p) : OwnInv (S.apply i p.1 p.2) := by
  refine ⟨fun j => ?_, fun fr to m b h hb => ?_⟩
  · simp only [Sys.apply_rs, upd_apply]; split
    · exact hk.1.1
    · exact hI.st j
  · simp only [Sys.apply_sent, List.mem_append, List.mem_filterMap] at h
    rcases h with h | ⟨o, ho, h⟩
    · exact hI.msg fr to m b h hb
    · cases o <;> simp [Out.sendOf] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [← hid]
      exact hk.2 _ ho _ _ b rfl hb

theorem OwnInv.of_rs {S S' : Sys C} (hI : OwnInv S)
    (hrs : ∀ j, (S'.rs j).inst = (S.rs j).inst ∧ (S'.rs j).id = (S.rs j).id)
    (hsent : S'.sent = S.sent) : OwnInv S' := by
  refine ⟨fun j x r lb h hl => ?_, fun fr to m b h hb => ?_⟩
  · rw [(hrs j).1] at h; rw [(hrs j).2]; exact hI.st j x r lb h hl
  · rw [hsent] at h; exact hI.msg fr to m b h hb

theorem ownInv_step {S S' : Sys C} (hN : NamesInv S) (hI : OwnInv S) (hs : Step S S') :
    OwnInv S' := by
  cases hs with
  | propose i alive props hi _ _ =>
    exact hI.apply i (hN.id i) (hPropose_ok (hI.st i) alive props (by rw [hN.id i]; exact hi))
  | deliver fr to alive m rest _ hnet =>
    have hI' : OwnInv { S with net := upd S.net fr (upd (S.net fr) to rest) } :=
      hI.of_rs (fun _ => ⟨rfl, rfl⟩) rfl
    exact hI'.apply to (hN.id to) (hMsg_ok (hI.st to) alive m)
  | lose fr to m rest hnet => exact hI.of_rs (fun _ => ⟨rfl, rfl⟩) rfl
  | recover i alive x hi _ _ =>
    exact hI.apply i (hN.id i) (hRecover_ok (hI.st i) alive x (by rw [hN.id i]; exact hi))
  | beLeader i _ =>
    refine hI.of_rs (fun j => ?_) rfl
    by_cases h : j = i
    · subst h; simp
    · simp [upd_other _ _ _ _ h]

theorem ownInv_init (t : Bool) : OwnInv (Sys.init (C := C) t) :=
  ⟨fun i x r lb h => by simp [Sys.init, RState.init] at h, fun fr to m b h => by simp [Sys.init] at h⟩

/-- Every reachable system satisfies A-own. -/
theorem ownInv_reachable : ∀ S : Sys C, Reachable S → OwnInv S :=
  reachable_induction _ ownInv_init (fun S _ hR hI hs => ownInv_step (namesInv_reachable S hR) hI hs)

/-- **A-own** (plan §11.2): every Prepare, PreAccept, Accept, Commit and Validate is sent by the
owner of its ballot (`b mod n`), and every bookkeeping's last tried ballot is its replica's. -/
theorem ballots_owner (S : Sys C) (hR : Reachable S) :
    (∀ fr to m b, (fr, to, m) ∈ S.sent → Msg.obal m = some b → b % (nR : Int) = fr) ∧
    (∀ i x r lb, (S.rs i).inst x = some r → r.lb = some lb →
      lb.lastTriedBallot % (nR : Int) = i) := by
  have hI := ownInv_reachable S hR
  have hN := namesInv_reachable S hR
  refine ⟨hI.msg, fun i x r lb hr hl => ?_⟩
  have := (hI.st i x r lb hr hl).1
  unfold ownB at this; rw [hN.id i] at this; exact this

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

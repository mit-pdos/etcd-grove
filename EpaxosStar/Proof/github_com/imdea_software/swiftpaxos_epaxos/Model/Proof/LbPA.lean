/-
A-lb, the PA phase (notes/epaxos-optimized-quorum-plan.md §11.2, "The leader's bookkeeping"): a
bookkeeping at status PREACCEPTED(_EQ) is its replica's own instance at the initial ballot, holds
the payload of its replica's own pre-accept, and its counters are a list of distinct repliers, each
with a PreAcceptOK for the instance at the initial ballot sent and delivered (none left in the
replier's stream to the coordinator), whose reported attributes merge with the pre-accept's initial
ones to `(lb.seq, lb.deps)`; `allEqual` means every reply reported the initial ones.

A PreAcceptOK carries no sender: its sender is the stream it is delivered from. Distinctness is
the stream model's: a replica sends at most one PreAcceptOK per instance (only `hPreAccept`, at
status NONE, logging its pre-accept with it), so a counted replier has none left in its stream.

Per handler, `PAKm mo τ σ`: every PREACCEPTED(_EQ) bookkeeping of `σ` was one of `τ`'s with the
same fields, or (`hPreAcceptReply` with `m`) `m` counted; outputs `NoPAR`. `hPropose` (the fresh
bookkeeping) and `hPreAccept` (the PreAcceptOK) apart.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Rok

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

namespace LbPA

/-- An output that sends no PreAcceptOK. -/
def NoPAR (o : Out C) : Prop := ∀ q a, o ≠ .send q (.preAcceptReply a)

/-- The counted fields kept. -/
def PAF (lb lb0 : LbRec C) : Prop :=
  lb.preAcceptOKs = lb0.preAcceptOKs ∧ lb.seq = lb0.seq ∧ lb.deps = lb0.deps ∧
    lb.allEqual = lb0.allEqual

/-- `hPreAcceptReply`'s count of `m` on the bookkeeping `lb0` of record `r0`. -/
def PACount (mo : Option PreAcceptReply) (x : InstId) (r0 : InstRec C) (lb0 lb : LbRec C) : Prop :=
  ∃ m, mo = some m ∧ m.x = x ∧ m.ballot = lb0.lastTriedBallot ∧ isPreAccepted r0.status = true ∧
    lb.preAcceptOKs = lb0.preAcceptOKs + 1 ∧
    (lb.seq, lb.deps) = mergeAttributes lb0.seq lb0.deps m.seq m.deps ∧
    lb.allEqual = (lb0.allEqual && (m.seq == r0.initSeq && sameDeps m.deps (r0.initDeps.getD [])))

/-- Every PREACCEPTED(_EQ) bookkeeping of `σ` was one of `τ`'s, same ballot and payload, its
counters kept or `m` counted. -/
def PAKm (mo : Option PreAcceptReply) (τ σ : RState C) : Prop :=
  ∀ x r lb, σ.inst x = some r → r.lb = some lb → isPreAccepted lb.status = true →
    ∃ r0 lb0, τ.inst x = some r0 ∧ r0.lb = some lb0 ∧ isPreAccepted lb0.status = true ∧
      lb.lastTriedBallot = lb0.lastTriedBallot ∧ lb.cmds = lb0.cmds ∧
      (PAF lb lb0 ∨ PACount mo x r0 lb0 lb)

abbrev PAK (τ σ : RState C) : Prop := PAKm none τ σ

def PAKP (τ : RState C) (p : RState C × List (Out C)) : Prop :=
  PAK τ p.1 ∧ ∀ o ∈ p.2, NoPAR o

theorem noCount {x : InstId} {r0 : InstRec C} {lb0 lb : LbRec C} (h : PACount none x r0 lb0 lb) :
    False := by
  obtain ⟨m, hm, -⟩ := h; cases hm

namespace PAK

variable {τ σ υ : RState C}

theorem refl (σ : RState C) : PAK σ σ := fun _ r lb hr hl hs =>
  ⟨r, lb, hr, hl, hs, rfl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩

theorem transm {mo : Option PreAcceptReply} (h : PAKm mo τ σ) (h' : PAK σ υ) : PAKm mo τ υ := by
  intro x r lb hr hl hs
  obtain ⟨r1, lb1, hr1, hl1, hs1, hb1, hc1, hf1 | hc⟩ := h' x r lb hr hl hs
  · obtain ⟨r0, lb0, hr0, hl0, hs0, hb0, hc0, hf0 | ⟨m, hm, h1, h2, h3, h4, h5, h6⟩⟩ :=
      h x r1 lb1 hr1 hl1 hs1
    · refine ⟨r0, lb0, hr0, hl0, hs0, hb1.trans hb0, hc1.trans hc0, Or.inl ?_⟩
      obtain ⟨a1, a2, a3, a4⟩ := hf1; obtain ⟨b1, b2, b3, b4⟩ := hf0
      exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4⟩
    · obtain ⟨a1, a2, a3, a4⟩ := hf1
      refine ⟨r0, lb0, hr0, hl0, hs0, hb1.trans hb0, hc1.trans hc0, Or.inr ⟨m, hm, h1, h2, h3,
        a1.trans h4, ?_, a4.trans h6⟩⟩
      rw [a2, a3]; exact h5
  · exact (noCount hc).elim

theorem of_instm {mo : Option PreAcceptReply} (h : PAKm mo τ σ) {σ' : RState C}
    (he : σ'.inst = σ.inst) : PAKm mo τ σ' := by
  intro x r lb hr hl hs; rw [he] at hr; exact h x r lb hr hl hs

theorem trans (h : PAK τ σ) (h' : PAK σ υ) : PAK τ υ := transm h h'

theorem of_inst (h : PAK τ σ) {σ' : RState C} (he : σ'.inst = σ.inst) : PAK τ σ' := of_instm h he

theorem bumpRecv (h : PAK τ σ) (b : Int) : PAK τ (σ.bumpRecv b) := h.of_inst (by simp)
theorem bumpCrt (h : PAK τ σ) (q : Nat) (n : Int) : PAK τ (σ.bumpCrt q n) := h.of_inst (by simp)
theorem updateConflicts (h : PAK τ σ) (cmds : List C) (x : InstId) (seq : Int) :
    PAK τ (model.updateConflicts σ cmds x seq) := h.of_inst rfl
theorem waitingRecoveries (h : PAK τ σ) (l : List InstId) :
    PAK τ { σ with waitingRecoveries := l } := h.of_inst rfl
theorem crtSet (h : PAK τ σ) (f : Nat → Int) : PAK τ { σ with crtInstance := f } := h.of_inst rfl

theorem setInst (h : PAK τ σ) (x : InstId) (r' : InstRec C)
    (hr : ∀ lb', r'.lb = some lb' → isPreAccepted lb'.status = true →
      ∃ r0 lb0, σ.inst x = some r0 ∧ r0.lb = some lb0 ∧ isPreAccepted lb0.status = true ∧
        lb'.lastTriedBallot = lb0.lastTriedBallot ∧ lb'.cmds = lb0.cmds ∧ PAF lb' lb0) :
    PAK τ (σ.setInst x r') := by
  refine PAK.transm h (fun y r lb hy hl hs => ?_)
  by_cases hyx : y = x
  · subst hyx
    simp only [setInst_inst, upd_same, Option.some.injEq] at hy
    subst hy
    obtain ⟨r0, lb0, h1, h2, h3, h4, h5, h6⟩ := hr lb hl hs
    exact ⟨r0, lb0, h1, h2, h3, h4, h5, Or.inl h6⟩
  · simp only [setInst_inst, upd_other _ _ _ _ hyx] at hy
    exact ⟨r, lb, hy, hl, hs, rfl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩

/-- A record written with a bookkeeping not PREACCEPTED(_EQ) (or none). -/
theorem setInst_np (h : PAK τ σ) (x : InstId) (r' : InstRec C)
    (hr : ∀ lb', r'.lb = some lb' → isPreAccepted lb'.status = false) : PAK τ (σ.setInst x r') :=
  h.setInst x r' (fun lb' h1 h2 => by rw [hr lb' h1] at h2; cases h2)

theorem setInst_lb (h : PAK τ σ) {x : InstId} {r0 : InstRec C} {lb0 : LbRec C}
    (hx : σ.inst x = some r0) (hl0 : r0.lb = some lb0) (r' : InstRec C) (lb' : LbRec C)
    (hl : r'.lb = some lb') (hs : lb'.status = lb0.status)
    (hb : lb'.lastTriedBallot = lb0.lastTriedBallot) (hc : lb'.cmds = lb0.cmds)
    (h1 : lb'.preAcceptOKs = lb0.preAcceptOKs) (h2 : lb'.seq = lb0.seq) (h3 : lb'.deps = lb0.deps)
    (h4 : lb'.allEqual = lb0.allEqual) : PAK τ (σ.setInst x r') :=
  h.setInst x r' (fun lb2 e2 hs2 => by
    rw [hl] at e2; cases e2
    exact ⟨r0, lb0, hx, hl0, hs ▸ hs2, hb, hc, h1, h2, h3, h4⟩)

theorem setInst_keep (h : PAK τ σ) {x : InstId} {r0 : InstRec C}
    (hx : σ.inst x = some r0) (r' : InstRec C) (hl : r'.lb = r0.lb) : PAK τ (σ.setInst x r') :=
  h.setInst x r' (fun lb2 e2 hs2 => ⟨r0, lb2, hx, hl ▸ e2, hs2, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem getOrDefault (h : PAK τ σ) (x : InstId) : PAK τ (model.getOrDefault σ x).1 := by
  unfold model.getOrDefault
  split
  · exact h
  · exact h.setInst_np _ _ (fun lb h' => by simp [newInstanceDefault] at h')

theorem modLb (h : PAK τ σ) (x : InstId) (f : LbRec C → LbRec C)
    (hf : ∀ r lb, σ.inst x = some r → r.lb = some lb →
      (f lb).status = lb.status ∧ (f lb).lastTriedBallot = lb.lastTriedBallot ∧
      (f lb).cmds = lb.cmds ∧ PAF (f lb) lb) :
    PAK τ (model.modLb σ x f) := by
  unfold model.modLb
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hf r lb hr hlb
      exact h.setInst_lb hr hlb _ _ rfl h1 h2 h3 h4 h5 h6 h7
    · exact h
  · exact h

theorem modLb_flags (h : PAK τ σ) (x : InstId) (f : LbRec C → LbRec C)
    (hf : ∀ lb, (f lb).status = lb.status ∧ (f lb).lastTriedBallot = lb.lastTriedBallot ∧
      (f lb).cmds = lb.cmds ∧ PAF (f lb) lb) : PAK τ (model.modLb σ x f) :=
  h.modLb x f (fun _ lb _ _ => hf lb)

/-- `modLb` on a bookkeeping that is not PREACCEPTED(_EQ) and does not become one. -/
theorem modLb_np (h : PAK τ σ) (x : InstId) (f : LbRec C → LbRec C)
    (hf : ∀ r lb, σ.inst x = some r → r.lb = some lb → isPreAccepted (f lb).status = false) :
    PAK τ (model.modLb σ x f) := by
  unfold model.modLb
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      exact h.setInst_np _ _ (fun lb' h' => by
        simp only [Option.some.injEq] at h'; subst h'; exact hf r lb hr hlb)
    · exact h
  · exact h

end PAK

theorem paf_refl (lb : LbRec C) : PAF lb lb := ⟨rfl, rfl, rfl, rfl⟩

theorem np_acc : isPreAccepted stACCEPTED = false := by decide
theorem np_comm : isPreAccepted stCOMMITTED = false := by decide
theorem np_none : isPreAccepted stNONE = false := by decide

/-! ## Outputs -/

theorem noPAR_ev (e : Ev C) : NoPAR (.ev e) := fun _ _ h => by cases h
theorem noPAR_rep (p : Proposal C) : NoPAR (.repropose p) := fun _ _ h => by cases h
theorem noPAR_send {q : Nat} {m : Msg C} (hm : ∀ a, m ≠ .preAcceptReply a) : NoPAR (.send q m) :=
  fun _ a h => hm a (Out.send.inj h).2
theorem noPAR_sendAll {to : List Nat} {m : Msg C} (hm : ∀ a, m ≠ .preAcceptReply a) :
    ∀ o ∈ sendAll to m, NoPAR o := by
  intro o ho
  obtain ⟨q, _, rfl⟩ := mem_sendAll.mp ho
  exact noPAR_send hm

namespace PAKP

variable {τ σ : RState C}

theorem of (h : PAK τ σ) {p : RState C × List (Out C)} (hk : PAKP σ p) : PAKP τ p :=
  ⟨h.trans hk.1, hk.2⟩

theorem seq {σ1 σ2 : RState C} {o1 o2 : List (Out C)} (h1 : PAKP τ (σ1, o1))
    (h2 : PAKP σ1 (σ2, o2)) : PAKP τ (σ2, o1 ++ o2) :=
  ⟨h1.1.trans h2.1, fun o ho => (List.mem_append.mp ho).elim (h1.2 o) (h2.2 o)⟩

theorem nil (h : PAK τ σ) : PAKP τ (σ, []) := ⟨h, fun _ h => by cases h⟩

theorem chain {σ1 : RState C} (hS : PAK τ σ1) {p : RState C × List (Out C)}
    (hp : PAKP σ1 p) {os : List (Out C)} (hos : ∀ o ∈ os, NoPAR o ∨ o ∈ p.2) : PAKP τ (p.1, os) :=
  ⟨hS.trans hp.1, fun o ho => (hos o ho).elim id (hp.2 o)⟩

end PAKP

/-! ## The building blocks -/

theorem committedHere_pa (τ : RState C) (x : InstId) : PAKP τ (committedHere τ x) := by
  unfold committedHere
  repeat' split
  all_goals first
    | exact PAKP.nil (PAK.refl τ)
    | skip
  rename_i r hr _ _ lb hlb _ ps _
  refine ⟨(PAK.refl τ).setInst_lb hr hlb _ _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
    (by rfl) (by rfl), fun o ho => ?_⟩
  simp only [List.mem_map] at ho
  obtain ⟨p, _, rfl⟩ := ho
  exact noPAR_rep p

theorem recoveryAccept_pa (τ : RState C) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) (fv : Bool) :
    PAKP τ (recoveryAccept τ alive x cmds seq deps fv) := by
  unfold recoveryAccept
  split
  · split
    · dsimp only
      refine ⟨(((PAK.refl τ).setInst_np _ _ (fun lb' h' => by
          simp only [Option.some.injEq] at h'; subst h'; exact np_acc)).bumpCrt _ _).updateConflicts _ _ _,
        fun o ho => ?_⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with (ho | ho) | ho
      · subst ho; exact noPAR_ev _
      · split at ho
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; subst ho
          exact noPAR_ev _
        · cases ho
      · exact noPAR_sendAll (fun _ h => by cases h) o ho
    · exact PAKP.nil (PAK.refl τ)
  · exact PAKP.nil (PAK.refl τ)

/-- `recoveryCommit`'s tail, from the state `σ1` after its write. -/
theorem rc_tail_pa {τ σ1 : RState C} (hS : PAK τ σ1) (x : InstId)
    (alive : Nat → Bool) (e : Ev C) (lb : LbRec C) :
    PAKP τ ((committedHere σ1 x).1,
      [.ev e] ++ (committedHere σ1 x).2 ++ bcastCommitOf (committedHere σ1 x).1 alive x lb) := by
  refine PAKP.chain hS (committedHere_pa σ1 x) (fun o ho => ?_)
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with (ho | ho) | ho
  · subst ho; exact Or.inl (noPAR_ev _)
  · exact Or.inr ho
  · exact Or.inl (noPAR_sendAll (fun _ h => by cases h) o ho)

theorem recoveryCommit_pa (τ : RState C) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) :
    PAKP τ (recoveryCommit τ alive x cmds seq deps) := by
  unfold recoveryCommit
  split
  · split
    · dsimp only
      exact rc_tail_pa ((((PAK.refl τ).setInst_np _ _ (fun lb' h' => by
          simp only [Option.some.injEq] at h'; subst h'; exact np_comm)).bumpCrt _ _).updateConflicts
        _ _ _) x alive _ _
    · exact PAKP.nil (PAK.refl τ)
  · exact PAKP.nil (PAK.refl τ)

theorem endWait_pa (τ : RState C) (alive : Nat → Bool) (x : InstId)
    {p : RState C × List (Out C)} (he : endWait τ alive x = some p) : PAKP τ p := by
  unfold endWait at he
  dsimp only at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (injection he with he; subst he
       first | exact recoveryCommit_pa τ alive x _ _ _ | exact recoveryAccept_pa τ alive x _ _ _ _)

theorem recoveryLB_pa (τ : RState C) (x : InstId) (b : Int) : PAK τ (recoveryLB τ x b).1 := by
  rcases hh : recoveryLB τ x b with ⟨τ', _ | lb⟩
  · rcases recoveryLB_none hh with h | ⟨r, lb, hr, hlb, h⟩
    · rw [h]; exact PAK.refl τ
    · rw [h]; exact (PAK.refl τ).setInst_lb hr hlb _ _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
        (by rfl) (by rfl) (by rfl)
  · rw [(recoveryLB_some hh).1]; exact PAK.refl τ

theorem recoveryLB_pa_of {τ τ' : RState C} {x : InstId} {b : Int} {o : Option (LbRec C)}
    (hh : recoveryLB τ x b = (τ', o)) : PAK τ τ' := by
  have := recoveryLB_pa τ x b; rw [hh] at this; exact this

theorem flags_paf (lb : LbRec C) (p v w : Bool) :
    ({ lb with preparing := p, validating := v, waiting := w } : LbRec C).status = lb.status ∧
    ({ lb with preparing := p, validating := v, waiting := w } : LbRec C).lastTriedBallot =
      lb.lastTriedBallot ∧
    ({ lb with preparing := p, validating := v, waiting := w } : LbRec C).cmds = lb.cmds ∧
    PAF ({ lb with preparing := p, validating := v, waiting := w } : LbRec C) lb :=
  ⟨rfl, rfl, rfl, paf_refl lb⟩

theorem checkWaitingPass_pa (τ : RState C) (alive : Nat → Bool) :
    PAKP τ ((checkWaitingPass τ alive).1, (checkWaitingPass τ alive).2.1) := by
  unfold checkWaitingPass
  dsimp only
  have key := foldl_inv
    (fun acc : RState C × List (Out C) × List InstId × Bool => PAKP τ (acc.1, acc.2.1))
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
    τ.waitingRecoveries (τ, [], [], false) (PAKP.nil (PAK.refl τ)) ?_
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
          exact ⟨hacc.1.trans (recoveryLB_pa_of hr), hacc.2⟩
        · dsimp only
          have he2 := (recoveryLB_some hr).1
          subst he2
          rcases he : endWait σ2 alive iid with _ | ⟨σ3, o⟩
          · exact hacc
          · dsimp only
            have hk := PAKP.seq hacc (endWait_pa σ2 alive iid he)
            have hm := (PAK.refl σ3).modLb_flags iid
              (fun lb => { lb with waiting := false }) (fun _ => ⟨rfl, rfl, rfl, paf_refl _⟩)
            exact ⟨hk.1.trans hm, hk.2⟩

theorem checkWaitingN_pa (alive : Nat → Bool) (k : Nat) (τ : RState C) :
    PAKP τ (checkWaitingN alive k τ) := by
  induction k generalizing τ with
  | zero => exact PAKP.nil (PAK.refl τ)
  | succ k ih =>
    unfold checkWaitingN
    dsimp only
    split
    · exact PAKP.seq (checkWaitingPass_pa τ alive) (ih _)
    · have := checkWaitingPass_pa τ alive
      simpa using this

theorem checkWaiting_pa (τ : RState C) (alive : Nat → Bool) : PAKP τ (checkWaiting τ alive) :=
  checkWaitingN_pa alive _ τ

/-- `committedHere` then `checkWaiting` from `σ1`, with the earlier outputs `os`. -/
theorem commit_chain_pa {τ σ1 : RState C} (hS : PAK τ σ1) (x : InstId) (alive : Nat → Bool)
    {os : List (Out C)}
    (hos : ∀ o ∈ os, NoPAR o ∨ o ∈ (committedHere σ1 x).2 ∨
      o ∈ (checkWaiting (committedHere σ1 x).1 alive).2) :
    PAKP τ ((checkWaiting (committedHere σ1 x).1 alive).1, os) := by
  have hcw := PAKP.seq (committedHere_pa σ1 x) (checkWaiting_pa (committedHere σ1 x).1 alive)
  refine PAKP.chain hS hcw (fun o ho => ?_)
  rcases hos o ho with h | h | h
  · exact Or.inl h
  · exact Or.inr (List.mem_append_left _ h)
  · exact Or.inr (List.mem_append_right _ h)

theorem validateHere_pa (τ : RState C) (x : InstId) (b : Int) (cmds : List C)
    (seq : Int) (deps : List Int) :
    PAK τ (validateHere τ x b cmds seq deps).1 ∧
      (∀ o ∈ (validateHere τ x b cmds seq deps).2.2, NoPAR o) := by
  unfold validateHere
  dsimp only
  refine ⟨(((PAK.refl τ).getOrDefault x).setInst_keep (Mono.getOrDefault_snd_eq τ x) _ (by rfl)
    |>.bumpCrt _ _).updateConflicts _ _ _, ?_⟩
  intro o ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  subst ho; exact noPAR_ev _

theorem wK_pa {τ σ : RState C} (h : PAK τ σ) (x : InstId) (k : Int) : PAK τ (wK σ x k) := by
  unfold wK
  split
  · rename_i r hr
    split
    · exact h.setInst_keep hr _ rfl
    · exact h
  · exact h

/-- `hValidateOK`'s tail after the flag writes: `waitingK`, `waitingRecoveries`, `checkWaiting`,
with the Waitings and the `waitingSent` event before. -/
theorem wait_tail_pa {τ σ : RState C} (h : PAK τ σ) (alive : Nat → Bool) (x : InstId) (k : Int)
    (ws : List (Out C)) (hws : ∀ o ∈ ws, NoPAR o) (l : List InstId) :
    PAKP τ ((checkWaiting { wK σ x k with waitingRecoveries := l } alive).1,
      [.ev (.waitingSent x k)] ++ ws ++
        (checkWaiting { wK σ x k with waitingRecoveries := l } alive).2) := by
  refine PAKP.chain ((wK_pa h x k).waitingRecoveries l) (checkWaiting_pa _ alive) (fun o ho => ?_)
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with (ho | ho) | ho
  · subst ho; exact Or.inl (noPAR_ev _)
  · exact Or.inl (hws o ho)
  · exact Or.inr ho

theorem hValidateOK_pa (τ : RState C) (alive : Nat → Bool) (m : ValidateOK) :
    PAKP τ (hValidateOK τ alive m) := by
  unfold hValidateOK
  dsimp only
  have h0 := (PAK.refl τ).bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact PAKP.nil (h0.trans (recoveryLB_pa_of hr))
  · obtain ⟨he, r, hrr, hlb, -, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hm := h0.modLb m.x (fun _ => { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv })
      (fun r0 lb0 h1 h2 => by
        rw [hrr] at h1; cases h1; rw [hlb] at h2; cases h2; exact ⟨rfl, rfl, rfl, paf_refl _⟩)
    split
    · exact PAKP.nil h0
    split
    · exact PAKP.nil h0
    split
    · exact PAKP.nil hm
    have hm2 := hm.modLb_flags m.x (fun lb => { lb with validating := false })
      (fun _ => ⟨rfl, rfl, rfl, paf_refl _⟩)
    split
    · exact PAKP.of hm2 (recoveryAccept_pa _ alive m.x _ _ _ _)
    split
    · exact PAKP.of hm2 (recoveryAccept_pa _ alive m.x _ _ _ _)
    have hm3 := hm2.modLb_flags m.x (fun lb => { lb with waiting := true })
      (fun _ => ⟨rfl, rfl, rfl, paf_refl _⟩)
    exact wait_tail_pa hm3 alive m.x _ _
      (fun o ho => by
        simp only [List.mem_map, List.mem_filter] at ho
        obtain ⟨q, _, rfl⟩ := ho
        exact noPAR_send (fun _ h => by cases h)) _

theorem rfq_core_pa {τ σa : RState C} (hS : PAK τ σa) (alive : Nat → Bool)
    (x : InstId) (b : Int) (cmd : List C) (seq : Int) (deps : List Int) (sends : List (Out C))
    (hs : ∀ o ∈ sends, NoPAR o) :
    PAKP τ ((hValidateOK (validateHere σa x b cmd seq deps).1 alive
          (validateHere σa x b cmd seq deps).2.1).1,
      (validateHere σa x b cmd seq deps).2.2 ++ sends ++
        (hValidateOK (validateHere σa x b cmd seq deps).1 alive
          (validateHere σa x b cmd seq deps).2.1).2) := by
  have hv := validateHere_pa σa x b cmd seq deps
  have hk := PAKP.of (hS.trans hv.1) (hValidateOK_pa _ alive (validateHere σa x b cmd seq deps).2.1)
  refine ⟨hk.1, fun o ho => ?_⟩
  simp only [List.mem_append] at ho
  rcases ho with (ho | ho) | ho
  · exact hv.2 o ho
  · exact hs o ho
  · exact hk.2 o ho

/-- `recoverFromQuorum` on a bookkeeping that is not PREACCEPTED(_EQ). -/
theorem recoverFromQuorum_pa (τ : RState C) (alive : Nat → Bool) (x : InstId)
    (hnp : ∀ r lb, τ.inst x = some r → r.lb = some lb → isPreAccepted lb.status = false) :
    PAKP τ (recoverFromQuorum τ alive x) := by
  unfold recoverFromQuorum
  split
  · exact PAKP.nil (PAK.refl τ)
  · rename_i lb hlb
    obtain ⟨r, hr, hrl⟩ := bind_lb_some hlb
    dsimp only
    split
    · exact recoveryCommit_pa τ alive x _ _ _
    split
    · exact recoveryAccept_pa τ alive x _ _ _ _
    split
    · exact recoveryAccept_pa τ alive x _ _ _ _
    split
    · exact recoveryAccept_pa τ alive x _ _ _ _
    split
    · exact recoveryAccept_pa τ alive x _ _ _ _
    refine rfq_core_pa ?hSq alive x _ _ _ _ _ ?hsq
    case hSq =>
      exact (PAK.refl τ).modLb_np x _ (fun r1 lb1 h1 h2 => by
        rw [hr] at h1; cases h1; rw [hrl] at h2; cases h2; exact hnp r lb hr hrl)
    case hsq =>
      intro o ho
      simp only [List.mem_map, List.mem_filter] at ho
      obtain ⟨e, _, rfl⟩ := ho
      exact noPAR_send (fun _ h => by cases h)

/-! ## The handlers -/

/-- A handler's result with `m` possibly counted. -/
def PAKPm (mo : Option PreAcceptReply) (τ : RState C) (p : RState C × List (Out C)) : Prop :=
  PAKm mo τ p.1 ∧ ∀ o ∈ p.2, NoPAR o

theorem PAKP.toM {mo : Option PreAcceptReply} {τ : RState C} {p : RState C × List (Out C)}
    (h : PAKP τ p) : PAKPm mo τ p := by
  refine ⟨fun x r lb hr hl hs => ?_, h.2⟩
  obtain ⟨r0, lb0, h1, h2, h3, h4, h5, h6 | h6⟩ := h.1 x r lb hr hl hs
  · exact ⟨r0, lb0, h1, h2, h3, h4, h5, Or.inl h6⟩
  · exact (noCount h6).elim

/-- `x`'s bookkeeping in `σ` (if any) is not PREACCEPTED(_EQ). -/
def NP (σ : RState C) (x : InstId) : Prop :=
  ∀ r lb, σ.inst x = some r → r.lb = some lb → isPreAccepted lb.status = false

theorem np_modLb {σ : RState C} {x : InstId} (h : NP σ x) (f : LbRec C → LbRec C)
    (hf : ∀ lb, isPreAccepted lb.status = false → isPreAccepted (f lb).status = false) :
    NP (model.modLb σ x f) x := by
  intro r lb hr hl
  unfold model.modLb at hr
  split at hr
  · rename_i r0 hr0
    split at hr
    · rename_i lb0 hlb0
      simp only [setInst_inst, upd_same, Option.some.injEq] at hr
      subst hr
      simp only [Option.some.injEq] at hl
      subst hl
      exact hf lb0 (h r0 lb0 hr0 hlb0)
    · exact h r lb hr hl
  · exact h r lb hr hl

/-- Every PREACCEPTED(_EQ) bookkeeping is at its instance's initial ballot. -/
def PASt (σ : RState C) : Prop :=
  ∀ x r lb, σ.inst x = some r → r.lb = some lb → isPreAccepted lb.status = true →
    lb.lastTriedBallot = x.q

theorem hPreAcceptReply_pa (τ : RState C) (alive : Nat → Bool) (m : PreAcceptReply) :
    PAKPm (some m) τ (hPreAcceptReply τ alive m) := by
  unfold hPreAcceptReply
  split
  · exact PAKP.toM (PAKP.nil (PAK.refl τ))
  · rename_i r hr
    split
    · exact PAKP.toM (PAKP.nil (PAK.refl τ))
    · rename_i lb hlb
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have h0 := (PAK.refl τ).bumpRecv m.ballot
      dsimp only
      split
      · exact PAKP.toM (PAKP.nil h0)
      split
      · exact PAKP.toM (PAKP.nil h0)
      split
      · exact PAKP.toM (PAKP.nil h0)
      rename_i hg3
      split
      · exact PAKP.toM (PAKP.nil h0)
      rename_i hg4
      split
      · exact PAKP.toM (PAKP.nil h0)
      split
      · refine PAKP.toM (commit_chain_pa (h0.setInst_np _ _ (fun lb' h' => by
          simp only [Option.some.injEq] at h'; subst h'; exact np_comm)) m.x alive (fun o ho => ?_))
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with (((ho | ho) | ho) | ho) | ho
        · subst ho; exact Or.inl (noPAR_ev _)
        · subst ho; exact Or.inl (noPAR_ev _)
        · exact Or.inr (Or.inl ho)
        · exact Or.inr (Or.inr ho)
        · exact Or.inl (noPAR_sendAll (fun _ h => by cases h) o ho)
      split
      · refine PAKP.toM ⟨h0.setInst_np _ _ (fun lb' h' => by
          simp only [Option.some.injEq] at h'; subst h'; exact np_acc), fun o ho => ?_⟩
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with ho | ho
        · subst ho; exact noPAR_ev _
        · exact noPAR_sendAll (fun _ h => by cases h) o ho
      · refine ⟨fun y r2 lb2 hy hl hs => ?_, fun _ h => by cases h⟩
        by_cases hyx : y = m.x
        · subst hyx
          simp only [setInst_inst, upd_same, Option.some.injEq] at hy
          subst hy
          simp only [Option.some.injEq] at hl
          subst hl
          have hpa : isPreAccepted r.status = true := by
            revert hg3; cases isPreAccepted r.status <;> simp
          have hmb : m.ballot = lb.lastTriedBallot := Decidable.of_not_not hg4
          exact ⟨r, lb, hr, hlb, hs, rfl, rfl, Or.inr ⟨m, rfl, rfl, hmb, hpa, rfl, rfl, rfl⟩⟩
        · simp only [setInst_inst, upd_other _ _ _ _ hyx, bumpRecv_inst] at hy
          exact ⟨r2, lb2, hy, hl, hs, rfl, rfl, Or.inl (paf_refl _)⟩

theorem hAcceptReply_pa (τ : RState C) (alive : Nat → Bool) (m : AcceptReply) :
    PAKP τ (hAcceptReply τ alive m) := by
  unfold hAcceptReply
  split
  · exact PAKP.nil (PAK.refl τ)
  · rename_i r hr
    split
    · exact PAKP.nil (PAK.refl τ)
    · rename_i lb hlb
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have h0 := (PAK.refl τ).bumpRecv m.ballot
      dsimp only
      split
      · exact PAKP.nil h0
      split
      · exact PAKP.nil h0
      split
      · exact PAKP.nil h0
      split
      · refine commit_chain_pa (h0.setInst_np _ _ (fun lb' h' => by
          simp only [Option.some.injEq] at h'; subst h'; exact np_comm)) m.x alive (fun o ho => ?_)
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with ((ho | ho) | ho) | ho
        · subst ho; exact Or.inl (noPAR_ev _)
        · exact Or.inr (Or.inl ho)
        · exact Or.inl (noPAR_sendAll (fun _ h => by cases h) o ho)
        · exact Or.inr (Or.inr ho)
      · exact PAKP.nil (h0.setInst_lb hr' hlb _ _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
          (by rfl) (by rfl) (by rfl))

theorem hPrepareReply_pa (τ : RState C) (alive : Nat → Bool) (m : PrepareReply C)
    (hpa : PASt τ) : PAKP τ (hPrepareReply τ alive m) := by
  unfold hPrepareReply
  dsimp only
  have h0 := (PAK.refl τ).bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact PAKP.nil (h0.trans (recoveryLB_pa_of hr))
  · obtain ⟨he, r, hrr, hlb, hltb, hinit, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hnp0 : NP (τ.bumpRecv m.ballot) m.x := by
      intro r1 lb1 h1 h2
      rw [hrr] at h1; cases h1; rw [hlb] at h2; cases h2
      cases hs : isPreAccepted lb.status
      · rfl
      · have hq := hpa m.x r lb (by simpa using hrr) hlb hs
        rw [hltb] at hq
        simp [isInitialBallot, hq] at hinit
    have hm := h0.modLb m.x (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] })
      (fun r0 lb0 h1 h2 => by
        rw [hrr] at h1; cases h1; rw [hlb] at h2; cases h2; exact ⟨rfl, rfl, rfl, paf_refl _⟩)
    have hnp1 := np_modLb hnp0 (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] })
      (fun _ _ => hnp0 r lb hrr hlb)
    split
    · exact PAKP.nil h0
    split
    · exact PAKP.nil h0
    split
    · exact PAKP.of hm (checkWaiting_pa _ alive)
    split
    · exact PAKP.nil hm
    have hm2 := hm.modLb_flags m.x (fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length })
      (fun _ => ⟨rfl, rfl, rfl, paf_refl _⟩)
    have hnp2 := np_modLb hnp1 (fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length })
      (fun _ h => h)
    exact PAKP.seq (PAKP.of hm2 (recoverFromQuorum_pa _ alive m.x hnp2)) (checkWaiting_pa _ alive)

theorem hRecover_pa (τ : RState C) (alive : Nat → Bool) (x : InstId) :
    PAKP τ (hRecover τ alive x) := by
  unfold hRecover
  have key : ∀ (τ0 : RState C) (r0 : InstRec C) (stop : Bool), PAK τ τ0 →
      PAKP τ (if stop = true then (τ0, ([] : List (Out C))) else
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
    · exact PAKP.nil h0
    · split
      · exact PAKP.nil h0
      · refine ⟨h0.setInst_np _ _ (fun lb' h' => by
          simp only [Option.some.injEq] at h'; subst h'; exact np_none), fun o ho => ?_⟩
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with ho | ho
        · subst ho; exact noPAR_ev _
        · unfold bcastPrepare at ho; exact noPAR_sendAll (fun _ h => by cases h) o ho
  rcases hh : τ.inst x with _ | r0
  · exact key _ newInstanceDefault false ((PAK.refl τ).setInst_np _ _ (fun lb h' => by
      simp [newInstanceDefault] at h'))
  · exact key _ _ _ (PAK.refl τ)

/-- `startPhase1`: one new PREACCEPTED bookkeeping, with its own pre-accept logged. -/
theorem startPhase1_pa (σ : RState C) (alive : Nat → Bool) (cmds : List C) (x : InstId)
    (props : List (Proposal C)) :
    (∀ y r lb, (startPhase1 σ alive cmds x props).1.inst y = some r → r.lb = some lb →
      isPreAccepted lb.status = true →
      (∃ r0 lb0, σ.inst y = some r0 ∧ r0.lb = some lb0 ∧ isPreAccepted lb0.status = true ∧
        lb.lastTriedBallot = lb0.lastTriedBallot ∧ lb.cmds = lb0.cmds ∧ PAF lb lb0) ∨
      (y = x ∧ lb.lastTriedBallot = σ.id ∧ lb.preAcceptOKs = 0 ∧ lb.allEqual = true ∧
        ∃ c, lb.cmds = some c ∧
          Out.ev (.preAccepted x σ.id c lb.seq lb.deps ⟨c, lb.seq, lb.deps⟩) ∈
            (startPhase1 σ alive cmds x props).2)) ∧
    ∀ o ∈ (startPhase1 σ alive cmds x props).2, NoPAR o := by
  unfold startPhase1
  dsimp only
  refine ⟨fun y r lb hy hl hs => ?_, fun o ho => ?_⟩
  · by_cases hyx : y = x
    · subst hyx
      simp only [updateConflicts_inst, setInst_inst, upd_same, Option.some.injEq] at hy
      subst hy
      simp only [Option.some.injEq] at hl
      subst hl
      exact Or.inr ⟨rfl, rfl, rfl, rfl, _, rfl, List.mem_append_left _ (List.mem_singleton.mpr rfl)⟩
    · simp only [updateConflicts_inst, setInst_inst, upd_other _ _ _ _ hyx] at hy
      exact Or.inl ⟨r, lb, hy, hl, hs, rfl, rfl, paf_refl _⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with ho | ho
    · subst ho; exact noPAR_ev _
    · exact noPAR_sendAll (fun _ h => by cases h) o ho

/-- `hPreAccept`: its PreAcceptOK goes with its pre-accept, at an instance held at NONE or not at all. -/
theorem hPreAccept_pa (τ : RState C) (m : PreAccept C) :
    PAK τ (hPreAccept τ m).1 ∧ ∀ q a, Out.send q (.preAcceptReply a) ∈ (hPreAccept τ m).2 →
      a.x = m.x ∧ (∀ r, τ.inst m.x = some r → r.status = stNONE) ∧
      ∃ c s d, Out.ev (.preAccepted a.x a.ballot c s d ⟨c, a.seq, a.deps⟩) ∈ (hPreAccept τ m).2 := by
  have key : ∀ σ' : RState C, σ'.inst = τ.inst → (getOrDefault σ' m.x).2.status = stNONE →
      ∀ r', τ.inst m.x = some r' → r'.status = stNONE := by
    intro σ' he hs r' hr'
    have : (getOrDefault σ' m.x).2 = r' := by unfold getOrDefault; simp [he, hr']
    rw [← this]; exact hs
  unfold hPreAccept
  dsimp only
  split
  · exact ⟨((PAK.refl τ).bumpRecv _ |>.bumpCrt _ _).getOrDefault _, fun q a h => by cases h⟩
  · rename_i hg
    refine ⟨((((PAK.refl τ).bumpRecv _ |>.bumpCrt _ _).getOrDefault _).setInst_keep
      (Mono.getOrDefault_snd_eq _ _) _ (by rfl)).updateConflicts _ _ _, fun q a h => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · cases h
    · injection h with _ h; injection h with h; subst h
      simp only [not_or, Bool.not_eq_false, ne_eq, Decidable.not_not] at hg
      exact ⟨rfl, key _ (by simp) hg.2.2, _, _, _, List.mem_cons_self⟩

/-- `hPropose`. -/
theorem hPropose_pa (τ : RState C) (alive : Nat → Bool) (props : List (Proposal C)) :
    (∀ y r lb, (hPropose τ alive props).1.inst y = some r → r.lb = some lb →
      isPreAccepted lb.status = true →
      (∃ r0 lb0, τ.inst y = some r0 ∧ r0.lb = some lb0 ∧ isPreAccepted lb0.status = true ∧
        lb.lastTriedBallot = lb0.lastTriedBallot ∧ lb.cmds = lb0.cmds ∧ PAF lb lb0) ∨
      (y.q = τ.id ∧ lb.lastTriedBallot = τ.id ∧ lb.preAcceptOKs = 0 ∧ lb.allEqual = true ∧
        ∃ c, lb.cmds = some c ∧
          Out.ev (.preAccepted y τ.id c lb.seq lb.deps ⟨c, lb.seq, lb.deps⟩) ∈
            (hPropose τ alive props).2)) ∧
    ∀ o ∈ (hPropose τ alive props).2, NoPAR o := by
  unfold hPropose
  split
  · exact ⟨fun y r lb hy hl hs => Or.inl ⟨r, lb, hy, hl, hs, rfl, rfl, paf_refl _⟩,
      fun _ h => by cases h⟩
  · obtain ⟨h1, h2⟩ := startPhase1_pa { τ with crtInstance := upd τ.crtInstance τ.id (τ.crtInstance τ.id + 1) }
      alive (props.map (·.cmd)) ⟨τ.id, (τ.crtInstance τ.id + 1).toNat⟩ props
    refine ⟨fun y r lb hy hl hs => ?_, h2⟩
    rcases h1 y r lb hy hl hs with h | ⟨rfl, h3, h4, h5, c, h6, h7⟩
    · exact Or.inl h
    · exact Or.inr ⟨rfl, h3, h4, h5, c, h6, h7⟩

/-- Every other message's handler. -/
theorem hMsg_pa (τ : RState C) (alive : Nat → Bool) (m : Msg C) (hpa : PASt τ)
    (hm1 : ∀ a, m ≠ .preAccept a) (hm2 : ∀ a, m ≠ .preAcceptReply a) :
    PAKP τ (hMsg τ alive m) := by
  have h := PAK.refl τ
  cases m with
  | preAccept a => exact absurd rfl (hm1 a)
  | preAcceptReply a => exact absurd rfl (hm2 a)
  | prepareReply p => exact hPrepareReply_pa τ alive p hpa
  | acceptReply a => exact hAcceptReply_pa τ alive a
  | validateOK a => exact hValidateOK_pa τ alive a
  | prepare m =>
    unfold hMsg hPrepare; dsimp only; split
    · exact PAKP.nil (h.bumpRecv _ |>.getOrDefault _)
    · refine ⟨(h.bumpRecv _ |>.getOrDefault _).setInst_keep (Mono.getOrDefault_snd_eq _ _) _ (by rfl),
        fun o ho => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho; exact noPAR_send (fun _ h => by cases h)
  | accept m =>
    unfold hMsg hAccept; dsimp only; split
    · exact PAKP.nil ((h.bumpRecv _ |>.bumpCrt _ _).getOrDefault _)
    · split
      · refine ⟨(h.bumpRecv _ |>.bumpCrt _ _).getOrDefault _, fun o ho => ?_⟩
        simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        subst ho; exact noPAR_send (fun _ h => by cases h)
      · refine ⟨((h.bumpRecv _ |>.bumpCrt _ _).getOrDefault _ |>.setInst_keep
          (Mono.getOrDefault_snd_eq _ _) _ (by rfl)).updateConflicts _ _ _, fun o ho => ?_⟩
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at ho
        rcases ho with ho | ho
        · subst ho; exact noPAR_ev _
        · subst ho; exact noPAR_send (fun _ h => by cases h)
  | commit m =>
    unfold hMsg hCommit; dsimp only; split
    · exact PAKP.nil ((h.bumpCrt _ _ |>.bumpRecv _).getOrDefault _)
    · split
      · exact PAKP.nil ((h.bumpCrt _ _ |>.bumpRecv _).getOrDefault _)
      · refine commit_chain_pa (((h.bumpCrt _ _ |>.bumpRecv _).getOrDefault _ |>.setInst_keep
          (Mono.getOrDefault_snd_eq _ _) _ (by rfl)).updateConflicts _ _ _) _ alive (fun o ho => ?_)
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with (ho | ho) | ho
        · subst ho; exact Or.inl (noPAR_ev _)
        · exact Or.inr (Or.inl ho)
        · exact Or.inr (Or.inr ho)
  | validate m =>
    unfold hMsg hValidate; dsimp only; split
    · exact PAKP.nil (h.bumpRecv _ |>.getOrDefault _)
    · have hv := validateHere_pa (getOrDefault (τ.bumpRecv m.ballot) m.x).1 m.x m.ballot m.command
        m.seq m.deps
      refine ⟨(h.bumpRecv _ |>.getOrDefault _).trans hv.1, fun o ho => ?_⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with ho | ho
      · exact hv.2 o ho
      · subst ho; exact noPAR_send (fun _ h => by cases h)
  | waiting m =>
    unfold hMsg hWaiting; dsimp only; split
    · exact PAKP.nil h
    · refine PAKP.of ?_ (checkWaiting_pa _ alive)
      split
      · exact (h.getOrDefault _).setInst_keep (Mono.getOrDefault_snd_eq _ _) _ rfl
      · exact h.getOrDefault _

/-! ## The system invariant -/

/-- A PreAcceptOK about `x`. -/
def isPARx (x : InstId) : Msg C → Bool
  | .preAcceptReply a => decide (a.x = x)
  | _ => false

/-- The counted replies merged onto the initial attributes (`mergeAttributes` in turn). -/
def mergeAll (s0 : Int) (d0 : List Int) (L : List (Nat × PreAcceptReply)) : Int × List Int :=
  L.foldl (fun sd pa => mergeAttributes sd.1 sd.2 pa.2.seq pa.2.deps) (s0, d0)

/-- **A-lb, PA phase**, for a bookkeeping `lb` of `x` at replica `l`. -/
def PAOK (S : Sys C) (l : Nat) (x : InstId) (lb : LbRec C) : Prop :=
  isPreAccepted lb.status = true →
    lb.lastTriedBallot = x.q ∧ x.q = l ∧
    ∃ c s0 d0, (l, Ev.preAccepted x x.q c s0 d0 ⟨c, s0, d0⟩) ∈ S.evs ∧ lb.cmds = some c ∧
    ∃ L : List (Nat × PreAcceptReply), L.length = lb.preAcceptOKs ∧ (L.map (·.1)).Nodup ∧
      (∀ pa ∈ L, (pa.1, l, Msg.preAcceptReply pa.2) ∈ S.sent ∧ pa.2.x = x ∧ pa.2.ballot = x.q ∧
        ∀ m ∈ S.net pa.1 l, isPARx x m = false) ∧
      (lb.seq, lb.deps) = mergeAll s0 d0 L ∧
      (lb.allEqual = true → ∀ pa ∈ L, pa.2.seq = s0 ∧ pa.2.deps = d0)

/-- The PA-phase invariant: every PreAcceptOK goes with its sender's pre-accept, a stream holds at
most one PreAcceptOK per instance, and every bookkeeping satisfies `PAOK`. -/
structure PAInv (S : Sys C) : Prop where
  msg : ∀ fr to a, (fr, to, Msg.preAcceptReply a) ∈ S.sent →
    ∃ c s d, (fr, Ev.preAccepted a.x a.ballot c s d ⟨c, a.seq, a.deps⟩) ∈ S.evs
  one : ∀ fr to x, (S.net fr to).countP (isPARx x) ≤ 1
  st : ∀ l x r lb, (S.rs l).inst x = some r → r.lb = some lb → PAOK S l x lb

theorem PAInv.pst {S : Sys C} (h : PAInv S) (l : Nat) : PASt (S.rs l) :=
  fun x r lb hr hl hs => (h.st l x r lb hr hl hs).1

theorem mem_sendTo {os : List (Out C)} {to : Nat} {m : Msg C}
    (h : m ∈ os.filterMap (Out.sendTo to)) : Out.send to m ∈ os := by
  simp only [List.mem_filterMap] at h
  obtain ⟨o, ho, h⟩ := h
  cases o with
  | send t m' =>
    by_cases ht : t = to
    · subst ht; simp only [Out.sendTo, ite_true, Option.some.injEq] at h; subst h; exact ho
    · simp [Out.sendTo, ht] at h
  | _ => simp [Out.sendTo] at h

/-- The PreAcceptOKs a step's outputs send: each with its pre-accept, none sent before for its
instance, at most one per stream and instance. -/
def ParOK (S : Sys C) (i : Nat) (os : List (Out C)) : Prop :=
  (∀ q a, Out.send q (.preAcceptReply a) ∈ os →
    (∃ c s d, Out.ev (.preAccepted a.x a.ballot c s d ⟨c, a.seq, a.deps⟩) ∈ os) ∧
    ∀ to a', (i, to, Msg.preAcceptReply a') ∈ S.sent → a'.x ≠ a.x) ∧
  ∀ q x, (os.filterMap (Out.sendTo q)).countP (isPARx x) ≤ 1

theorem parOK_of {S : Sys C} {i : Nat} {os : List (Out C)} (h : ∀ o ∈ os, NoPAR o) :
    ParOK S i os := by
  refine ⟨fun q a ha => absurd rfl (h _ ha q a), fun q x => ?_⟩
  rw [List.countP_eq_zero.mpr]
  · exact Nat.zero_le _
  · intro m hm
    have := h _ (mem_sendTo hm) q
    cases m <;> simp_all [isPARx]

/-- A system with the same replicas and history, its streams shrunk. -/
theorem PAInv.shrink {S S1 : Sys C} (hI : PAInv S) (hrs : S1.rs = S.rs) (hsent : S1.sent = S.sent)
    (hevs : S1.evs = S.evs) (hnet : ∀ fr to, List.Sublist (S1.net fr to) (S.net fr to)) : PAInv S1 := by
  refine ⟨fun fr to a h => ?_, fun fr to x => ?_, fun l x r lb hr hl hs => ?_⟩
  · rw [hsent] at h; rw [hevs]; exact hI.msg fr to a h
  · exact Nat.le_trans (hnet fr to).countP_le (hI.one fr to x)
  · rw [hrs] at hr
    obtain ⟨h1, h2, c, s0, d0, h3, h4, L, h5, h6, h7, h8, h9⟩ := hI.st l x r lb hr hl hs
    refine ⟨h1, h2, c, s0, d0, hevs ▸ h3, h4, L, h5, h6, fun pa hpa => ?_, h8, h9⟩
    obtain ⟨a1, a2, a3, a4⟩ := h7 pa hpa
    exact ⟨hsent ▸ a1, a2, a3, fun m hm => a4 m ((hnet _ _).subset hm)⟩

/-- A bookkeeping kept (or counted) over a step: its `PAOK` from the one before. -/
theorem paok_keep {S S' : Sys C} {l : Nat} {x : InstId} {lb lb0 : LbRec C}
    (h0 : PAOK S l x lb0) (hs0 : isPreAccepted lb0.status = true)
    (hb : lb.lastTriedBallot = lb0.lastTriedBallot) (hc : lb.cmds = lb0.cmds) (hf : PAF lb lb0)
    (hsent : ∀ a ∈ S.sent, a ∈ S'.sent) (hevs : ∀ a ∈ S.evs, a ∈ S'.evs)
    (hnet : ∀ p m, (p, l, Msg.preAcceptReply m) ∈ S.sent → m.x = x →
      (∀ m' ∈ S.net p l, isPARx x m' = false) → ∀ m' ∈ S'.net p l, isPARx x m' = false) :
    PAOK S' l x lb := by
  intro _
  obtain ⟨h1, h2, c, s0, d0, h3, h4, L, h5, h6, h7, h8, h9⟩ := h0 hs0
  obtain ⟨f1, f2, f3, f4⟩ := hf
  refine ⟨hb.trans h1, h2, c, s0, d0, hevs _ h3, hc.trans h4, L, h5.trans f1.symm, h6,
    fun pa hpa => ?_, by rw [f2, f3]; exact h8, fun he => h9 (f4 ▸ he)⟩
  obtain ⟨a1, a2, a3, a4⟩ := h7 pa hpa
  exact ⟨hsent _ a1, a2, a3, hnet _ _ a1 a2 a4⟩

/-- **The step lemma**: from a system `S1` (the pre-state, its streams possibly shrunk), replica `i`
applies `(σ, os)`. -/
theorem PAInv.apply {S1 : Sys C} (hI : PAInv S1) (hns : netSent S1) (i : Nat) (σ : RState C)
    (os : List (Out C)) (hpo : ParOK S1 i os)
    (hst : ∀ x r lb, σ.inst x = some r → r.lb = some lb → PAOK (S1.apply i σ os) i x lb) :
    PAInv (S1.apply i σ os) := by
  have hsent : ∀ a ∈ S1.sent, a ∈ (S1.apply i σ os).sent := fun a h => by
    simp only [Sys.apply_sent]; exact List.mem_append_left _ h
  have hevs : ∀ a ∈ S1.evs, a ∈ (S1.apply i σ os).evs := fun a h => by
    simp only [Sys.apply_evs]; exact List.mem_append_left _ h
  refine ⟨fun fr to a h => ?_, fun fr to x => ?_, fun l x r lb hr hl => ?_⟩
  · simp only [Sys.apply_sent, List.mem_append, List.mem_filterMap] at h
    rcases h with h | ⟨o, ho, h⟩
    · obtain ⟨c, s, d, he⟩ := hI.msg fr to a h
      exact ⟨c, s, d, hevs _ he⟩
    · cases o with
      | send q m =>
        simp only [Out.sendOf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨⟨c, s, d, he⟩, -⟩ := hpo.1 _ _ ho
        refine ⟨c, s, d, ?_⟩
        simp only [Sys.apply_evs, List.mem_append, List.mem_filterMap]
        exact Or.inr ⟨_, he, rfl⟩
      | _ => simp [Out.sendOf] at h
  · simp only [Sys.apply_net, List.countP_append]
    split
    · rename_i hfr; subst hfr
      by_cases h0 : (os.filterMap (Out.sendTo to)).countP (isPARx x) = 0
      · rw [h0]; exact hI.one fr to x
      · obtain ⟨m, hm, hmx⟩ := List.countP_pos_iff.mp (Nat.pos_of_ne_zero h0)
        cases m with
        | preAcceptReply a =>
          have hax : a.x = x := by simpa [isPARx] using hmx
          have hnone := (hpo.1 _ _ (mem_sendTo hm)).2
          rw [List.countP_eq_zero.mpr (fun m' hm' => ?_)]
          · simpa using hpo.2 to x
          · cases m' with
            | preAcceptReply a' =>
              simp only [isPARx, decide_eq_true_eq]
              intro ha'
              exact hnone to a' (hns _ _ _ hm') (ha'.trans hax.symm)
            | _ => simp [isPARx]
        | _ => simp [isPARx] at hmx
    · simpa using hI.one fr to x
  · simp only [Sys.apply_rs, upd_apply] at hr
    split at hr
    · rename_i hli; subst hli; exact hst x r lb hr hl
    · intro hs
      obtain ⟨h1, h2, c, s0, d0, h3, h4, L, h5, h6, h7, h8, h9⟩ := hI.st l x r lb hr hl hs
      refine ⟨h1, h2, c, s0, d0, hevs _ h3, h4, L, h5, h6, fun pa hpa => ?_, h8, h9⟩
      obtain ⟨a1, a2, a3, a4⟩ := h7 pa hpa
      refine ⟨hsent _ a1, a2, a3, fun m hm => ?_⟩
      simp only [Sys.apply_net, List.mem_append] at hm
      rcases hm with hm | hm
      · exact a4 m hm
      · split at hm
        · rename_i hpi; subst hpi
          cases m with
          | preAcceptReply a =>
            simp only [isPARx, decide_eq_false_iff_not]
            intro hax
            exact (hpo.1 _ _ (mem_sendTo hm)).2 l pa.2 a1 (a2.trans hax.symm)
          | _ => rfl
        · cases hm

/-- One of a step's own bookkeepings, kept: its `PAOK` from the pre-state's. -/
theorem keep1 {S1 : Sys C} (hI : PAInv S1) (hself : ∀ fr to m, (fr, to, m) ∈ S1.sent → fr ≠ to)
    (i : Nat) (σ : RState C) (os : List (Out C)) {x : InstId} {r0 : InstRec C} {lb0 lb : LbRec C}
    (h1 : (S1.rs i).inst x = some r0) (h2 : r0.lb = some lb0)
    (h3 : isPreAccepted lb0.status = true) (h4 : lb.lastTriedBallot = lb0.lastTriedBallot)
    (h5 : lb.cmds = lb0.cmds) (hf : PAF lb lb0) : PAOK (S1.apply i σ os) i x lb := by
  refine paok_keep (hI.st i x r0 lb0 h1 h2) h3 h4 h5 hf
    (fun a h => by simp only [Sys.apply_sent]; exact List.mem_append_left _ h)
    (fun a h => by simp only [Sys.apply_evs]; exact List.mem_append_left _ h)
    (fun p m hp _ ha m' hm' => ?_)
  simp only [Sys.apply_net, if_neg (hself p i _ hp), List.append_nil] at hm'
  exact ha m' hm'

/-- A step's own bookkeepings, kept by `PAK`. -/
theorem stKeep {S1 : Sys C} (hI : PAInv S1) (hself : ∀ fr to m, (fr, to, m) ∈ S1.sent → fr ≠ to)
    (i : Nat) (σ : RState C) (os : List (Out C)) (hk : PAK (S1.rs i) σ) :
    ∀ x r lb, σ.inst x = some r → r.lb = some lb → PAOK (S1.apply i σ os) i x lb := by
  intro x r lb hr hl hs
  obtain ⟨r0, lb0, h1, h2, h3, h4, h5, hf | hc⟩ := hk x r lb hr hl hs
  · exact keep1 hI hself i σ os h1 h2 h3 h4 h5 hf hs
  · exact (noCount hc).elim

theorem hPreAccept_count (τ : RState C) (m : PreAccept C) (q : Nat) (x : InstId) :
    ((hPreAccept τ m).2.filterMap (Out.sendTo q)).countP (isPARx x) ≤ 1 := by
  refine Nat.le_trans (List.countP_le_length) ?_
  unfold hPreAccept; dsimp only; split
  · simp
  · simp only [List.filterMap_cons, Out.sendTo, List.filterMap_nil]; split <;> simp

theorem net_shrink_sub (S : Sys C) (fr to : Nat) (m : Msg C) (rest : List (Msg C))
    (hnet : S.net fr to = m :: rest) (a b : Nat) :
    List.Sublist (({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C).net a b) (S.net a b) := by
  show List.Sublist (upd S.net fr (upd (S.net fr) to rest) a b) (S.net a b)
  by_cases ha : a = fr
  · subst ha
    by_cases hb : b = to
    · subst hb; simp only [upd_same]; rw [hnet]; exact List.sublist_cons_self _ _
    · simp only [upd_same, upd_other _ _ _ _ hb]; exact List.Sublist.refl _
  · simp only [upd_other _ _ _ _ ha]; exact List.Sublist.refl _

theorem paInv_step {S S' : Sys C} (hR : Reachable S) (hI : PAInv S) (hs : Step S S') :
    PAInv S' := by
  have hN := namesInv_reachable S hR
  have hB := ballotInv_reachable S hR
  have hSf := selfInv_reachable S hR
  have hself : ∀ fr to m, (fr, to, m) ∈ S.sent → fr ≠ to := fun fr to m h => (hSf.msg fr to m h).1
  cases hs with
  | propose i alive props hi _ _ =>
    dsimp only
    obtain ⟨hp1, hp2⟩ := hPropose_pa (S.rs i) alive props
    refine hI.apply hB.net i _ _ (parOK_of hp2) (fun x r lb hr hl hs => ?_)
    rcases hp1 x r lb hr hl hs with ⟨r0, lb0, h1, h2, h3, h4, h5, h6⟩ | ⟨hq, hb, h0, -, c, hc, hev⟩
    · exact keep1 hI hself i _ _ h1 h2 h3 h4 h5 h6 hs
    · skip
      have hid := hN.id i
      rw [hid] at hq hb hev
      refine ⟨by rw [hb, hq], hq, c, lb.seq, lb.deps, ?_, hc, [], h0.symm, List.nodup_nil,
        (fun pa hpa => by cases hpa), rfl, (fun _ pa hpa => by cases hpa)⟩
      rw [hq]
      simp only [Sys.apply_evs, List.mem_append, List.mem_filterMap]
      exact Or.inr ⟨_, hev, rfl⟩
  | deliver fr to alive m rest hto hnet =>
    dsimp only
    have hhead : m ∈ S.net fr to := by rw [hnet]; exact List.mem_cons_self ..
    have hsub := net_shrink_sub S fr to m rest hnet
    have hI1 := hI.shrink (S1 := { S with net := upd S.net fr (upd (S.net fr) to rest) }) rfl rfl
      rfl hsub
    have hns1 : netSent ({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C) :=
      fun a b m' hm' => hB.net a b m' ((hsub a b).subset hm')
    cases m with
    | preAcceptReply a =>
      have hk := hPreAcceptReply_pa (S.rs to) alive a
      refine hI1.apply hns1 to _ _ (parOK_of hk.2) (fun x r lb hr hl hs => ?_)
      obtain ⟨r0, lb0, h1, h2, h3, h4, h5, hf | hc⟩ := hk.1 x r lb hr hl hs
      · exact keep1 hI1 hself to _ _ h1 h2 h3 h4 h5 hf hs
      obtain ⟨a', hma, hax, hab, hpa0, hk1, hk2, hk3⟩ := hc
      cases hma
      skip
      obtain ⟨g1, g2, c, s0, d0, g3, g4, L, g5, g6, g7, g8, g9⟩ := hI.st to x r0 lb0 h1 h2 h3
      have hsentA : (fr, to, Msg.preAcceptReply a) ∈ S.sent := hB.net fr to _ hhead
      have hfrto : fr ≠ to := hself _ _ _ hsentA
      have hpx : isPARx (C := C) x (Msg.preAcceptReply a) = true := by simp [isPARx, hax]
      have hrest : ∀ m' ∈ rest, isPARx x m' = false := by
        have h1' := hI.one fr to x
        rw [hnet, List.countP_cons, if_pos hpx] at h1'
        have h0 : rest.countP (isPARx x) = 0 := by omega
        intro m' hm'
        have := List.countP_eq_zero.mp h0 m' hm'
        simpa using this
      have hnew : fr ∉ L.map (·.1) := by
        intro hm
        obtain ⟨pa, hpa, hpe⟩ := List.mem_map.mp hm
        have := (g7 pa hpa).2.2.2 _ (hpe ▸ hhead)
        rw [hpx] at this; cases this
      obtain ⟨-, hiS, hiD⟩ := pa_triple hR h1 hpa0 g3
      refine ⟨h4.trans g1, g2, c, s0, d0, ?_, h5.trans g4, L ++ [(fr, a)], ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Sys.apply_evs]; exact List.mem_append_left _ g3
      · simp [g5, hk1]
      · rw [List.map_append]
        exact (List.perm_append_singleton _ _).nodup_iff.mpr (List.nodup_cons.mpr ⟨hnew, g6⟩)
      · intro pa hpa
        rcases List.mem_append.mp hpa with hpa | hpa
        · obtain ⟨a1, a2, a3, a4⟩ := g7 pa hpa
          refine ⟨by simp only [Sys.apply_sent]; exact List.mem_append_left _ a1, a2, a3,
            fun m' hm' => ?_⟩
          simp only [Sys.apply_net, if_neg (hself _ _ _ a1), List.append_nil] at hm'
          exact a4 m' ((hsub _ _).subset hm')
        · simp only [List.mem_singleton] at hpa; subst hpa
          refine ⟨by simp only [Sys.apply_sent]; exact List.mem_append_left _ hsentA, hax,
            hab.trans g1, fun m' hm' => ?_⟩
          simp only [Sys.apply_net, if_neg hfrto, List.append_nil, upd_same] at hm'
          exact hrest m' hm'
      · unfold mergeAll at g8 ⊢
        rw [List.foldl_append, ← g8]
        exact hk2
      · intro he pa hpa
        rw [hk3] at he
        simp only [Bool.and_eq_true, beq_iff_eq, sameDeps] at he
        obtain ⟨he0, hs1, hd1⟩ := he
        rcases List.mem_append.mp hpa with hpa | hpa
        · exact g9 he0 pa hpa
        · simp only [List.mem_singleton] at hpa; subst hpa
          refine ⟨hs1.trans hiS, ?_⟩
          show a.deps = d0
          rw [hd1, hiD]; rfl
    | preAccept pm =>
      have hk := hPreAccept_pa (S.rs to) pm
      refine hI1.apply hns1 to _ _ ⟨fun q a ha => ?_, fun q x => hPreAccept_count _ _ q x⟩
        (stKeep hI1 hself to _ _ hk.1)
      obtain ⟨hax, hnone, ev⟩ := hk.2 q a ha
      refine ⟨ev, fun to' a' hs' hx => ?_⟩
      obtain ⟨c, s, d, he⟩ := hI.msg to to' a' hs'
      obtain ⟨r, hr, hne⟩ := hN.evPA _ _ _ _ _ _ _ he
      rw [hx, hax] at hr
      exact hne (hnone r hr)
    | _ =>
      refine hI1.apply hns1 to _ _ (parOK_of (hMsg_pa (S.rs to) alive _ (hI.pst to) ?_ ?_).2)
        (stKeep hI1 hself to _ _ (hMsg_pa (S.rs to) alive _ (hI.pst to) ?_ ?_).1)
      all_goals (intro _ h; cases h)
  | lose fr to m rest hnet =>
    exact hI.shrink rfl rfl rfl (net_shrink_sub S fr to m rest hnet)
  | recover i alive x0 hi _ _ =>
    dsimp only
    have hk := hRecover_pa (S.rs i) alive x0
    exact hI.apply hB.net i _ _ (parOK_of hk.2) (stKeep hI hself i _ _ hk.1)
  | beLeader i _ =>
    refine ⟨hI.msg, hI.one, fun l x r lb hr hl => ?_⟩
    by_cases h : l = i
    · subst h; simp at hr; exact hI.st l x r lb hr hl
    · simp [upd_other _ _ _ _ h] at hr; exact hI.st l x r lb hr hl

theorem paInv_init (t : Bool) : PAInv (Sys.init (C := C) t) :=
  ⟨fun _ _ _ h => by simp [Sys.init] at h, fun _ _ _ => by simp [Sys.init],
    fun l x r lb h => by simp [Sys.init, RState.init] at h⟩

/-- Every reachable system satisfies `PAInv`. -/
theorem paInv_reachable : ∀ S : Sys C, Reachable S → PAInv S :=
  reachable_induction _ paInv_init (fun _ _ hR hI hs => paInv_step hR hI hs)

end LbPA

open LbPA in
/-- **A-lb, PA phase** (§11.2): a bookkeeping of `x` at `l` at status PREACCEPTED(_EQ) is `l`'s own
instance at the initial ballot, with `l`'s own pre-accept `(c, s0, d0)` (payload `lb.cmds`), and a
list of `lb.preAcceptOKs` distinct repliers, each another replica that sent `l` a PreAcceptOK for
`x` at the initial ballot, delivered (none left in its stream to `l`), after pre-accepting `x`
reporting that reply's attributes; the replies merge onto `(s0, d0)` to `(lb.seq, lb.deps)`, and
`allEqual` means each reported `(s0, d0)`. -/
theorem lbPA_reachable (S : Sys C) (hR : Reachable S) (l : Nat) (x : InstId) (r : InstRec C)
    (lb : LbRec C) (hr : (S.rs l).inst x = some r) (hl : r.lb = some lb)
    (hs : isPreAccepted lb.status = true) :
    lb.lastTriedBallot = x.q ∧ x.q = l ∧
    ∃ c s0 d0, (l, Ev.preAccepted x x.q c s0 d0 ⟨c, s0, d0⟩) ∈ S.evs ∧ lb.cmds = some c ∧
    ∃ L : List (Nat × PreAcceptReply), L.length = lb.preAcceptOKs ∧ (L.map (·.1)).Nodup ∧
      (∀ pa ∈ L, pa.1 ≠ l ∧ (pa.1, l, Msg.preAcceptReply pa.2) ∈ S.sent ∧ pa.2.x = x ∧
        pa.2.ballot = x.q ∧ (∀ m ∈ S.net pa.1 l, isPARx x m = false) ∧
        ∃ c' s d, (pa.1, Ev.preAccepted x x.q c' s d ⟨c', pa.2.seq, pa.2.deps⟩) ∈ S.evs) ∧
      (lb.seq, lb.deps) = mergeAll s0 d0 L ∧
      (lb.allEqual = true → ∀ pa ∈ L, pa.2.seq = s0 ∧ pa.2.deps = d0) := by
  have hI := paInv_reachable S hR
  obtain ⟨h1, h2, c, s0, d0, h3, h4, L, h5, h6, h7, h8, h9⟩ := hI.st l x r lb hr hl hs
  refine ⟨h1, h2, c, s0, d0, h3, h4, L, h5, h6, fun pa hpa => ?_, h8, h9⟩
  obtain ⟨a1, a2, a3, a4⟩ := h7 pa hpa
  obtain ⟨c', s, d, he⟩ := hI.msg _ _ _ a1
  rw [a2, a3] at he
  exact ⟨(no_self_sends S hR _ _ _ a1).1, a1, a2, a3, a4, c', s, d, he⟩

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

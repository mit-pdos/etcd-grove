/-
Bookkeeping provenance (notes/epaxos-optimized-quorum-plan.md §11.2, A-lb's first item): no handler
but `hRecover` and `startPhase1` creates a leader bookkeeping or changes its `lastTriedBallot`
(`LbKeep`), and every acceptance a handler logs, and every Accept it sends, is at the
`lastTriedBallot` of a bookkeeping the replica held before the step (`AccProv`), except
`handleAccept`'s, which is the message's.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Prim

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

/-- `x` has, in `σ`, a bookkeeping whose last tried ballot is `b`. -/
def lbAt (σ : RState C) (x : InstId) (b : Int) : Prop :=
  ∃ r lb, σ.inst x = some r ∧ r.lb = some lb ∧ lb.lastTriedBallot = b

/-- Every bookkeeping of `σ'` is one of `σ`'s, as far as its instance and ballot go. -/
def LbKeep (σ σ' : RState C) : Prop :=
  ∀ x r' lb', σ'.inst x = some r' → r'.lb = some lb' → lbAt σ x lb'.lastTriedBallot

/-- An output's acceptances and Accepts are at a bookkeeping ballot of `σ`. -/
def AccProv (σ : RState C) : Out C → Prop
  | .ev (.accepted x b _) => lbAt σ x b
  | .send _ (.accept m) => lbAt σ m.x m.ballot
  | _ => True

/-- A handler's result: its state keeps `σ`'s bookkeeping, its outputs are at `σ`'s ballots. -/
def KeepProv (σ : RState C) (p : RState C × List (Out C)) : Prop :=
  LbKeep σ p.1 ∧ ∀ o ∈ p.2, AccProv σ o

namespace LbKeep

variable {σ τ υ : RState C}

theorem refl (σ : RState C) : LbKeep σ σ := fun _x r lb hr hlb => ⟨r, lb, hr, hlb, rfl⟩

theorem trans (h : LbKeep σ τ) (h' : LbKeep τ υ) : LbKeep σ υ := by
  intro x r lb hr hlb
  obtain ⟨r1, lb1, hr1, hlb1, he⟩ := h' x r lb hr hlb
  rw [← he]; exact h x r1 lb1 hr1 hlb1

theorem lbAt (h : LbKeep σ τ) {x : InstId} {b : Int} (ha : model.lbAt τ x b) :
    model.lbAt σ x b := by
  obtain ⟨r, lb, hr, hlb, rfl⟩ := ha; exact h x r lb hr hlb

theorem accProv (h : LbKeep σ τ) {o : Out C} (ha : AccProv τ o) : AccProv σ o := by
  match o, ha with
  | .ev (.accepted ..), ha => exact h.lbAt ha
  | .send _ (.accept _), ha => exact h.lbAt ha
  | .send _ (.prepare _), _ | .send _ (.prepareReply _), _ | .send _ (.preAccept _), _
  | .send _ (.preAcceptReply _), _ | .send _ (.acceptReply _), _ | .send _ (.commit _), _
  | .send _ (.validate _), _ | .send _ (.validateOK _), _ | .send _ (.waiting _), _
  | .repropose _, _ | .ev (.preAccepted ..), _ | .ev (.validated ..), _
  | .ev (.waitingSent ..), _ | .ev (.committed ..), _ | .ev (.fastCommit ..), _
  | .ev (.recAccept ..), _ | .ev (.selfReply ..), _ => trivial

theorem of_inst (h : LbKeep σ τ) (he : τ'.inst = τ.inst) : LbKeep σ τ' := by
  intro x r lb hr hlb; rw [he] at hr; exact h x r lb hr hlb

theorem bumpRecv (h : LbKeep σ τ) (b : Int) : LbKeep σ (τ.bumpRecv b) := h.of_inst (by simp)
theorem bumpCrt (h : LbKeep σ τ) (q : Nat) (n : Int) : LbKeep σ (τ.bumpCrt q n) := h.of_inst (by simp)
theorem updateConflicts (h : LbKeep σ τ) (cmds : List C) (x : InstId) (seq : Int) :
    LbKeep σ (model.updateConflicts τ cmds x seq) := h.of_inst (by simp)
theorem waitingRecoveries (h : LbKeep σ τ) (l : List InstId) :
    LbKeep σ { τ with waitingRecoveries := l } := h.of_inst rfl

/-- Writing a record whose bookkeeping (if any) is at a ballot of `τ`'s. -/
theorem setInst (h : LbKeep σ τ) (x : InstId) (r' : InstRec C)
    (hr : ∀ lb', r'.lb = some lb' → model.lbAt τ x lb'.lastTriedBallot) :
    LbKeep σ (τ.setInst x r') := by
  intro x' r lb hx hlb
  by_cases hx' : x' = x
  · subst hx'; simp only [setInst_inst, upd_same, Option.some.injEq] at hx; subst hx
    exact h.lbAt (hr lb hlb)
  · simp only [setInst_inst, upd_other _ _ _ _ hx'] at hx; exact h x' r lb hx hlb

/-- Writing `x`'s record back with the same bookkeeping ballot. -/
theorem setInst_same (h : LbKeep σ τ) {x : InstId} {r : InstRec C} (hr : τ.inst x = some r)
    (r' : InstRec C) (hl : ∀ lb', r'.lb = some lb' → ∃ lb, r.lb = some lb ∧
      lb'.lastTriedBallot = lb.lastTriedBallot) : LbKeep σ (τ.setInst x r') :=
  h.setInst x r' fun lb' h' => by
    obtain ⟨lb, hlb, he⟩ := hl lb' h'; exact ⟨r, lb, hr, hlb, he.symm⟩

theorem getOrDefault (h : LbKeep σ τ) (x : InstId) : LbKeep σ (model.getOrDefault τ x).1 := by
  unfold model.getOrDefault
  split
  · exact h
  · exact h.setInst _ _ (fun lb' h' => by simp [newInstanceDefault] at h')

theorem modLb (h : LbKeep σ τ) (x : InstId) (f : LbRec C → LbRec C)
    (hf : ∀ r lb, τ.inst x = some r → r.lb = some lb →
      (f lb).lastTriedBallot = lb.lastTriedBallot) : LbKeep σ (model.modLb τ x f) := by
  unfold model.modLb
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      exact h.setInst_same hr _ (fun lb' h' => ⟨lb, hlb, by
        simp only [Option.some.injEq] at h'; subst h'; exact hf r lb hr hlb⟩)
    · exact h
  · exact h

end LbKeep

/-! ## Outputs -/

theorem mem_sendAll {to : List Nat} {m : Msg C} {o : Out C} :
    o ∈ sendAll to m ↔ ∃ q ∈ to, o = .send q m := by
  unfold sendAll; simp [List.mem_map, eq_comm]

/-- A send of anything but an Accept, a reproposal and every event but an acceptance have no
provenance obligation. -/
theorem accProv_of_not {σ : RState C} {o : Out C}
    (h1 : ∀ x b v, o ≠ .ev (.accepted x b v)) (h2 : ∀ q m, o ≠ .send q (.accept m)) :
    AccProv σ o := by
  match o with
  | .ev (.accepted x b v) => exact absurd rfl (h1 x b v)
  | .send q (.accept m) => exact absurd rfl (h2 q m)
  | .send _ (.prepare _) | .send _ (.prepareReply _) | .send _ (.preAccept _)
  | .send _ (.preAcceptReply _) | .send _ (.acceptReply _) | .send _ (.commit _)
  | .send _ (.validate _) | .send _ (.validateOK _) | .send _ (.waiting _)
  | .repropose _ | .ev (.preAccepted ..) | .ev (.validated ..)
  | .ev (.waitingSent ..) | .ev (.committed ..) | .ev (.fastCommit ..)
  | .ev (.recAccept ..) | .ev (.selfReply ..) => trivial

/-- The sends of a broadcast of a message other than Accept. -/
theorem accProv_sendAll {σ : RState C} {to : List Nat} {m : Msg C} (hm : ∀ a, m ≠ .accept a) :
    ∀ o ∈ sendAll to m, AccProv σ o := by
  intro o ho
  obtain ⟨q, _, rfl⟩ := mem_sendAll.mp ho
  exact accProv_of_not (fun _ _ _ h => by cases h) (fun _ a h => by cases h; exact hm a rfl)

theorem accProv_bcastAcceptOf {σ τ : RState C} {alive : Nat → Bool} {x : InstId} {lb : LbRec C}
    (h : lbAt σ x lb.lastTriedBallot) : ∀ o ∈ bcastAcceptOf τ alive x lb, AccProv σ o := by
  intro o ho
  unfold bcastAcceptOf at ho
  obtain ⟨q, _, rfl⟩ := mem_sendAll.mp ho
  exact h

theorem accProv_bcastCommitOf {σ τ : RState C} {alive : Nat → Bool} {x : InstId} {lb : LbRec C} :
    ∀ o ∈ bcastCommitOf τ alive x lb, AccProv σ o := by
  unfold bcastCommitOf; exact accProv_sendAll (fun _ h => by cases h)

/-- Close `X.lastTriedBallot = lb.lastTriedBallot` from `h' : some X = some lb'`-style hypotheses. -/
macro "lb_tac" h:ident : tactic => `(tactic| first
  | (simp only [Option.some.injEq] at $h:ident; subst $h:ident; rfl)
  | (dsimp only at $h:ident; simp only [Option.some.injEq] at $h:ident; subst $h:ident; rfl)
  | (cases $h:ident; rfl))

namespace KeepProv

variable {σ τ : RState C}

theorem of (h : LbKeep σ τ) {p : RState C × List (Out C)} (hk : KeepProv τ p) : KeepProv σ p :=
  ⟨h.trans hk.1, fun o ho => h.accProv (hk.2 o ho)⟩

theorem seq {σ1 σ2 : RState C} {o1 o2 : List (Out C)} (h1 : KeepProv τ (σ1, o1))
    (h2 : KeepProv σ1 (σ2, o2)) : KeepProv τ (σ2, o1 ++ o2) := by
  refine ⟨h1.1.trans h2.1, fun o ho => ?_⟩
  rcases List.mem_append.mp ho with ho | ho
  · exact h1.2 o ho
  · exact h1.1.accProv (h2.2 o ho)

theorem nil (h : LbKeep τ σ) : KeepProv τ (σ, []) := ⟨h, fun _ h => by cases h⟩

theorem pre {σ : RState C} {l os : List (Out C)} (he : ∀ o ∈ l, AccProv τ o)
    (h : KeepProv τ (σ, os)) : KeepProv τ (σ, l ++ os) :=
  ⟨h.1, fun o ho => (List.mem_append.mp ho).elim (he o) (h.2 o)⟩

end KeepProv

/-! ## The building blocks -/

theorem committedHere_keep (τ : RState C) (x : InstId) : KeepProv τ (committedHere τ x) := by
  unfold committedHere
  repeat' split
  all_goals first
    | exact KeepProv.nil (LbKeep.refl _)
    | skip
  rename_i r hr _ _ lb hlb _ ps _
  refine ⟨(LbKeep.refl _).setInst_same hr _ (fun lb' h' => ⟨lb, hlb, by
    lb_tac h'⟩), fun o ho => ?_⟩
  simp only [List.mem_map] at ho
  obtain ⟨p, _, rfl⟩ := ho
  trivial

theorem recoveryAccept_keep (τ : RState C) (alive : Nat → Bool) (x : InstId) (cmds : List C)
    (seq : Int) (deps : List Int) (fv : Bool) :
    KeepProv τ (recoveryAccept τ alive x cmds seq deps fv) := by
  unfold recoveryAccept
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      have hat : lbAt τ x lb.lastTriedBallot := ⟨r, lb, hr, hlb, rfl⟩
      refine ⟨(((LbKeep.refl _).setInst_same hr _ (fun lb' h' => ⟨lb, hlb, by
        lb_tac h'⟩)).bumpCrt _ _).updateConflicts _ _ _,
        fun o ho => ?_⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with (ho | ho) | ho
      · subst ho; exact hat
      · split at ho
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; subst ho; trivial
        · cases ho
      · refine accProv_bcastAcceptOf ?_ o ho; exact hat
    · exact KeepProv.nil (LbKeep.refl _)
  · exact KeepProv.nil (LbKeep.refl _)

theorem recoveryCommit_keep (τ : RState C) (alive : Nat → Bool) (x : InstId) (cmds : List C)
    (seq : Int) (deps : List Int) : KeepProv τ (recoveryCommit τ alive x cmds seq deps) := by
  unfold recoveryCommit
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      dsimp only
      have hk : LbKeep τ _ := (((LbKeep.refl _).setInst_same hr
        { r with lb := some { lb with preparing := false, validating := false, waiting := false,
                                      cmds := some cmds, seq := seq, deps := deps,
                                      status := stCOMMITTED, ballot := lb.lastTriedBallot },
                 cmds := some cmds, seq := seq, deps := deps, bal := lb.lastTriedBallot,
                 vbal := lb.lastTriedBallot, status := stCOMMITTED } (fun lb' h' => ⟨lb, hlb, by
        lb_tac h'⟩)).bumpCrt x.q x.i).updateConflicts
          cmds x seq
      have hc := (committedHere_keep _ x).of hk
      refine ⟨hc.1, fun o ho => ?_⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with (ho | ho) | ho
      · subst ho; trivial
      · exact hc.2 o ho
      · exact accProv_bcastCommitOf o ho
    · exact KeepProv.nil (LbKeep.refl _)
  · exact KeepProv.nil (LbKeep.refl _)

theorem endWait_keep (τ : RState C) (alive : Nat → Bool) (x : InstId) {p : RState C × List (Out C)}
    (he : endWait τ alive x = some p) : KeepProv τ p := by
  unfold endWait at he
  dsimp only at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (injection he with he; subst he
       first | exact recoveryCommit_keep .. | exact recoveryAccept_keep ..)

theorem recoveryLB_keep (τ : RState C) (x : InstId) (b : Int) : LbKeep τ (recoveryLB τ x b).1 := by
  rcases h : recoveryLB τ x b with ⟨τ', _ | lb⟩
  · rcases recoveryLB_none h with rfl | ⟨r, lb, hr, hlb, rfl⟩
    · exact LbKeep.refl _
    · exact (LbKeep.refl _).setInst_same hr _ (fun lb' h' => ⟨lb, hlb, by lb_tac h'⟩)
  · rw [(recoveryLB_some h).1]; exact LbKeep.refl _

theorem recoveryLB_keep_of {τ τ' : RState C} {x : InstId} {b : Int} {o : Option (LbRec C)}
    (h : recoveryLB τ x b = (τ', o)) : LbKeep τ τ' := by
  have := recoveryLB_keep τ x b; rw [h] at this; exact this

theorem modLb_flags_keep {τ σ : RState C} (h : LbKeep τ σ) (x : InstId) (f : LbRec C → LbRec C)
    (hf : ∀ lb, (f lb).lastTriedBallot = lb.lastTriedBallot) : LbKeep τ (modLb σ x f) :=
  h.modLb x f (fun _ lb _ _ => hf lb)

theorem checkWaitingPass_keep (τ : RState C) (alive : Nat → Bool) :
    KeepProv τ ((checkWaitingPass τ alive).1, (checkWaitingPass τ alive).2.1) := by
  unfold checkWaitingPass
  dsimp only
  have key := foldl_inv
    (fun acc : RState C × List (Out C) × List InstId × Bool => KeepProv τ (acc.1, acc.2.1))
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
    τ.waitingRecoveries (τ, [], [], false) (KeepProv.nil (LbKeep.refl _)) ?_
  · exact ⟨(LbKeep.waitingRecoveries key.1 _), key.2⟩
  · intro acc iid _ hacc
    rcases acc with ⟨σ1, outs, still, pr⟩
    dsimp only at hacc ⊢
    split
    · exact hacc
    · split
      · exact hacc
      · rcases hr : recoveryLB σ1 iid _ with ⟨σ2, _ | lb⟩
        · dsimp only
          exact ⟨hacc.1.trans (recoveryLB_keep_of hr), hacc.2⟩
        · dsimp only
          have he2 := (recoveryLB_some hr).1
          subst he2
          rcases he : endWait σ2 alive iid with _ | ⟨σ3, o⟩
          · exact hacc
          · dsimp only
            have hk := KeepProv.seq hacc (endWait_keep σ2 alive iid he)
            exact ⟨modLb_flags_keep hk.1 _ _ (fun _ => rfl), hk.2⟩

theorem checkWaitingN_keep (alive : Nat → Bool) (k : Nat) (τ : RState C) :
    KeepProv τ (checkWaitingN alive k τ) := by
  induction k generalizing τ with
  | zero => exact KeepProv.nil (LbKeep.refl _)
  | succ k ih =>
    unfold checkWaitingN
    dsimp only
    split
    · exact KeepProv.seq (checkWaitingPass_keep τ alive) (ih _)
    · have := checkWaitingPass_keep τ alive
      simpa using this

theorem checkWaiting_keep (τ : RState C) (alive : Nat → Bool) : KeepProv τ (checkWaiting τ alive) :=
  checkWaitingN_keep alive _ τ

/-! ## The handlers (all but `hRecover` and `hPropose`, which create bookkeeping) -/

theorem LbKeep.setInst_lb {σ τ : RState C} (h : LbKeep σ τ) {x : InstId} {r : InstRec C}
    (hr : τ.inst x = some r) (r' : InstRec C) (he : r'.lb = r.lb) : LbKeep σ (τ.setInst x r') :=
  h.setInst_same hr r' (fun lb' h' => ⟨lb', he ▸ h', rfl⟩)

theorem getOrDefault_keep (τ : RState C) (x : InstId) :
    LbKeep τ (getOrDefault τ x).1 ∧ (getOrDefault τ x).1.inst x = some (getOrDefault τ x).2 :=
  ⟨(LbKeep.refl _).getOrDefault x, Mono.getOrDefault_snd_eq τ x⟩

/-- Outputs with no acceptance and no Accept. -/
macro "outs_triv" : tactic => `(tactic| (
  (try simp only [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_nil, and_true])
  all_goals (try simp [AccProv])))

theorem hPrepare_keep (τ : RState C) (m : Prepare) : KeepProv τ (hPrepare τ m) := by
  unfold hPrepare
  dsimp only
  have ⟨h1, h2⟩ := getOrDefault_keep (τ.bumpRecv m.ballot) m.x
  have h0 := ((LbKeep.refl τ).bumpRecv m.ballot).trans h1
  split
  · exact KeepProv.nil h0
  · refine ⟨h0.setInst_lb h2 _ (by rfl), ?_⟩
    outs_triv

theorem validateHere_keep (τ : RState C) (x : InstId) (b : Int) (cmds : List C) (seq : Int)
    (deps : List Int) : LbKeep τ (validateHere τ x b cmds seq deps).1 ∧
      ∀ o ∈ (validateHere τ x b cmds seq deps).2.2, AccProv τ o := by
  unfold validateHere
  dsimp only
  have ⟨h1, h2⟩ := getOrDefault_keep τ x
  refine ⟨((h1.setInst_lb h2 _ (by rfl)).bumpCrt _ _).updateConflicts _ _ _, ?_⟩
  outs_triv

theorem hValidate_keep (τ : RState C) (m : Accept C) : KeepProv τ (hValidate τ m) := by
  unfold hValidate
  dsimp only
  have ⟨h1, h2⟩ := getOrDefault_keep (τ.bumpRecv m.ballot) m.x
  have h0 := ((LbKeep.refl τ).bumpRecv m.ballot).trans h1
  split
  · exact KeepProv.nil h0
  · have hv := validateHere_keep (getOrDefault (τ.bumpRecv m.ballot) m.x).1 m.x m.ballot m.command
      m.seq m.deps
    refine ⟨h0.trans hv.1, fun o ho => ?_⟩
    rcases List.mem_append.mp ho with ho | ho
    · exact h0.accProv (hv.2 o ho)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; subst ho; trivial

theorem waitingK_keep {σ τ : RState C} (h : LbKeep σ τ) (x : InstId) (k : Int) :
    LbKeep σ (match τ.inst x with
      | some r => if k > r.waitingK then τ.setInst x { r with waitingK := k } else τ
      | none => τ) := by
  split
  · rename_i r hr
    split
    · exact h.setInst_lb hr _ (by rfl)
    · exact h
  · exact h

theorem hWaiting_keep (τ : RState C) (alive : Nat → Bool) (m : Waiting) :
    KeepProv τ (hWaiting τ alive m) := by
  unfold hWaiting
  dsimp only
  split
  · exact KeepProv.nil (LbKeep.refl _)
  · have ⟨h1, h2⟩ := getOrDefault_keep τ m.x
    have h3 : LbKeep τ (if m.k > (getOrDefault τ m.x).2.waitingK then
        (getOrDefault τ m.x).1.setInst m.x { (getOrDefault τ m.x).2 with waitingK := m.k }
        else (getOrDefault τ m.x).1) := by
      split
      · exact h1.setInst_lb h2 _ (by rfl)
      · exact h1
    exact (checkWaiting_keep _ alive).of h3

theorem hCommit_keep (τ : RState C) (alive : Nat → Bool) (m : Accept C) :
    KeepProv τ (hCommit τ alive m) := by
  unfold hCommit
  dsimp only
  have ⟨h1, h2⟩ := getOrDefault_keep ((τ.bumpCrt m.x.q m.x.i).bumpRecv m.ballot) m.x
  have h0 := (((LbKeep.refl τ).bumpCrt _ _).bumpRecv m.ballot).trans h1
  split
  · exact KeepProv.nil h0
  · split
    · exact KeepProv.nil h0
    · rw [List.append_assoc]
      exact KeepProv.pre (by outs_triv) (KeepProv.seq ((committedHere_keep _ m.x).of
        ((h0.setInst_lb h2 _ (by rfl)).updateConflicts _ _ _)) (checkWaiting_keep _ alive))

/-- Split an output obligation over `++` and `::` into its pieces. -/
macro "outs_split" : tactic => `(tactic| (
  simp only [List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, and_true]
  repeat' apply And.intro
  all_goals (try (intro _ h; simp only [List.not_mem_nil] at h))))

theorem hAcceptReply_keep (τ : RState C) (alive : Nat → Bool) (m : AcceptReply) :
    KeepProv τ (hAcceptReply τ alive m) := by
  unfold hAcceptReply
  split
  · exact KeepProv.nil (LbKeep.refl _)
  · rename_i r hr
    split
    · exact KeepProv.nil (LbKeep.refl _)
    · rename_i lb hlb
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have h0 := (LbKeep.refl τ).bumpRecv m.ballot
      dsimp only
      split
      · exact KeepProv.nil h0
      split
      · exact KeepProv.nil h0
      split
      · exact KeepProv.nil h0
      split
      · have hS : LbKeep τ ((τ.bumpRecv m.ballot).setInst m.x
            { r with lb := some { lb with acceptOKs := lb.acceptOKs + 1, status := stCOMMITTED },
                     status := stCOMMITTED }) :=
          h0.setInst_same hr' _ (fun lb' h' => ⟨lb, hlb, by lb_tac h'⟩)
        have hc := (committedHere_keep _ m.x).of hS
        have hw := (checkWaiting_keep _ alive).of hc.1
        refine ⟨hw.1, ?_⟩
        outs_split
        · trivial
        · exact hc.2
        · exact accProv_bcastCommitOf
        · exact hw.2
      · exact ⟨h0.setInst_same hr' _ (fun lb' h' => ⟨lb, hlb, by lb_tac h'⟩), by outs_split⟩

theorem hPreAcceptReply_keep (τ : RState C) (alive : Nat → Bool) (m : PreAcceptReply) :
    KeepProv τ (hPreAcceptReply τ alive m) := by
  unfold hPreAcceptReply
  split
  · exact KeepProv.nil (LbKeep.refl _)
  · rename_i r hr
    split
    · exact KeepProv.nil (LbKeep.refl _)
    · rename_i lb hlb
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have h0 := (LbKeep.refl τ).bumpRecv m.ballot
      have hat : lbAt τ m.x lb.lastTriedBallot := ⟨r, lb, hr, hlb, rfl⟩
      dsimp only
      split
      · exact KeepProv.nil h0
      split
      · exact KeepProv.nil h0
      split
      · exact KeepProv.nil h0
      split
      · exact KeepProv.nil h0
      split
      · exact KeepProv.nil h0
      split
      · refine ⟨?_, ?_⟩
        · exact ((checkWaiting_keep _ alive).of ((committedHere_keep _ m.x).of
            (h0.setInst_same hr' _ (fun lb' h' => ⟨lb, hlb, by lb_tac h'⟩))).1).1
        · outs_split
          · trivial
          · trivial
          · exact ((committedHere_keep _ m.x).of
              (h0.setInst_same hr' _ (fun lb' h' => ⟨lb, hlb, by lb_tac h'⟩))).2
          · exact fun o ho => ((committedHere_keep _ m.x).of
              (h0.setInst_same hr' _ (fun lb' h' => ⟨lb, hlb, by lb_tac h'⟩))).1.accProv
              ((checkWaiting_keep _ alive).2 o ho)
          · exact accProv_bcastCommitOf
      split
      · refine ⟨h0.setInst_same hr' _ (fun lb' h' => ⟨lb, hlb, by lb_tac h'⟩), ?_⟩
        outs_split
        · exact hat
        · exact accProv_bcastAcceptOf hat
      · exact ⟨h0.setInst_same hr' _ (fun lb' h' => ⟨lb, hlb, by lb_tac h'⟩), by outs_split⟩

theorem accProv_waitings {σ : RState C} (l : List Nat) (x : InstId) (k : Int) :
    ∀ o ∈ l.map (fun q => Out.send q (.waiting ⟨x, k⟩)), AccProv σ o := by
  intro o ho; simp only [List.mem_map] at ho; obtain ⟨q, _, rfl⟩ := ho; trivial

/-- `hValidateOK`'s bookkeeping writes keep the ballot of the live recovery. -/
theorem hValidateOK_keep (τ : RState C) (alive : Nat → Bool) (m : ValidateOK) :
    KeepProv τ (hValidateOK τ alive m) := by
  unfold hValidateOK
  dsimp only
  have h0 := (LbKeep.refl τ).bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact KeepProv.nil (h0.trans (recoveryLB_keep_of hr))
  · obtain ⟨he, r, hrr, hlb, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hm := h0.modLb m.x (fun _ => { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv }) (fun r' lb' h1 h2 => by
      rw [hrr] at h1; cases h1; rw [hlb] at h2; cases h2; rfl)
    split
    · exact KeepProv.nil h0
    split
    · exact KeepProv.nil h0
    split
    · exact KeepProv.nil hm
    have hm2 := modLb_flags_keep hm m.x (fun lb => { lb with validating := false }) (fun _ => rfl)
    split
    · exact (recoveryAccept_keep _ _ _ _ _ _ _).of hm2
    split
    · exact (recoveryAccept_keep _ _ _ _ _ _ _).of hm2
    have hm3 := modLb_flags_keep hm2 m.x (fun lb => { lb with waiting := true }) (fun _ => rfl)
    rw [List.append_assoc]
    refine KeepProv.pre ?_ (KeepProv.pre (accProv_waitings _ _ _)
      ((checkWaiting_keep _ alive).of ((waitingK_keep hm3 m.x _).waitingRecoveries _)))
    outs_split
    trivial

theorem recoverFromQuorum_keep (τ : RState C) (alive : Nat → Bool) (x : InstId) :
    KeepProv τ (recoverFromQuorum τ alive x) := by
  unfold recoverFromQuorum
  split
  · exact KeepProv.nil (LbKeep.refl _)
  · rename_i lb hlb
    dsimp only
    split
    · exact recoveryCommit_keep ..
    split
    · exact recoveryAccept_keep ..
    split
    · exact recoveryAccept_keep ..
    split
    · exact recoveryAccept_keep ..
    split
    · exact recoveryAccept_keep ..
    rw [List.append_assoc]
    refine KeepProv.pre (fun o ho => ?_) (KeepProv.pre ?_ ?_)
    · exact ((LbKeep.refl τ).modLb x _ (fun r' lb' h1 h2 => by
        simp only [h1, Option.bind_some, h2] at hlb; cases hlb; rfl)).accProv
        ((validateHere_keep _ _ _ _ _ _).2 o ho)
    · intro o ho; simp only [List.mem_map] at ho; obtain ⟨q, _, rfl⟩ := ho; trivial
    · exact (hValidateOK_keep _ alive _).of (((LbKeep.refl τ).modLb x _ (fun r' lb' h1 h2 => by
        simp only [h1, Option.bind_some, h2] at hlb; cases hlb; rfl)).trans
        (validateHere_keep _ _ _ _ _ _).1)

theorem hPrepareReply_keep (τ : RState C) (alive : Nat → Bool) (m : PrepareReply C) :
    KeepProv τ (hPrepareReply τ alive m) := by
  unfold hPrepareReply
  dsimp only
  have h0 := (LbKeep.refl τ).bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact KeepProv.nil (h0.trans (recoveryLB_keep_of hr))
  · obtain ⟨he, r, hrr, hlb, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hm := h0.modLb m.x (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] })
      (fun r' lb' h1 h2 => by rw [hrr] at h1; cases h1; rw [hlb] at h2; cases h2; rfl)
    split
    · exact KeepProv.nil h0
    split
    · exact KeepProv.nil h0
    split
    · exact (checkWaiting_keep _ alive).of hm
    split
    · exact KeepProv.nil hm
    have hm2 := modLb_flags_keep hm m.x
      (fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length }) (fun _ => rfl)
    exact KeepProv.seq ((recoverFromQuorum_keep _ alive m.x).of hm2) (checkWaiting_keep _ alive)

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

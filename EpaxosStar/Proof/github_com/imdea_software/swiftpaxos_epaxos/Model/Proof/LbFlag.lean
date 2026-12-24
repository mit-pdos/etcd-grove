/-
A-lb, the recovery item's "no Accept/Commit at β while flagged" (notes/epaxos-optimized-quorum-plan.md
§11.2, "The leader's bookkeeping"): a replica holding a bookkeeping of `x` with a recovery flag set
(`preparing`, `validating` or `waiting`) at ballot `β = lb.lastTriedBallot` has sent no Accept and no
Commit for `x` at `β`. (`Prep.lean`'s `msg` is the `preparing` case.)

The argument is One's `Held` (an own acceptance at `(x, b)` leaves the bookkeeping at
`lastTriedBallot ≥ b`, at status ≥ ACCEPTED if `= b`), extended from Accepts to Commits: every
Commit `(x, b)` a replica sends is `Held` there (`CmInv`), and with One's `Fl` (a flagged bookkeeping
is at status NONE) neither can be at the flagged bookkeeping's ballot.

`CmInv` reuses One's per-block state lemmas: a list `E` of `(x, b)` pairs is `Held` (`HSt E σ`) iff the
same pairs, with one constant value, satisfy One's `OSt` (`ost_of`/`hst_of`: `Uniq` is trivial for a
constant value), so One's `OSt` lemmas carry `HSt` through every block (`HSt.lift`). Per block,
`CKBu U σ p`: every `HSt E σ` extends, under `U`, by the block's Commits (`cms`) in its final state.
Only the blocks sending a Commit are re-traversed (`recoveryCommit`, the fast path, `hAcceptReply`, and
what calls `checkWaiting` or `recoverFromQuorum`); the others are One's `OKB` with Commit-free outputs.
-/
module

public import Proof.AbstractBullets
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.LbAcc

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -9.3% of this module's CPU (2026-12-24; notes/STATUS.md, "Build performance (2026-12-24)").
set_option abstractBullets 20

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

namespace LbFl

open _root_.Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.One

/-! ## Held pairs -/

/-- The constant value. -/
def d0 : Val C := ⟨[], 0, []⟩

/-- Pairs with the constant value. -/
def dl (E : List (InstId × Int)) : List (InstId × Int × Val C) := E.map (fun e => (e.1, e.2, d0))

/-- Every pair of `E` is `Held` in `σ` (and `σ`'s flagged bookkeepings are at NONE). -/
def HSt (E : List (InstId × Int)) (σ : RState C) : Prop := Fl σ ∧ ∀ e ∈ E, Held σ e.1 e.2

theorem ost_of {E : List (InstId × Int)} {σ : RState C} (h : HSt E σ) : OSt (dl E) σ := by
  refine ⟨h.1, fun x b v v' h1 h2 => ?_, fun x b v he => ?_⟩
  · simp only [dl, List.mem_map, Prod.mk.injEq] at h1 h2
    obtain ⟨_, _, -, -, rfl⟩ := h1
    obtain ⟨_, _, -, -, rfl⟩ := h2
    rfl
  · simp only [dl, List.mem_map, Prod.mk.injEq] at he
    obtain ⟨e, he, rfl, rfl, -⟩ := he
    exact h.2 e he

theorem hst_of {E : List (InstId × Int)} {σ : RState C} (h : OSt (dl E) σ) : HSt E σ :=
  ⟨h.1, fun e he => h.2.2 e.1 e.2 d0 (List.mem_map.mpr ⟨e, he, rfl⟩)⟩

namespace HSt

variable {E : List (InstId × Int)} {σ : RState C}

theorem lift {σ' : RState C} (f : ∀ E' : List (InstId × Int × Val C), OSt E' σ → OSt E' σ')
    (h : HSt E σ) : HSt E σ' := hst_of (f _ (ost_of h))

theorem sub (h : HSt E σ) {E' : List (InstId × Int)} (hs : ∀ e ∈ E', e ∈ E) : HSt E' σ :=
  ⟨h.1, fun e he => h.2 e (hs e he)⟩

theorem add (h : HSt E σ) {x : InstId} {b : Int} (hH : Held σ x b) : HSt (E ++ [(x, b)]) σ := by
  refine ⟨h.1, fun e he => ?_⟩
  rcases List.mem_append.mp he with he | he
  · exact h.2 e he
  · rw [List.mem_singleton] at he; subst he; exact hH

theorem of_inst (h : HSt E σ) {σ' : RState C} (hi : σ'.inst = σ.inst) : HSt E σ' :=
  h.lift (fun _ h' => h'.of_inst hi)

theorem bumpRecv (h : HSt E σ) (b : Int) : HSt E (σ.bumpRecv b) := h.of_inst (by simp)
theorem bumpCrt (h : HSt E σ) (q : Nat) (n : Int) : HSt E (σ.bumpCrt q n) := h.of_inst (by simp)
theorem updateConflicts (h : HSt E σ) (cmds : List C) (x : InstId) (seq : Int) :
    HSt E (model.updateConflicts σ cmds x seq) := h.of_inst rfl
theorem waitingRecoveries (h : HSt E σ) (l : List InstId) :
    HSt E { σ with waitingRecoveries := l } := h.of_inst rfl

theorem setInst_lb (h : HSt E σ) {x : InstId} {r0 : InstRec C} {lb0 : LbRec C}
    (hx : σ.inst x = some r0) (hl0 : r0.lb = some lb0) (r : InstRec C) (lb : LbRec C)
    (hl : r.lb = some lb) (h1 : lb.lastTriedBallot = lb0.lastTriedBallot)
    (h2 : stACCEPTED ≤ lb0.status → stACCEPTED ≤ lb.status)
    (h3 : lbFlag lb → lb.status = stNONE) : HSt E (σ.setInst x r) :=
  h.lift (fun _ h' => h'.setInst_lb hx hl0 r lb hl h1 h2 h3)

theorem setInst_keep (h : HSt E σ) {x : InstId} {r0 : InstRec C} (hx : σ.inst x = some r0)
    (r : InstRec C) (hl : r.lb = r0.lb) : HSt E (σ.setInst x r) :=
  h.lift (fun _ h' => h'.setInst_keep hx r hl)

theorem getOrDefault (h : HSt E σ) (x : InstId) : HSt E (model.getOrDefault σ x).1 :=
  h.lift (fun _ h' => h'.getOrDefault x)

theorem modLb (h : HSt E σ) (x : InstId) (f : LbRec C → LbRec C) (hf : OFix σ x f) :
    HSt E (model.modLb σ x f) :=
  h.lift (fun _ h' => h'.modLb x f hf)

end HSt

/-- A record written with a bookkeeping at status ≥ ACCEPTED holds every ballot up to its own. -/
theorem held_set {σ : RState C} {x : InstId} {r : InstRec C} {lb : LbRec C} {b : Int}
    (hl : r.lb = some lb) (hs : stACCEPTED ≤ lb.status) (hb : b ≤ lb.lastTriedBallot) :
    Held (σ.setInst x r) x b :=
  ⟨r, lb, by simp, hl, hb, fun _ => hs⟩

/-! ## Commits sent -/

/-- The Commit an output sends. -/
def cmOf : Out C → Option (InstId × Int)
  | .send _ (.commit a) => some (a.x, a.ballot)
  | _ => none

def cms (os : List (Out C)) : List (InstId × Int) := os.filterMap cmOf

theorem cms_append (o1 o2 : List (Out C)) : cms (o1 ++ o2) = cms o1 ++ cms o2 := by
  simp [cms, List.filterMap_append]

theorem cms_nil {os : List (Out C)} (h : ∀ o ∈ os, cmOf o = none) : cms os = [] :=
  List.filterMap_eq_nil_iff.mpr h

theorem mem_cms {os : List (Out C)} {e : InstId × Int} : e ∈ cms os ↔ ∃ o ∈ os, cmOf o = some e :=
  List.mem_filterMap

theorem cm_sendAll {to : List Nat} {m : Msg C} (hm : ∀ a, m ≠ .commit a) :
    ∀ o ∈ sendAll to m, cmOf o = none := by
  intro o ho
  obtain ⟨q, _, rfl⟩ := mem_sendAll.mp ho
  cases m <;> first | rfl | exact absurd rfl (hm _)

theorem cm_bcastCommitOf (σ : RState C) (alive : Nat → Bool) (x : InstId) (lb : LbRec C) :
    ∀ o ∈ bcastCommitOf σ alive x lb, cmOf o = some (x, lb.ballot) := by
  intro o ho
  unfold bcastCommitOf at ho
  obtain ⟨q, _, rfl⟩ := mem_sendAll.mp ho
  rfl

theorem cm_bcastAcceptOf (σ : RState C) (alive : Nat → Bool) (x : InstId) (lb : LbRec C) :
    ∀ o ∈ bcastAcceptOf σ alive x lb, cmOf o = none := by
  unfold bcastAcceptOf; exact cm_sendAll (fun _ h => by cases h)

/-- `intro`, then show an output list Commit-free (split over `++` and `::`). -/
macro "cm_tac" : tactic => `(tactic| (
  simp only [List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, and_true]
  repeat' apply And.intro
  all_goals first
    | rfl
    | exact cm_sendAll (fun _ h => by cases h)
    | exact cm_bcastAcceptOf _ _ _ _
    | (intro _ h; cases h)
    | skip))

/-! ## Blocks -/

/-- From `σ` to `p` under `U`: every `HSt E σ` extends by the block's Commits. -/
def CKBu (U : Prop) (σ : RState C) (p : RState C × List (Out C)) : Prop :=
  ∀ E, HSt E σ → U → HSt (E ++ cms p.2) p.1

abbrev CKB (σ : RState C) (p : RState C × List (Out C)) : Prop := CKBu True σ p

namespace CKBu

variable {U U' : Prop} {τ σ σ' σ1 σ2 : RState C} {os o1 o2 l : List (Out C)}

theorem ofOKBu {p : RState C × List (Out C)} (h : OKBu U σ p) (hn : ∀ o ∈ p.2, cmOf o = none) :
    CKBu U σ p := by
  intro E hE hu
  rw [cms_nil hn, List.append_nil]
  exact hst_of ((h.1 _ (ost_of hE) hu).sub (fun e he => List.mem_append_left _ he))

theorem nil (hs : ∀ E, HSt E σ → U → HSt E σ') : CKBu U σ (σ', []) := by
  intro E h hu; simp only [cms, List.filterMap_nil, List.append_nil]; exact hs E h hu

theorem of (hs : ∀ E, HSt E τ → U → HSt E σ ∧ U') {p : RState C × List (Out C)}
    (h : CKBu U' σ p) : CKBu U τ p :=
  fun E he hu => h E (hs E he hu).1 (hs E he hu).2

theorem ofT (hs : ∀ E, HSt E τ → U → HSt E σ) {p : RState C × List (Out C)} (h : CKB σ p) :
    CKBu U τ p :=
  of (fun E he hu => ⟨hs E he hu, trivial⟩) h

theorem mono (hU : U → U') {p : RState C × List (Out C)} (h : CKBu U' σ p) : CKBu U σ p :=
  fun E he hu => h E he (hU hu)

theorem seq (h1 : CKBu U τ (σ1, o1)) (h2 : CKB σ1 (σ2, o2)) : CKBu U τ (σ2, o1 ++ o2) := by
  intro E h hu
  show HSt (E ++ cms (o1 ++ o2)) σ2
  rw [cms_append, ← List.append_assoc]; exact h2 _ (h1 E h hu) trivial

/-- The same outputs, rearranged, with Commit-free ones added. -/
theorem chain {p : RState C × List (Out C)} (h : CKBu U τ p)
    (hos : ∀ o ∈ os, cmOf o = none ∨ o ∈ p.2) : CKBu U τ (p.1, os) := by
  intro E he hu
  refine (h E he hu).sub (fun e hm => ?_)
  rcases List.mem_append.mp hm with hm | hm
  · exact List.mem_append_left _ hm
  · obtain ⟨o, ho, hc⟩ := mem_cms.mp hm
    rcases hos o ho with hn | hp
    · rw [hn] at hc; cases hc
    · exact List.mem_append_right _ (mem_cms.mpr ⟨o, hp, hc⟩)

end CKBu

theorem committedHere_cm (σ : RState C) (x : InstId) :
    ∀ o ∈ (committedHere σ x).2, cmOf o = none := by
  unfold committedHere
  repeat' split
  all_goals intro o ho
  all_goals first
    | (cases ho; done)
    | skip
  simp only [List.mem_map] at ho
  obtain ⟨p, _, rfl⟩ := ho
  rfl

theorem recoveryAccept_cm (σ : RState C) (alive : Nat → Bool) (x : InstId) (cmds : List C)
    (seq : Int) (deps : List Int) (fv : Bool) :
    ∀ o ∈ (recoveryAccept σ alive x cmds seq deps fv).2, cmOf o = none := by
  unfold recoveryAccept
  split
  · split
    · dsimp only
      intro o ho
      rcases List.mem_append.mp ho with ho | ho
      · rcases List.mem_append.mp ho with ho | ho
        · rw [List.mem_singleton] at ho; subst ho; rfl
        · split at ho
          · rw [List.mem_singleton] at ho; subst ho; rfl
          · cases ho
      · exact cm_bcastAcceptOf _ _ _ _ o ho
    · intro o ho; cases ho
  · intro o ho; cases ho

theorem recoveryAccept_ckbu (σ : RState C) (alive : Nat → Bool) (x : InstId) (cmds : List C)
    (seq : Int) (deps : List Int) (fv : Bool) :
    CKBu (Undec σ x) σ (recoveryAccept σ alive x cmds seq deps fv) :=
  CKBu.ofOKBu (recoveryAccept_okbu σ alive x cmds seq deps fv) (recoveryAccept_cm σ alive x cmds seq deps fv)

/-- `recoveryCommit`'s tail from its write `σ1`, where `(x, lb.ballot)` is held. -/
theorem rc_tail_ckb {σ1 : RState C} {E : List (InstId × Int)} {x : InstId} (alive : Nat → Bool)
    (e : Ev C) (lb : LbRec C) (h1 : HSt (E ++ [(x, lb.ballot)]) σ1) :
    HSt (E ++ cms ([.ev e] ++ (committedHere σ1 x).2 ++ bcastCommitOf (committedHere σ1 x).1 alive x lb))
      (committedHere σ1 x).1 := by
  refine (h1.lift (fun _ h => committedHere_st h x)).sub (fun e' he => ?_)
  rcases List.mem_append.mp he with he | he
  · exact List.mem_append_left _ he
  · obtain ⟨o, ho, hc⟩ := mem_cms.mp he
    rcases List.mem_append.mp ho with ho | ho
    · rcases List.mem_append.mp ho with ho | ho
      · rw [List.mem_singleton] at ho; subst ho; cases hc
      · rw [committedHere_cm _ _ o ho] at hc; cases hc
    · rw [cm_bcastCommitOf _ _ _ _ o ho] at hc; cases hc
      exact List.mem_append_right _ (List.mem_singleton_self _)

theorem recoveryCommit_ckb (σ : RState C) (alive : Nat → Bool) (x : InstId) (cmds : List C)
    (seq : Int) (deps : List Int) : CKB σ (recoveryCommit σ alive x cmds seq deps) := by
  unfold recoveryCommit
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      dsimp only
      intro E h _
      refine rc_tail_ckb alive _ _ ?hrc
      case hrc =>
        refine ((HSt.add (h.setInst_lb hr hlb _ _ (by rfl) (by rfl)
          (fun _ => by exact acc_le_comm) (by one_flag_tac)) (held_set (by rfl)
          (by exact acc_le_comm) (by exact Int.le_refl _))).bumpCrt _ _).updateConflicts _ _ _
    · exact CKBu.nil (fun _ h _ => h)
  · exact CKBu.nil (fun _ h _ => h)

theorem endWait_ckbu (σ : RState C) (alive : Nat → Bool) (x : InstId)
    {p : RState C × List (Out C)} (he : endWait σ alive x = some p) : CKBu (Undec σ x) σ p := by
  unfold endWait at he
  dsimp only at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (injection he with he; subst he
       first
         | exact CKBu.ofT (fun _ h _ => h) (recoveryCommit_ckb σ alive x _ _ _)
         | exact recoveryAccept_ckbu σ alive x _ _ _ _)

theorem checkWaitingPass_ckb (τ : RState C) (alive : Nat → Bool) :
    CKB τ ((checkWaitingPass τ alive).1, (checkWaitingPass τ alive).2.1) := by
  unfold checkWaitingPass
  dsimp only
  have key := foldl_inv
    (fun acc : RState C × List (Out C) × List InstId × Bool => CKB τ (acc.1, acc.2.1))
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
    τ.waitingRecoveries (τ, [], [], false) (CKBu.nil (fun _ h _ => h)) ?_
  · exact fun E h u => (key E h u).waitingRecoveries _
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
          exact fun E h u => (hacc E h u).lift (fun _ h' => recoveryLB_st_of h' hr)
        · dsimp only
          have he2 := (recoveryLB_some hr).1
          subst he2
          rcases he : endWait σ2 alive iid with _ | ⟨σ3, o⟩
          · exact hacc
          · dsimp only
            have hk := endWait_ckbu σ2 alive iid he
            intro E h u
            have h1 : HSt (E ++ cms outs) σ2 := hacc E h u
            obtain ⟨r0, hr0, hl0⟩ := bind_lb_some hlbb
            have hu : Undec σ2 iid := fun r' lb' e1 e2 => by
              rw [hr0] at e1; cases e1; rw [hl0] at e2; cases e2
              rw [h1.1 _ _ _ hr0 hl0 (Or.inr (Or.inr hw'))]; decide
            have h2 : HSt (E ++ cms outs ++ cms o) σ3 := hk _ h1 hu
            show HSt (E ++ cms (outs ++ o)) _
            rw [cms_append, ← List.append_assoc]
            exact h2.modLb iid _ (OFix.keep h2.1 (fun lb => ⟨rfl, rfl, by one_flag_tac⟩))

theorem checkWaitingN_ckb (alive : Nat → Bool) (k : Nat) (τ : RState C) :
    CKB τ (checkWaitingN alive k τ) := by
  induction k generalizing τ with
  | zero => exact CKBu.nil (fun _ h _ => h)
  | succ k ih =>
    unfold checkWaitingN
    dsimp only
    split
    · exact CKBu.seq (checkWaitingPass_ckb τ alive) (ih _)
    · have := checkWaitingPass_ckb τ alive
      first | exact this | simpa using this

theorem checkWaiting_ckb (τ : RState C) (alive : Nat → Bool) : CKB τ (checkWaiting τ alive) :=
  checkWaitingN_ckb alive _ τ

/-- A write `σ1` holding the new pairs `F`, `committedHere`, then `checkWaiting`; the outputs' Commits
are `F`'s or `checkWaiting`'s. -/
theorem commit_chain_ckb {U : Prop} {τ σ1 : RState C} (F : List (InstId × Int))
    (hS : ∀ E, HSt E τ → U → HSt (E ++ F) σ1) (x : InstId) (alive : Nat → Bool)
    {os : List (Out C)}
    (hos : ∀ o ∈ os, cmOf o = none ∨ (∃ e ∈ F, cmOf o = some e) ∨
      o ∈ (checkWaiting (committedHere σ1 x).1 alive).2) :
    CKBu U τ ((checkWaiting (committedHere σ1 x).1 alive).1, os) := by
  intro E h hu
  have h3 := checkWaiting_ckb (committedHere σ1 x).1 alive (E ++ F)
    ((hS E h hu).lift (fun _ h' => committedHere_st h' x)) trivial
  refine h3.sub (fun e he => ?_)
  rcases List.mem_append.mp he with he | he
  · exact List.mem_append_left _ (List.mem_append_left _ he)
  · obtain ⟨o, ho, hc⟩ := mem_cms.mp he
    rcases hos o ho with hn | ⟨e', he', hc'⟩ | hp
    · rw [hn] at hc; cases hc
    · rw [hc'] at hc; cases hc; exact List.mem_append_left _ (List.mem_append_right _ he')
    · exact List.mem_append_right _ (mem_cms.mpr ⟨o, hp, hc⟩)

theorem validateHere_cm (σ : RState C) (x : InstId) (b : Int) (cmds : List C) (seq : Int)
    (deps : List Int) : ∀ o ∈ (validateHere σ x b cmds seq deps).2.2, cmOf o = none := by
  unfold validateHere
  dsimp only
  intro o ho
  rw [List.mem_singleton] at ho; subst ho; rfl

/-! ## The handlers -/

theorem hCommit_ckb (τ : RState C) (alive : Nat → Bool) (m : Accept C) :
    CKB τ (hCommit τ alive m) := by
  unfold hCommit
  dsimp only
  have h2 := Mono.getOrDefault_snd_eq ((τ.bumpCrt m.x.q m.x.i).bumpRecv m.ballot) m.x
  have h0 : ∀ E, HSt E τ → True →
      HSt E (getOrDefault ((τ.bumpCrt m.x.q m.x.i).bumpRecv m.ballot) m.x).1 :=
    fun E h _ => ((h.bumpCrt _ _).bumpRecv _).getOrDefault _
  split
  · exact CKBu.nil h0
  · split
    · exact CKBu.nil h0
    · refine commit_chain_ckb [] (fun E h u => by
        rw [List.append_nil]
        exact ((h0 E h u).setInst_keep h2 _ (by rfl)).updateConflicts _ _ _) m.x alive
        (fun o ho => ?_)
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with (ho | ho) | ho
      · subst ho; exact Or.inl rfl
      · exact Or.inl (committedHere_cm _ _ o ho)
      · exact Or.inr (Or.inr ho)

theorem hWaiting_ckb (τ : RState C) (alive : Nat → Bool) (m : Waiting) :
    CKB τ (hWaiting τ alive m) := by
  unfold hWaiting
  dsimp only
  split
  · exact CKBu.nil (fun _ h _ => h)
  · have h2 := Mono.getOrDefault_snd_eq τ m.x
    have h3 : ∀ E, HSt E τ → True → HSt E (if m.k > (getOrDefault τ m.x).2.waitingK then
        (getOrDefault τ m.x).1.setInst m.x { (getOrDefault τ m.x).2 with waitingK := m.k }
        else (getOrDefault τ m.x).1) := by
      intro E h _
      split
      · exact (h.getOrDefault m.x).setInst_keep h2 _ rfl
      · exact h.getOrDefault m.x
    exact CKBu.ofT h3 (checkWaiting_ckb _ alive)

theorem hAcceptReply_ckb (τ : RState C) (hB : BalSt τ) (alive : Nat → Bool) (m : AcceptReply) :
    CKB τ (hAcceptReply τ alive m) := by
  unfold hAcceptReply
  split
  · exact CKBu.nil (fun _ h _ => h)
  · rename_i r hr
    split
    · exact CKBu.nil (fun _ h _ => h)
    · rename_i lb hlb
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have hbal : lb.ballot ≤ lb.lastTriedBallot := ((hB m.x r hr).2.1 lb hlb).1
      have h0 : ∀ E, HSt E τ → True → HSt E (τ.bumpRecv m.ballot) := fun E h _ => h.bumpRecv _
      dsimp only
      split
      · exact CKBu.nil h0
      rename_i hc1
      split
      · exact CKBu.nil h0
      split
      · exact CKBu.nil h0
      split
      · simp only [not_or, ne_eq, Decidable.not_not] at hc1
        refine commit_chain_ckb [(m.x, lb.ballot)] (fun E h _ => HSt.add ((h.bumpRecv _).setInst_lb
          hr' hlb _ _ (by rfl) (by rfl) (fun _ => by exact acc_le_comm)
          (fun hf => absurd (h.1 _ _ _ hr hlb (by exact hf)) (by rw [hc1.1]; decide)))
          (held_set (by rfl) (by exact acc_le_comm) (by exact hbal))) m.x alive (fun o ho => ?_)
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with ((ho | ho) | ho) | ho
        · subst ho; exact Or.inl rfl
        · exact Or.inl (committedHere_cm _ _ o ho)
        · exact Or.inr (Or.inl ⟨_, List.mem_singleton_self _, cm_bcastCommitOf _ _ _ _ o ho⟩)
        · exact Or.inr (Or.inr ho)
      · exact CKBu.nil (fun E h _ => (h.bumpRecv _).setInst_lb hr' hlb _ _ (by rfl) (by rfl)
          (fun h => by exact h) (fun hf => by exact h.1 m.x r lb hr hlb hf))

theorem hPreAcceptReply_ckb (τ : RState C) (alive : Nat → Bool) (m : PreAcceptReply) :
    CKB τ (hPreAcceptReply τ alive m) := by
  unfold hPreAcceptReply
  split
  · exact CKBu.nil (fun _ h _ => h)
  · rename_i r hr
    split
    · exact CKBu.nil (fun _ h _ => h)
    · rename_i lb hlb
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have h0 : ∀ E, HSt E τ → True → HSt E (τ.bumpRecv m.ballot) := fun E h _ => h.bumpRecv _
      dsimp only
      split
      · exact CKBu.nil h0
      split
      · exact CKBu.nil h0
      split
      · exact CKBu.nil h0
      split
      · exact CKBu.nil h0
      split
      · exact CKBu.nil h0
      rename_i hc5
      have hst : lb.status ≠ stNONE ∧ lb.status < stACCEPTED := by
        simp only [stPREACCEPTED, stPREACCEPTED_EQ, stNONE, stACCEPTED, ne_eq] at hc5 ⊢; omega
      split
      · refine commit_chain_ckb [(m.x, lb.lastTriedBallot)] (fun E h _ => HSt.add
          ((h.bumpRecv _).setInst_lb hr' hlb _ _ (by rfl) (by rfl)
          (fun _ => by exact acc_le_comm) (fun hf => absurd (h.1 _ _ _ hr hlb (by exact hf)) hst.1))
          (held_set (by rfl) (by exact acc_le_comm) (by exact Int.le_refl _))) m.x alive
          (fun o ho => ?_)
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with (((ho | ho) | ho) | ho) | ho
        · subst ho; exact Or.inl rfl
        · subst ho; exact Or.inl rfl
        · exact Or.inl (committedHere_cm _ _ o ho)
        · exact Or.inr (Or.inr ho)
        · exact Or.inr (Or.inl ⟨_, List.mem_singleton_self _, cm_bcastCommitOf _ _ _ _ o ho⟩)
      split
      · intro E h _
        rw [cms_nil (by cm_tac), List.append_nil]
        exact (h.bumpRecv _).setInst_lb hr' hlb _ _ (by rfl) (by rfl)
          (fun _ => by exact Nat.le_refl _) (fun hf => absurd (h.1 _ _ _ hr hlb (by exact hf)) hst.1)
      · exact CKBu.nil (fun E h _ => (h.bumpRecv _).setInst_lb hr' hlb _ _ (by rfl) (by rfl)
          (fun h => by exact h) (fun hf => by exact h.1 m.x r lb hr hlb hf))

/-- `ON` (One) on held pairs. -/
theorem hON {τ σ : RState C} {x : InstId} (h : ON τ σ x) {E : List (InstId × Int)}
    (hE : HSt E τ) : HSt E σ ∧ NoneAt σ x :=
  ⟨hst_of (h _ (ost_of hE)).1, (h _ (ost_of hE)).2⟩

theorem hValidateOK_ckb (τ : RState C) (alive : Nat → Bool) (m : ValidateOK) :
    CKB τ (hValidateOK τ alive m) := by
  unfold hValidateOK
  dsimp only
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact CKBu.nil (fun E h _ => (h.bumpRecv _).lift (fun _ h' => recoveryLB_st_of h' hr))
  · obtain ⟨he, r, hrr, hlb, -, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    split
    · exact CKBu.nil (fun E h _ => h.bumpRecv _)
    rename_i hval
    have hv : lb.validating = true := by revert hval; cases lb.validating <;> simp
    split
    · exact CKBu.nil (fun E h _ => h.bumpRecv _)
    have hON0 : ON τ (τ.bumpRecv m.ballot) m.x := fun E h => ⟨h.bumpRecv _, fun r0 lb0 e1 e2 => by
      rw [hrr] at e1; cases e1; rw [hlb] at e2; cases e2
      exact (h.bumpRecv _).1 _ _ _ hrr hlb (Or.inr (Or.inl hv))⟩
    have hm := hON0.modLb (f := fun _ => { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv })
      (fun r0 lb0 e1 e2 => by
      rw [hrr] at e1; cases e1; rw [hlb] at e2; cases e2; exact ⟨rfl, rfl⟩)
    split
    · exact CKBu.nil (fun E h _ => (hON hm h).1)
    have hm2 := hm.modLb (f := fun lb => { lb with validating := false })
      (fun _ _ _ _ => ⟨rfl, rfl⟩)
    split
    · exact CKBu.of (fun E h _ => ⟨(hON hm2 h).1, (hON hm2 h).2.undec⟩)
        (recoveryAccept_ckbu _ alive m.x _ _ _ _)
    split
    · exact CKBu.of (fun E h _ => ⟨(hON hm2 h).1, (hON hm2 h).2.undec⟩)
        (recoveryAccept_ckbu _ alive m.x _ _ _ _)
    have hm3 := hm2.modLb (f := fun lb => { lb with waiting := true }) (fun _ _ _ _ => ⟨rfl, rfl⟩)
    refine CKBu.chain (CKBu.ofT (fun E h _ =>
      ((hON hm3 h).1.lift (fun _ h' => waitingK_st h' m.x _)).waitingRecoveries _)
      (checkWaiting_ckb _ alive)) (fun o ho => ?_)
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_filter] at ho
    rcases ho with (ho | ⟨q, _, rfl⟩) | ho
    · subst ho; exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr ho

theorem rfq_core_ckb {U : Prop} {τ σa : RState C} (hS : ∀ E, HSt E τ → U → HSt E σa)
    (alive : Nat → Bool) (x : InstId) (b : Int) (cmd : List C) (seq : Int) (deps : List Int)
    (sends : List (Out C)) (hs : ∀ o ∈ sends, cmOf o = none) :
    CKBu U τ ((hValidateOK (validateHere σa x b cmd seq deps).1 alive
        (validateHere σa x b cmd seq deps).2.1).1,
      (validateHere σa x b cmd seq deps).2.2 ++ sends ++
        (hValidateOK (validateHere σa x b cmd seq deps).1 alive
          (validateHere σa x b cmd seq deps).2.1).2) := by
  refine CKBu.chain (CKBu.ofT (fun E h hu => (hS E h hu).lift
    (fun _ h' => validateHere_st h' _ _ _ _ _)) (hValidateOK_ckb _ alive _)) (fun o ho => ?_)
  rcases List.mem_append.mp ho with ho | ho
  · rcases List.mem_append.mp ho with ho | ho
    · exact Or.inl (validateHere_cm _ _ _ _ _ _ o ho)
    · exact Or.inl (hs o ho)
  · exact Or.inr ho

theorem recoverFromQuorum_ckbu (τ : RState C) (alive : Nat → Bool) (x : InstId) :
    CKBu (NoneAt τ x) τ (recoverFromQuorum τ alive x) := by
  unfold recoverFromQuorum
  split
  · exact CKBu.nil (fun _ h _ => h)
  · rename_i lb hlb
    obtain ⟨r, hr, hrl⟩ := bind_lb_some hlb
    dsimp only
    split
    · exact CKBu.ofT (fun _ h _ => h) (recoveryCommit_ckb τ alive x _ _ _)
    split
    · exact CKBu.mono NoneAt.undec (recoveryAccept_ckbu τ alive x _ _ _ _)
    split
    · exact CKBu.mono NoneAt.undec (recoveryAccept_ckbu τ alive x _ _ _ _)
    split
    · exact CKBu.mono NoneAt.undec (recoveryAccept_ckbu τ alive x _ _ _ _)
    split
    · exact CKBu.mono NoneAt.undec (recoveryAccept_ckbu τ alive x _ _ _ _)
    exact rfq_core_ckb (fun E h hN => h.modLb x _ (OFix.none hN (fun r0 lb0 e1 e2 => by
      rw [hr] at e1; cases e1; rw [hrl] at e2; cases e2; exact ⟨rfl, rfl⟩))) alive x _ _ _ _ _
      (fun o ho => by
        simp only [List.mem_map] at ho; obtain ⟨e, _, rfl⟩ := ho
        rfl)

theorem hPrepareReply_ckb (τ : RState C) (alive : Nat → Bool) (m : PrepareReply C) :
    CKB τ (hPrepareReply τ alive m) := by
  unfold hPrepareReply
  dsimp only
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact CKBu.nil (fun E h _ => (h.bumpRecv _).lift (fun _ h' => recoveryLB_st_of h' hr))
  · obtain ⟨he, r, hrr, hlb, -, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hm : ∀ E, HSt E τ → True → HSt E (modLb (τ.bumpRecv m.ballot) m.x
        (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] })) := fun E h _ =>
      (h.bumpRecv _).modLb m.x _ (OFix.const (h.bumpRecv _).1 hrr hlb (by rfl) (by rfl)
        (by one_flag_tac))
    split
    · exact CKBu.nil (fun E h _ => h.bumpRecv _)
    split
    · exact CKBu.nil (fun E h _ => h.bumpRecv _)
    split
    · exact CKBu.ofT hm (checkWaiting_ckb _ alive)
    split
    · exact CKBu.nil hm
    rename_i hprep
    have hp : lb.preparing = true := by revert hprep; cases lb.preparing <;> simp
    have hON1 : ON τ (modLb (τ.bumpRecv m.ballot) m.x
        (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] })) m.x := fun E h =>
      ⟨((h.bumpRecv _).modLb m.x _ (OFix.const (h.bumpRecv _).1 hrr hlb (by rfl) (by rfl)
        (by one_flag_tac))), NoneAt.modLb (fun r0 lb0 e1 e2 => by
        rw [hrr] at e1; cases e1; rw [hlb] at e2; cases e2
        exact (h.bumpRecv _).1 _ _ _ hrr hlb (Or.inl hp)) (fun r0 lb0 e1 e2 => by
        rw [hrr] at e1; cases e1; rw [hlb] at e2; cases e2; rfl)⟩
    have hON2 := hON1.modLb (f := fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length })
      (fun _ _ _ _ => ⟨rfl, rfl⟩)
    exact CKBu.seq (CKBu.of (fun E h _ => hON hON2 h) (recoverFromQuorum_ckbu _ alive m.x))
      (checkWaiting_ckb _ alive)

theorem hPrepare_cm (τ : RState C) (m : Prepare) : ∀ o ∈ (hPrepare τ m).2, cmOf o = none := by
  unfold hPrepare; dsimp only; split
  · intro o ho; cases ho
  · intro o ho; rw [List.mem_singleton] at ho; subst ho; rfl

theorem hValidate_cm (τ : RState C) (m : Accept C) : ∀ o ∈ (hValidate τ m).2, cmOf o = none := by
  unfold hValidate; dsimp only; split
  · intro o ho; cases ho
  · intro o ho
    rcases List.mem_append.mp ho with ho | ho
    · exact validateHere_cm _ _ _ _ _ _ o ho
    · rw [List.mem_singleton] at ho; subst ho; rfl

theorem hPreAccept_cm (τ : RState C) (m : PreAccept C) :
    ∀ o ∈ (hPreAccept τ m).2, cmOf o = none := by
  unfold hPreAccept; dsimp only; split
  · intro o ho; cases ho
  · intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> rfl

theorem hAccept_cm (τ : RState C) (m : Accept C) : ∀ o ∈ (hAccept τ m).2, cmOf o = none := by
  unfold hAccept
  dsimp only
  split
  · intro o ho; cases ho
  · split
    · intro o ho
      simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho; rfl
    · intro o ho
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at ho
      rcases ho with rfl | rfl <;> rfl

theorem hPropose_cm (τ : RState C) (alive : Nat → Bool) (props : List (Proposal C)) :
    ∀ o ∈ (hPropose τ alive props).2, cmOf o = none := by
  unfold hPropose
  split
  · intro o ho; cases ho
  · unfold startPhase1; dsimp only
    intro o ho
    rcases List.mem_append.mp ho with ho | ho
    · rw [List.mem_singleton] at ho; subst ho; rfl
    · exact cm_sendAll (fun _ h => by cases h) o ho

theorem hRecover_cm (τ : RState C) (alive : Nat → Bool) (x : InstId) :
    ∀ o ∈ (hRecover τ alive x).2, cmOf o = none := by
  unfold hRecover
  have key : ∀ (τ0 : RState C) (r0 : InstRec C) (stop : Bool),
      ∀ o ∈ (if stop = true then (τ0, ([] : List (Out C))) else
        match nextBallot τ0 r0.bal 0 with
        | none => (τ0, [])
        | some b =>
          (τ0.setInst x { r0 with bal := b, lb := some { (lbDefault : LbRec C) with
              clientProposals := r0.lb.bind (·.clientProposals), lastTriedBallot := b,
              prepareReplies := [recoverOK τ0 { r0 with bal := b } x], preparing := true } },
            [Out.ev (.selfReply (recoverOK τ0 { r0 with bal := b } x))] ++
              bcastPrepare τ0 alive x b)).2, cmOf o = none := by
    intro τ0 r0 stop
    split
    · intro o ho; cases ho
    · split
      · intro o ho; cases ho
      · intro o ho
        rcases List.mem_append.mp ho with ho | ho
        · rw [List.mem_singleton] at ho; subst ho; rfl
        · unfold bcastPrepare at ho; exact cm_sendAll (fun _ h => by cases h) o ho
  rcases hh : τ.inst x with _ | r0
  · exact key _ newInstanceDefault false
  · exact key _ _ _

/-! ## The system invariant -/

/-- **Commits held**: every Commit `(x, b)` a replica sent is `Held` there. -/
def CmInv (S : Sys C) : Prop :=
  ∀ l to a, (l, to, Msg.commit a) ∈ S.sent → Held (S.rs l) a.x a.ballot

theorem CmInv.apply {S : Sys C} (hI : CmInv S) (i : Nat) (hfl : Fl (S.rs i)) (σ : RState C)
    (os : List (Out C)) (hk : CKB (S.rs i) (σ, os)) : CmInv (S.apply i σ os) := by
  intro l to a h
  rw [apply_sent_mem] at h
  simp only [Sys.apply_rs, upd_apply]
  split
  · rename_i hli; subst hli
    rcases h with h | ⟨-, h⟩
    · have := hk [(a.x, a.ballot)] ⟨hfl, fun e he => by
        rw [List.mem_singleton] at he; subst he; exact hI _ _ _ h⟩ trivial
      exact this.2 _ (List.mem_append_left _ (List.mem_singleton_self _))
    · have := hk [] ⟨hfl, fun e he => by cases he⟩ trivial
      exact this.2 _ (mem_cms.mpr ⟨_, h, rfl⟩)
  · rename_i hli
    rcases h with h | ⟨rfl, -⟩
    · exact hI _ _ _ h
    · exact absurd rfl hli

theorem cmInv_step {S S' : Sys C} (hR : Reachable S) (hI : CmInv S) (hs : Step S S') :
    CmInv S' := by
  have hN := namesInv_reachable S hR
  have hB := balInv_reachable S hR
  have hO := oneInv_reachable S hR
  have hfl : ∀ l, Fl (S.rs l) := fun l => (hO.st l).1
  cases hs with
  | propose i alive props hi _ _ =>
    have hfresh : (S.rs i).inst ⟨(S.rs i).id, ((S.rs i).crtInstance (S.rs i).id + 1).toNat⟩ =
        none := by
      rw [hN.id i]
      have hl := hN.low i i
      exact ownRowFresh_reachable S hR i _ hi (by omega)
    exact hI.apply i (hfl i) _ _ (CKBu.ofOKBu (hPropose_okb _ alive props hfresh)
      (hPropose_cm _ alive props))
  | deliver fr to alive m rest _ _ =>
    have hI1 : CmInv ({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C) := hI
    refine hI1.apply to (hfl to) _ _ ?_
    show CKB (S.rs to) (hMsg (S.rs to) alive m)
    cases m with
    | prepare m => exact CKBu.ofOKBu (hPrepare_okb _ m) (hPrepare_cm _ m)
    | prepareReply m => exact hPrepareReply_ckb _ alive m
    | preAccept m => exact CKBu.ofOKBu (hPreAccept_okb _ m) (hPreAccept_cm _ m)
    | preAcceptReply m => exact hPreAcceptReply_ckb _ alive m
    | accept m =>
      exact fun E h _ => by
        show HSt (E ++ cms (hAccept (S.rs to) m).2) (hAccept (S.rs to) m).1
        rw [cms_nil (hAccept_cm _ m), List.append_nil]
        exact h.lift (fun _ h' => hAccept_st h' m)
    | acceptReply m => exact hAcceptReply_ckb _ (hB.st to) alive m
    | commit m => exact hCommit_ckb _ alive m
    | validate m => exact CKBu.ofOKBu (hValidate_okb _ m) (hValidate_cm _ m)
    | validateOK m => exact hValidateOK_ckb _ alive m
    | waiting m => exact hWaiting_ckb _ alive m
  | lose fr to m rest _ => exact hI
  | recover i alive x _ _ _ =>
    exact hI.apply i (hfl i) _ _ (CKBu.ofOKBu (hRecover_okb _ (hB.st i) alive x)
      (hRecover_cm _ alive x))
  | beLeader i _ =>
    intro l to a h
    show Held (upd S.rs i { S.rs i with isLeader := true } l) a.x a.ballot
    rw [upd_apply]
    split
    · rename_i hl; subst hl
      obtain ⟨r, lb, h1, h2, h3, h4⟩ := hI l to a h
      exact ⟨r, lb, h1, h2, h3, h4⟩
    · exact hI l to a h

theorem cmInv_init (t : Bool) : CmInv (Sys.init (C := C) t) :=
  fun _ _ _ h => by simp [Sys.init] at h

/-- Every reachable system satisfies `CmInv`. -/
theorem cmInv_reachable : ∀ S : Sys C, Reachable S → CmInv S :=
  reachable_induction _ cmInv_init (fun _ _ hR hI hs => cmInv_step hR hI hs)

end LbFl

open LbFl _root_.Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.One in
/-- **A-lb, recovery item** (§11.2): a replica `l` holding a bookkeeping of `x` with a recovery flag
set (`preparing`, `validating` or `waiting`) has sent no Accept and no Commit for `x` at the
bookkeeping's ballot `lastTriedBallot`. -/
theorem lbFlag_noAccept (S : Sys C) (hR : Reachable S) (l : Nat) (x : InstId) (r : InstRec C)
    (lb : LbRec C) (hr : (S.rs l).inst x = some r) (hl : r.lb = some lb) (hf : lbFlag lb)
    (to : Nat) (m : Msg C) (hm : (l, to, m) ∈ S.sent) : Msg.accX m ≠ some (x, lb.lastTriedBallot) := by
  have hO := oneInv_reachable S hR
  have hOw := ownInv_reachable S hR
  have hnone := (hO.st l).1 x r lb hr hl hf
  have key : ¬ Held (S.rs l) x lb.lastTriedBallot := by
    rintro ⟨r', lb', h1, h2, -, h4⟩
    rw [hr] at h1; cases h1; rw [hl] at h2; cases h2
    have := h4 rfl
    rw [hnone] at this
    exact absurd this (by decide)
  intro hacc
  cases m with
  | accept a =>
    simp only [Msg.accX, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, hb⟩ := hacc
    have hown : ownB l a.ballot := hOw.msg l to _ a.ballot hm rfl
    have hmem := mem_ownAccs.mpr ⟨hO.msg l to a hm, hown⟩
    exact key (hb ▸ (hO.st l).2.2 _ _ _ hmem)
  | commit a =>
    simp only [Msg.accX, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, hb⟩ := hacc
    exact key (hb ▸ cmInv_reachable S hR l to a hm)
  | _ => simp [Msg.accX] at hacc

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
